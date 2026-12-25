unit PackMp3Buf;

{ ======================================================================
  MP3 reconstruction plus the public buffer-in / buffer-out API.

  Ports from packmp3.cpp:
    mp3_build_fixed  ( packmp3.cpp 3906 )
    write_mp3        ( packmp3.cpp 2584 )

  and wraps the whole pipeline in the API this port was written for:

    CompressWithPackmp3( InBuff, InSize, OutBuff, OutSize ): Boolean
    DecompressWithPackmp3( InBuff, InSize, OutBuff, OutSize ): Boolean

  No file I/O and no streams are exposed to the caller. Output buffers are
  allocated here with GetMem and must be released by the caller with
  FreePackmp3Buffer (which is just FreeMem, but keeps the allocator
  pairing explicit and lets the caller stay allocator-agnostic).

  This unit replaces PackMP3DLL.pas -- there is no C++ dependency left
  anywhere in the chain.

  Target: Delphi 10.x / 11 / 12 (verified with fpc -Mdelphi).
  ====================================================================== }

{$IFDEF FPC}
  {$MODE DELPHI}
{$ENDIF}
{$R-}
{$Q-}

interface

uses
  {$IFDEF FPC}
  SysUtils,
  {$ELSE}
  System.SysUtils,
  {$ENDIF}
  BitOps, AriCoder, PMp3Tbl, PackMp3Engine, PackMp3Coders,
  PackMp3MainData, PackMp3Reader, PackMp3Archive;

{ Build the fixed part (header + optional CRC + side info) of one frame.
  Returns a buffer of at least frame.fixed_size bytes. }
function mp3_build_fixed(frame: TMp3Frame): TBytes;

{ Reconstruct the complete MP3 from the frame chain into str_out. }
function write_mp3(ctx: TPackMp3Ctx; str_out: TIOStream): Boolean;

{ ---- public API ---- }

type
  { =================================================================
    TPackMp3 -- a reusable codec instance.

    Everything the engine needs lives in the instance, so N threads can
    each hold their own TPackMp3 and work on N different MP3 streams at
    the same time with no locking. What you must NOT do is share one
    instance between two threads at once.

    PrecompMedia can keep one of these per worker (or per detected
    stream) and drop the critical section that used to serialise the
    old DLL, which had a single global context.
    ================================================================= }
  TPackMp3 = class
  private
    FCtx: TPackMp3Ctx;
  public
    constructor Create;
    destructor Destroy; override;

    { MP3 in -> PMP archive out. On success OutBuff/OutSize describe a
      newly allocated buffer the caller must release with
      FreePackmp3Buffer. }
    function Compress(InBuff: PByte; InSize: Cardinal;
      out OutBuff: PByte; out OutSize: NativeInt): Boolean;

    { PMP archive in -> MP3 out. Same ownership rule. }
    function Decompress(InBuff: PByte; InSize: Cardinal;
      out OutBuff: PByte; out OutSize: NativeInt): Boolean;

    { Description of the last failure on THIS instance ('' if none). }
    function LastError: string;

    { Drop the frame chain and buffers held after a call. Not required --
      each call resets on entry and on exit -- but it lets a long-lived
      instance give memory back between streams. }
    procedure Reset;

    { The raw engine state, for callers that want to look at i_bitrate,
      g_nframes and friends after a call. }
    property Ctx: TPackMp3Ctx read FCtx;
  end;

{ ---- one-shot functions ----------------------------------------------
  These create a private TPackMp3Ctx per call, so they are reentrant and
  safe to call from any number of threads simultaneously. }

function CompressWithPackmp3(InBuff: PByte; InSize: Cardinal;
  out OutBuff: PByte; out OutSize: NativeInt): Boolean; overload;
function CompressWithPackmp3(InBuff: PByte; InSize: Cardinal;
  out OutBuff: PByte; out OutSize: NativeInt; out ErrMsg: string): Boolean; overload;

function DecompressWithPackmp3(InBuff: PByte; InSize: Cardinal;
  out OutBuff: PByte; out OutSize: NativeInt): Boolean; overload;
function DecompressWithPackmp3(InBuff: PByte; InSize: Cardinal;
  out OutBuff: PByte; out OutSize: NativeInt; out ErrMsg: string): Boolean; overload;

{ Release a buffer returned by any of the calls above. }
procedure FreePackmp3Buffer(var Buff: PByte);

{ Message describing the last failure ON THE CALLING THREAD ('' if none).
  Backed by a thread-local buffer, so it stays correct when several
  threads are compressing at once. The ErrMsg overloads above are the
  more direct way to get at the same text. }
function LastPackmp3Error: string;


function PCompressWithPackmp3(InBuff: Pointer; InSize: Cardinal;
  out OutBuff: Pointer; out OutSize: NativeInt ): Boolean;
function PDecompressWithPackmp3(InBuff: Pointer; InSize: Cardinal;
  out OutBuff: Pointer; out OutSize: NativeInt ): Boolean;
implementation

{ ====================== mp3_build_fixed ============================ }

function mp3_build_fixed(frame: TMp3Frame): TBytes;
var
  fixed, tmp: TBytes;
  granule: TGranuleInfo;
  side_writer: TABitWriter;
  sideOff, nsb, nch, ngr, ch, gr, i: Integer;
  lsf: Boolean;
  crc: Word;
begin
  SetLength(fixed, 64);
  FillChar(fixed[0], 64, 0);

  nch := frame.nchannels;
  lsf := frame.mpeg <> MP3_V1_0;
  ngr := mp3_ngr(frame.mpeg);
  if lsf then
  begin
    if nch = 1 then nsb := 9 else nsb := 17;
  end
  else
  begin
    if nch = 1 then nsb := 17 else nsb := 32;
  end;
  if frame.protection <> 0 then sideOff := 4 + 2 else sideOff := 4;

  // --- frame header ---
  // Base 0xE0 is the 3 sync bits only, so the MPEG version bits are set by
  // the OR below (a hardcoded 0xFA would pin every frame back to MPEG-1).
  fixed[0] := $FF;
  fixed[1] := $E0;
  fixed[1] := fixed[1] or Byte(Integer(frame.mpeg) shl 3);
  fixed[1] := fixed[1] or Byte(Integer(frame.layer) shl 1);
  fixed[1] := fixed[1] or Byte(Integer(frame.protection) xor 1);
  fixed[2] := fixed[2] or Byte(Integer(frame.bits) shl 4);
  fixed[2] := fixed[2] or Byte(Integer(frame.samples) shl 2);
  fixed[2] := fixed[2] or Byte(Integer(frame.padding) shl 1);
  fixed[2] := fixed[2] or Byte(Integer(frame.privbit) shl 0);
  fixed[3] := fixed[3] or Byte(Integer(frame.channels) shl 6);
  fixed[3] := fixed[3] or Byte(Integer(frame.stereo_ms) shl 5);
  fixed[3] := fixed[3] or Byte(Integer(frame.stereo_int) shl 4);
  fixed[3] := fixed[3] or Byte(Integer(frame.copyright) shl 3);
  fixed[3] := fixed[3] or Byte(Integer(frame.original) shl 2);
  fixed[3] := fixed[3] or Byte(Integer(frame.emphasis) shl 0);

  // --- side information ---
  side_writer := TABitWriter.Create(64);
  try
    // frame global side info. LSF: 8-bit main_data_begin, 1/2 private bits,
    // and no scfsi.
    if lsf then side_writer.Write(frame.bit_reservoir, 8)
           else side_writer.Write(frame.bit_reservoir, 9);
    if lsf then
    begin
      if nch = 1 then side_writer.Write(frame.padbits, 1)
                 else side_writer.Write(frame.padbits, 2);
    end
    else
    begin
      if nch = 1 then side_writer.Write(frame.padbits, 5)
                 else side_writer.Write(frame.padbits, 3);
    end;
    if not lsf then
      for ch := 0 to nch - 1 do
        side_writer.Write(frame.granules[ch][0].share, 4);

    // granule specific side info
    for gr := 0 to ngr - 1 do
      for ch := 0 to nch - 1 do
      begin
        granule := frame.granules[ch][gr];
        side_writer.Write(granule.main_data_bit, 12);
        side_writer.Write(granule.big_val_pairs, 9);
        side_writer.Write(granule.global_gain, 8);
        // LSF: 9-bit scalefac_compress; MPEG-1: 4-bit slength
        if lsf then side_writer.Write(granule.scalefac_compress, 9)
               else side_writer.Write(granule.slength, 4);
        side_writer.Write(granule.window_switching, 1);
        if granule.window_switching = 0 then
        begin
          // normal blocks
          side_writer.Write(granule.region_table[0], 5);
          side_writer.Write(granule.region_table[1], 5);
          side_writer.Write(granule.region_table[2], 5);
          side_writer.Write(granule.region0_size, 4);
          side_writer.Write(granule.region1_size, 3);
        end
        else
        begin
          // special blocks
          side_writer.Write(granule.block_type, 2);
          side_writer.Write(granule.mixed_flag, 1);
          side_writer.Write(granule.region_table[0], 5);
          side_writer.Write(granule.region_table[1], 5);
          side_writer.Write(granule.sb_gain[0], 3);
          side_writer.Write(granule.sb_gain[1], 3);
          side_writer.Write(granule.sb_gain[2], 3);
        end;
        // LSF has no preflag
        if not lsf then side_writer.Write(granule.preemphasis, 1);
        side_writer.Write(granule.coarse_scalefactors, 1);
        side_writer.Write(granule.select_htabB, 1);
      end;

    tmp := side_writer.GetPtr;
    for i := 0 to nsb - 1 do
      if i < Length(tmp) then fixed[sideOff + i] := tmp[i]
                         else fixed[sideOff + i] := 0;
  finally
    side_writer.Free;
  end;

  // --- optional crc checksum ---
  if frame.protection = $1 then
  begin
    crc := mp3_calc_layer3_crc(fixed, 0, sideOff, nsb);
    fixed[4] := Byte((crc shr 8) and $FF);
    fixed[5] := Byte((crc shr 0) and $FF);
  end;

  Result := fixed;
end;

{ ========================== write_mp3 ============================== }

function write_mp3(ctx: TPackMp3Ctx; str_out: TIOStream): Boolean;
var
  frame: TMp3Frame;
  fixed, chunk: TBytes;
  dataPos, n, i: Integer;
begin
  Result := False;
  dataPos := 0;

  // write data before (usually an ID3v2 tag)
  if ctx.data_before_size > 0 then
    str_out.Write(ctx.data_before, 1, ctx.data_before_size);

  // write physical frames -- main data has to be in order!
  frame := ctx.firstframe;
  while frame <> nil do
  begin
    fixed := mp3_build_fixed(frame);
    str_out.Write(fixed, 1, frame.fixed_size);

    n := frame.frame_size - frame.fixed_size;
    if n > 0 then
    begin
      // GUARD: a malformed archive can describe more frame payload than the
      // decoded main_data actually holds; the C reads past the buffer here.
      if dataPos + n > ctx.main_data_size then
      begin
        ctx.ErrorMessage := Format(
          'main data underrun rebuilding frame #%d (need %d, have %d)',
          [frame.n, dataPos + n, ctx.main_data_size]);
        ctx.ErrorLevel := 2;
        Exit;
      end;
      SetLength(chunk, n);
      for i := 0 to n - 1 do chunk[i] := ctx.main_data[dataPos + i];
      str_out.Write(chunk, 1, n);
      dataPos := dataPos + n;
    end;

    frame := frame.next;
  end;

  // write data after
  if ctx.data_after_size > 0 then
    str_out.Write(ctx.data_after, 1, ctx.data_after_size);

  if str_out.ChkErr then
  begin
    ctx.ErrorMessage := 'write error, possibly drive is full';
    ctx.ErrorLevel := 2;
    Exit;
  end;

  str_out.Flush;
  ctx.mp3filesize := str_out.GetSize;
  Result := True;
end;

{ ========================== public API ============================= }

{ The last error is kept in a thread-local fixed buffer rather than a
  global string: a plain global would be a data race the moment two
  threads failed at once, and a threadvar of a managed type is not
  finalised when a thread dies. A char array has neither problem. }
const
  ERRBUF_LEN = 256;

threadvar
  GLastError: array[0..ERRBUF_LEN - 1] of AnsiChar;

procedure StoreLastError(const S: string);
var
  a: AnsiString;
  n: Integer;
begin
  a := AnsiString(S);
  n := Length(a);
  if n > ERRBUF_LEN - 1 then n := ERRBUF_LEN - 1;
  if n > 0 then
    Move(a[1], GLastError[0], n);
  GLastError[n] := #0;
end;

function LastPackmp3Error: string;
begin
  Result := string(AnsiString(PAnsiChar(@GLastError[0])));
end;

procedure FreePackmp3Buffer(var Buff: PByte);
begin
  if Buff <> nil then
  begin
    FreeMem(Buff);
    Buff := nil;
  end;
end;

{ Copy a TBytes result into a caller-owned GetMem block. }
function PublishBuffer(ctx: TPackMp3Ctx; const Src: TBytes; SrcSize: Integer;
  out OutBuff: PByte; out OutSize: NativeInt): Boolean;
begin
  OutBuff := nil;
  OutSize := 0;
  if SrcSize <= 0 then
    Exit(ctx.Fail('no output produced'));
  GetMem(OutBuff, SrcSize);
  Move(Src[0], OutBuff^, SrcSize);
  OutSize := Cardinal(SrcSize);
  Result := True;
end;

{ ---- the two pipelines, both driven purely by the passed-in context ---- }

function DoCompress(ctx: TPackMp3Ctx; InBuff: PByte; InSize: Cardinal;
  out OutBuff: PByte; out OutSize: NativeInt): Boolean;
var
  raw, outb: TBytes;
  os: TIOStream;
begin
  Result := False;
  OutBuff := nil;
  OutSize := 0;

  if (InBuff = nil) or (InSize = 0) then
    Exit(ctx.Fail('no input data'));

  { Full reset rather than reset_buffers. The latter is the faithful port of
    the C routine of that name, and the C routine deliberately leaves the
    i_* / g_* analysis config, gg_context, unmute_data and the lame_*
    predictor alone -- fine for a process that handles one file and exits,
    but it means a second stream would inherit the first stream's settings.
    ctx.Reset clears everything, so a reused context behaves exactly like a
    brand new one. }
  ctx.Reset;
  SetLength(raw, InSize);
  Move(InBuff^, raw[0], InSize);

  os := nil;
  try
    if not read_mp3(ctx, raw) then Exit;
    if not analyze_frames(ctx) then Exit;

    SetLength(outb, 0);
    os := TIOStream.CreateMem(outb, 0, MODE_WRITE);
    if not compress_mp3(ctx, os) then Exit;
    os.Flush;
    outb := os.GetPtr;
    Result := PublishBuffer(ctx, outb, os.GetSize, OutBuff, OutSize);
  finally
    os.Free;
    ctx.Reset(True);    // free the frame chain, but keep the error text
  end;
end;

function DoDecompress(ctx: TPackMp3Ctx; InBuff: PByte; InSize: Cardinal;
  out OutBuff: PByte; out OutSize: NativeInt): Boolean;
var
  raw, outb: TBytes;
  ins, os: TIOStream;
begin
  Result := False;
  OutBuff := nil;
  OutSize := 0;

  if (InBuff = nil) or (InSize = 0) then
    Exit(ctx.Fail('no input data'));

  { Full reset rather than reset_buffers. The latter is the faithful port of
    the C routine of that name, and the C routine deliberately leaves the
    i_* / g_* analysis config, gg_context, unmute_data and the lame_*
    predictor alone -- fine for a process that handles one file and exits,
    but it means a second stream would inherit the first stream's settings.
    ctx.Reset clears everything, so a reused context behaves exactly like a
    brand new one. }
  ctx.Reset;
  SetLength(raw, InSize);
  Move(InBuff^, raw[0], InSize);

  ins := nil;
  os := nil;
  try
    ins := TIOStream.CreateMem(raw, Length(raw), MODE_READ);
    if not uncompress_pmp(ctx, ins) then Exit;

    SetLength(outb, 0);
    os := TIOStream.CreateMem(outb, 0, MODE_WRITE);
    if not write_mp3(ctx, os) then Exit;
    outb := os.GetPtr;
    Result := PublishBuffer(ctx, outb, os.GetSize, OutBuff, OutSize);
  finally
    os.Free;
    ins.Free;
    ctx.Reset(True);    // free the frame chain, but keep the error text
  end;
end;

{ ---- TPackMp3 ---- }

constructor TPackMp3.Create;
begin
  inherited Create;
  FCtx := TPackMp3Ctx.Create;
end;

destructor TPackMp3.Destroy;
begin
  FCtx.Free;
  inherited Destroy;
end;

function TPackMp3.Compress(InBuff: PByte; InSize: Cardinal;
  out OutBuff: PByte; out OutSize: NativeInt): Boolean;
begin
  FCtx.ErrorLevel := 0;
  FCtx.ErrorMessage := '';
  Result := DoCompress(FCtx, InBuff, InSize, OutBuff, OutSize);
  StoreLastError(FCtx.ErrorMessage);
end;

function TPackMp3.Decompress(InBuff: PByte; InSize: Cardinal;
  out OutBuff: PByte; out OutSize: NativeInt): Boolean;
begin
  FCtx.ErrorLevel := 0;
  FCtx.ErrorMessage := '';
  Result := DoDecompress(FCtx, InBuff, InSize, OutBuff, OutSize);
  StoreLastError(FCtx.ErrorMessage);
end;

function TPackMp3.LastError: string;
begin
  Result := FCtx.ErrorMessage;
end;

procedure TPackMp3.Reset;
begin
  FCtx.Reset;
end;

{ ---- one-shot wrappers ---- }

function CompressWithPackmp3(InBuff: PByte; InSize: Cardinal;
  out OutBuff: PByte; out OutSize: NativeInt; out ErrMsg: string): Boolean;
var
  ctx: TPackMp3Ctx;
begin
  ctx := TPackMp3Ctx.Create;
  try
    Result := DoCompress(ctx, InBuff, InSize, OutBuff, OutSize);
    ErrMsg := ctx.ErrorMessage;
    StoreLastError(ErrMsg);
  finally
    ctx.Free;
  end;
end;

function CompressWithPackmp3(InBuff: PByte; InSize: Cardinal;
  out OutBuff: PByte; out OutSize: NativeInt): Boolean;
var
  dummy: string;
begin
  Result := CompressWithPackmp3(InBuff, InSize, OutBuff, OutSize, dummy);
end;

function DecompressWithPackmp3(InBuff: PByte; InSize: Cardinal;
  out OutBuff: PByte; out OutSize: NativeInt; out ErrMsg: string): Boolean;
var
  ctx: TPackMp3Ctx;
begin
  ctx := TPackMp3Ctx.Create;
  try
    Result := DoDecompress(ctx, InBuff, InSize, OutBuff, OutSize);
    ErrMsg := ctx.ErrorMessage;
    StoreLastError(ErrMsg);
  finally
    ctx.Free;
  end;
end;

function DecompressWithPackmp3(InBuff: PByte; InSize: Cardinal;
  out OutBuff: PByte; out OutSize: NativeInt): Boolean;
var
  dummy: string;
begin
  Result := DecompressWithPackmp3(InBuff, InSize, OutBuff, OutSize, dummy);
end;

function PCompressWithPackmp3(InBuff: Pointer; InSize: Cardinal;
  out OutBuff: Pointer; out OutSize: NativeInt ): Boolean;
var
  ctx: TPackMp3Ctx;
begin
  ctx := TPackMp3Ctx.Create;
  try
    Result := DoCompress(ctx, InBuff, InSize, Pbyte(OutBuff), OutSize);

  finally
    ctx.Free;
  end;
end;


function PDecompressWithPackmp3(InBuff: Pointer; InSize: Cardinal;
  out OutBuff: Pointer; out OutSize: NativeInt ): Boolean;
var
  ctx: TPackMp3Ctx;
begin
  ctx := TPackMp3Ctx.Create;
  try
    Result := DoDecompress(ctx, InBuff, InSize, Pbyte(OutBuff), OutSize);

  finally
    ctx.Free;
  end;
end;

end.
