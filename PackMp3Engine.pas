unit PackMp3Engine;

{ ======================================================================
  Native Delphi port of the packMP3 engine (packmp3.cpp), built on the
  already-ported+tested BitOps, AriCoder, HuffMp3, and PMp3Tbl units.

  LAYER 2 of the port: the MP3 data model (mp3Frame / granuleInfo /
  granuleData as classes) and mp3_read_frame (+ its helpers), which parses
  one physical MP3 frame's header and side information into that model.

  Faithful, bit-exact translation. C structs allocated with calloc and
  linked by pointers become Delphi classes; granuleInfo*** granules becomes
  a 2-D dynamic array of TGranuleInfo references. All bit reads go through
  TABitReader, matching the C abitreader bit-for-bit.

  Subsequent layers (mp3_decode_frame, the pmp_* coders, orchestration)
  will be added to this same unit / companion units.

  Target: Delphi 10.x / 11 / 12.
  ====================================================================== }

interface

uses
  {$IFDEF FPC}
  SysUtils,
  {$ELSE}
  System.SysUtils,
  {$ENDIF}
  BitOps, PMp3Tbl;

const
  { pmp_predict_lame_anc buffer sizes; the predictor state they size is a
    field of TPackMp3Ctx, so the sizes have to be visible here. }
  PNA_BUF_SIZE = 2048;          // scratch for padding + ancillary data
  LAME_STR_SIZE = 4 + 16;

  { block types (from pmp3tbl.h) }
  LONG_BLOCK  = 0;
  START_BLOCK = 1;
  SHORT_BLOCK = 2;
  STOP_BLOCK  = 3;

type
  { ---- granuleInfo: per-granule side info ---- }
  TGranuleInfo = class
  public
    n: Integer;
    // universal data
    share: ShortInt;
    main_data_bit: SmallInt;
    big_val_pairs: SmallInt;
    global_gain: SmallInt;
    slength: ShortInt;
    scalefac_compress: SmallInt;   // MPEG-2/2.5 LSF (9-bit); MPEG-1 uses slength
    window_switching: ShortInt;
    preemphasis: ShortInt;
    coarse_scalefactors: ShortInt;
    select_htabB: ShortInt;
    // normal blocks
    region_table: array[0..2] of ShortInt;
    region0_size: ShortInt;
    region1_size: ShortInt;
    region_bound: array[0..2] of SmallInt;
    sv_bound: SmallInt;
    // special blocks
    block_type: ShortInt;
    mixed_flag: ShortInt;
    sb_gain: array[0..2] of ShortInt;
    // links
    next: TGranuleInfo;
    prev: TGranuleInfo;
  end;

  { ---- mp3Frame: one physical frame ---- }
  TMp3Frame = class
  public
    n: Integer;
    // header
    mpeg: ShortInt;
    layer: ShortInt;
    protection: ShortInt;
    bits: ShortInt;
    samples: ShortInt;
    padding: ShortInt;
    privbit: ShortInt;
    channels: ShortInt;
    stereo_ms: ShortInt;
    stereo_int: ShortInt;
    copyright: ShortInt;
    original: ShortInt;
    emphasis: ShortInt;
    // side info
    bit_reservoir: SmallInt;
    padbits: ShortInt;
    // granules[ch][gr]  (was granuleInfo***)
    granules: array of array of TGranuleInfo;
    // additional
    frame_size: Integer;
    fixed_size: Integer;
    main_size: Integer;
    aux_size: Integer;
    main_index: Integer;
    main_bits: Integer;
    nchannels: ShortInt;
    // links
    next: TMp3Frame;
    prev: TMp3Frame;
    destructor Destroy; override;
  end;

  { ---- granuleData: decoded coefficients+scalefactors for one granule ---- }
  TGranuleData = class
  public
    scalefactors: array of Byte;
    coefficients: array of SmallInt;
  end;

  { ==================================================================
    TPackMp3Ctx -- one complete, independent packMP3 engine state.

    Every variable that used to be a unit-level global in this port (and a
    THREAD_LOCAL or plain global in packmp3.cpp) now lives here. All of the
    mp3_* / pmp_* routines take a TPackMp3Ctx as their first parameter, so
    any number of MP3 streams can be compressed or decompressed at the same
    time, one context per stream, with no locking at all.

    The layers below this one were already state-free: BitOps, AriCoder and
    HuffMp3 are plain classes plus read-only const tables, so they are safe
    to use from any number of threads as long as each thread has its own
    instances -- which is what the coders do.

    Lifecycle:
      mctx := TPackMp3Ctx.Create;   // every field at its "unset" default
      ... compress / decompress ...
      mctx.Free;                   // frees the frame chain and the buffers

    Reset puts a context back into the just-created state, so one context
    can be reused for stream after stream without reallocating it.
    ================================================================== }
  TPackMp3Ctx = class
  public
    { ---- error state (was the globals errorlevel / errormessage) ---- }
    ErrorLevel: Integer;
    ErrorMessage: string;

    { ---- frame chain ---- }
    firstframe: TMp3Frame;
    lastframe: TMp3Frame;

    { ---- mp3_append_frame bookkeeping (was C statics) ---- }
    af_lastgranule: array[0..1] of TGranuleInfo;
    af_n: Integer;

    { ---- stream totals ---- }
    g_nframes: Integer;
    g_nchannels: Integer;
    g_samplerate: Integer;
    g_bitrate: Integer;

    { global-gain derived context, one array per channel }
    gg_context: array[0..1] of TBytes;

    { ---- i_* : frame analysis config. -1 = variable / not-yet-set ---- }
    i_mpeg: Integer;
    i_layer: Integer;
    i_samplerate: Integer;
    i_bitrate: Integer;
    i_channels: Integer;
    i_sb_diff: Integer;
    i_bit_res: Integer;
    i_protection: Integer;
    i_padding: Integer;
    i_privbit: Integer;
    i_stereo_ms: Integer;
    i_stereo_int: Integer;
    i_copyright: Integer;
    i_original: Integer;
    i_emphasis: Integer;
    i_padbits: Integer;
    i_share: Integer;
    i_sblocks: Integer;
    i_mixed: Integer;
    i_preemphasis: Integer;
    i_coarse: Integer;
    i_sbgain: Integer;
    i_aux_h: Integer;

    { ---- main data (huffman payload of all granules) ---- }
    main_data: TBytes;
    main_data_size: Integer;

    { ---- surrounding data (ID3 tags / garbage) ---- }
    data_before: TBytes;
    data_after: TBytes;
    data_before_size: Integer;
    data_after_size: Integer;
    mp3filesize: Integer;

    { ---- muted (broken) leading frames ---- }
    n_bad_first: Integer;
    unmute_data: TBytes;
    unmute_data_size: Integer;

    { ---- PMP archive version currently being decoded ---- }
    pmp_archive_version: Integer;

    { ---- pmp_predict_lame_anc state (was C statics) ---- }
    lame_pred: array[0..PNA_BUF_SIZE - 1] of Byte;
    lame_str: array[0..LAME_STR_SIZE - 1] of Byte;
    lame_str_len: Integer;
    lame_bit: Integer;
    lame_alt_pred: Boolean;

    constructor Create;
    destructor Destroy; override;

    { Release the frame chain and every buffer, and put all settings back to
      their initial values. Same effect as Free + Create, but cheaper.

      KeepError = True preserves ErrorLevel / ErrorMessage across the reset,
      which is what the pipelines want when they clean up after a failure:
      the caller still has to be able to read why it failed. }
    procedure Reset(KeepError: Boolean = False);

    { Convenience for error paths: sets ErrorMessage + ErrorLevel and returns
      False, so a caller can write  Exit(mctx.Fail('...')). }
    function Fail(const Msg: string; Level: Integer = 2): Boolean;
  end;

{ ---- helpers ---- }
function mp3_ngr(mpeg: Integer): Integer; inline;
function mp3_frame_bytes(mpeg, samples, bits, padding: Integer): Integer;
function mp3_calc_layer3_crc(const data: TBytes; headerOff, sideinfoOff, sidesize: Integer): Word;

{ Parse one physical MP3 frame from data[offset..]. maxSize = bytes available
  from offset. Returns the frame, or nil if no valid Layer III frame is here
  (end of audio, bad header, insufficient data). On a hard error sets
  ErrorLevel/ErrorMessage. crcWarn is set True if a CRC mismatch was seen
  (soft error; frame still returned). }
function mp3_read_frame(ctx: TPackMp3Ctx; const data: TBytes; offset, maxSize: Integer;
  out crcWarn: Boolean): TMp3Frame;

implementation

const
  MEM_ERRMSG = 'out of memory error';

{ CLAMPED macro }
function Clamped(lo, hi, v: Integer): Integer; inline;
begin
  if v < lo then Result := lo
  else if v > hi then Result := hi
  else Result := v;
end;

{ ======================= TMp3Frame ================================= }

destructor TMp3Frame.Destroy;
var
  ch, gr: Integer;
begin
  for ch := 0 to High(granules) do
    for gr := 0 to High(granules[ch]) do
      granules[ch][gr].Free;
  inherited Destroy;
end;

{ ======================= TPackMp3Ctx =============================== }

constructor TPackMp3Ctx.Create;
begin
  inherited Create;
  Reset;
end;

destructor TPackMp3Ctx.Destroy;
begin
  Reset;
  inherited Destroy;
end;

procedure TPackMp3Ctx.Reset(KeepError: Boolean);
var
  f, nx: TMp3Frame;
  savedLevel: Integer;
  savedMsg: string;
begin
  savedLevel := ErrorLevel;
  savedMsg := ErrorMessage;
  { frame chain: TMp3Frame.Destroy releases that frame's own granules }
  f := firstframe;
  while f <> nil do
  begin
    nx := f.next;
    f.Free;
    f := nx;
  end;
  firstframe := nil;
  lastframe := nil;
  af_lastgranule[0] := nil;
  af_lastgranule[1] := nil;
  af_n := 0;

  ErrorLevel := 0;
  ErrorMessage := '';

  g_nframes := 0;
  g_nchannels := 0;
  g_samplerate := 0;
  g_bitrate := 0;

  SetLength(gg_context[0], 0);
  SetLength(gg_context[1], 0);

  i_mpeg := -1;
  i_layer := -1;
  i_samplerate := -1;
  i_bitrate := -1;
  i_channels := -1;
  i_sb_diff := -1;
  i_bit_res := -1;
  i_protection := -1;
  i_padding := -1;
  i_privbit := -1;
  i_stereo_ms := -1;
  i_stereo_int := -1;
  i_copyright := -1;
  i_original := -1;
  i_emphasis := -1;
  i_padbits := -1;
  i_share := -1;
  i_sblocks := -1;
  i_mixed := -1;
  i_preemphasis := -1;
  i_coarse := -1;
  i_sbgain := -1;
  i_aux_h := -1;

  main_data := nil;
  main_data_size := 0;
  data_before := nil;
  data_after := nil;
  data_before_size := 0;
  data_after_size := 0;
  mp3filesize := 0;

  n_bad_first := 0;
  unmute_data := nil;
  unmute_data_size := 0;

  pmp_archive_version := 0;

  FillChar(lame_pred[0], SizeOf(lame_pred), 0);
  FillChar(lame_str[0], SizeOf(lame_str), 0);
  lame_str_len := 4;
  lame_bit := 0;
  lame_alt_pred := False;

  if KeepError then
  begin
    ErrorLevel := savedLevel;
    ErrorMessage := savedMsg;
  end;
end;

function TPackMp3Ctx.Fail(const Msg: string; Level: Integer): Boolean;
begin
  ErrorMessage := Msg;
  ErrorLevel := Level;
  Result := False;
end;

{ ======================= helpers =================================== }

function mp3_ngr(mpeg: Integer): Integer;
begin
  if mpeg = MP3_V1_0 then Result := 2 else Result := 1;
end;

function mp3_frame_bytes(mpeg, samples, bits, padding: Integer): Integer;
var
  br, sr, pad: Integer;
begin
  if padding <> 0 then pad := 1 else pad := 0;
  if mpeg = MP3_V1_0 then
    Exit(frame_size_table(MP3_V1_0, LAYER_III, samples, bits) + pad);
  br := bitrate_table(mpeg, LAYER_III, bits);   // kbps
  sr := samplerate_table(mpeg, samples);        // Hz
  if (br <= 0) or (sr <= 0) then Exit(0);
  Result := (72 * br * 1000) div sr + pad;
end;

function mp3_calc_layer3_crc(const data: TBytes; headerOff, sideinfoOff, sidesize: Integer): Word;
var
  crc: Word;
  i: Integer;
begin
  crc := $FFFF;
  crc := Word((crc shl 8) xor CRC_TABLE[(crc shr 8) xor data[headerOff + 2]]);
  crc := Word((crc shl 8) xor CRC_TABLE[(crc shr 8) xor data[headerOff + 3]]);
  for i := 0 to sidesize - 1 do
    crc := Word((crc shl 8) xor CRC_TABLE[(crc shr 8) xor data[sideinfoOff + i]]);
  Result := crc;
end;

{ ======================= mp3_read_frame =========================== }

function mp3_read_frame(ctx: TPackMp3Ctx; const data: TBytes; offset, maxSize: Integer;
  out crcWarn: Boolean): TMp3Frame;
var
  frame: TMp3Frame;
  granule: TGranuleInfo;
  side_reader: TABitReader;
  sideBuf: TBytes;
  headerOff, sideinfoOff: Integer;
  crc: Word;
  nsb, nch, ngr, ch, gr: Integer;
  lsf: Boolean;
  h0, h1, h2, h3: Byte;
begin
  crcWarn := False;

  // need at least header + minimal side info
  if maxSize < 21 then Exit(nil);

  headerOff := offset;
  h0 := data[headerOff + 0];
  h1 := data[headerOff + 1];
  h2 := data[headerOff + 2];
  h3 := data[headerOff + 3];

  // sync + Layer III, any MPEG version; reject reserved version 0b01
  if (h0 <> $FF) or
     ((h1 and $E0) <> $E0) or
     (((h1 shr 3) and $3) = $1) or
     (((h1 shr 1) and $3) <> LAYER_III) then
    Exit(nil);

  frame := TMp3Frame.Create;
  frame.n := 0;

  frame.mpeg       := (h1 shr 3) and $3;
  frame.layer      := (h1 shr 1) and $3;
  frame.protection := ((h1 shr 0) and $1) xor 1;
  frame.bits       := (h2 shr 4) and $F;
  frame.samples    := (h2 shr 2) and $3;
  frame.padding    := (h2 shr 1) and $1;
  frame.privbit    := (h2 shr 0) and $1;
  frame.channels   := (h3 shr 6) and $3;
  frame.stereo_ms  := (h3 shr 5) and $1;
  frame.stereo_int := (h3 shr 4) and $1;
  frame.copyright  := (h3 shr 3) and $1;
  frame.original   := (h3 shr 2) and $1;
  frame.emphasis   := (h3 shr 0) and $3;

  // reject free-format / reserved values
  if (frame.bits = $0) or (frame.bits = $F) or (frame.samples = $3) then
  begin
    frame.Free;
    Exit(nil);
  end;

  if frame.channels = MP3_MONO then frame.nchannels := 1 else frame.nchannels := 2;
  nch := frame.nchannels;

  ngr := mp3_ngr(frame.mpeg);
  SetLength(frame.granules, nch, ngr);
  for ch := 0 to nch - 1 do
    for gr := 0 to ngr - 1 do
      frame.granules[ch][gr] := TGranuleInfo.Create;

  frame.frame_size := mp3_frame_bytes(frame.mpeg, frame.samples, frame.bits, frame.padding);

  // --- side info ---
  lsf := frame.mpeg <> MP3_V1_0;
  if lsf then
  begin
    if nch = 1 then nsb := 9 else nsb := 17;
  end
  else
  begin
    if nch = 1 then nsb := 17 else nsb := 32;
  end;
  frame.fixed_size := 4 + nsb + (Ord(frame.protection <> 0) * 2);

  if frame.fixed_size > maxSize then
  begin
    frame.Free;
    Exit(nil);
  end;

  if frame.protection = $1 then
  begin
    sideinfoOff := offset + 6;
    crc := (data[offset + 4] shl 8) + data[offset + 5];
    if crc <> mp3_calc_layer3_crc(data, headerOff, sideinfoOff, nsb) then
    begin
      ctx.ErrorMessage := 'crc checksum mismatch';
      ctx.ErrorLevel := 1;    // file might be broken (soft)
      crcWarn := True;
    end;
  end
  else
    sideinfoOff := offset + 4;

  // copy side info bytes into their own buffer for the bit reader
  SetLength(sideBuf, nsb);
  Move(data[sideinfoOff], sideBuf[0], nsb);
  side_reader := TABitReader.Create(sideBuf, nsb);
  try
    if lsf then
      frame.bit_reservoir := SmallInt(side_reader.Read(8))
    else
      frame.bit_reservoir := SmallInt(side_reader.Read(9));

    if lsf then
    begin
      if nch = 1 then frame.padbits := ShortInt(side_reader.Read(1))
      else frame.padbits := ShortInt(side_reader.Read(2));
    end
    else
    begin
      if nch = 1 then frame.padbits := ShortInt(side_reader.Read(5))
      else frame.padbits := ShortInt(side_reader.Read(3));
    end;

    if not lsf then
    begin
      for ch := 0 to nch - 1 do
      begin
        frame.granules[ch][0].share := ShortInt(side_reader.Read(4));
        if ngr > 1 then frame.granules[ch][1].share := 0;
      end;
    end
    else
      for ch := 0 to nch - 1 do
        frame.granules[ch][0].share := 0;

    for gr := 0 to ngr - 1 do
      for ch := 0 to nch - 1 do
      begin
        granule := frame.granules[ch][gr];
        granule.main_data_bit := SmallInt(side_reader.Read(12));
        granule.big_val_pairs := SmallInt(side_reader.Read(9));
        granule.global_gain   := SmallInt(side_reader.Read(8));
        if lsf then
        begin
          granule.scalefac_compress := SmallInt(side_reader.Read(9));
          granule.slength := 0;
        end
        else
        begin
          granule.slength := ShortInt(side_reader.Read(4));
          granule.scalefac_compress := 0;
        end;
        granule.window_switching := ShortInt(side_reader.Read(1));

        if granule.window_switching = 0 then
        begin
          // normal blocks
          granule.region_table[0] := ShortInt(side_reader.Read(5));
          granule.region_table[1] := ShortInt(side_reader.Read(5));
          granule.region_table[2] := ShortInt(side_reader.Read(5));
          granule.region0_size := ShortInt(side_reader.Read(4));
          granule.region1_size := ShortInt(side_reader.Read(3));
          if granule.region0_size + granule.region1_size > 20 then
          begin
            ctx.ErrorMessage := 'region size out of bounds';
            ctx.ErrorLevel := 2;
            side_reader.Free;
            frame.Free;
            Exit(nil);
          end;
          granule.region_bound[0] :=
            bandwidth_bounds(frame.mpeg, frame.samples, granule.region0_size + 1);
          granule.region_bound[1] :=
            bandwidth_bounds(frame.mpeg, frame.samples,
              granule.region0_size + granule.region1_size + 2);
          granule.region_bound[2] := Clamped(0, 576, granule.big_val_pairs shl 1);
          if granule.region_bound[0] > granule.region_bound[2] then
          begin
            granule.region_bound[0] := granule.region_bound[2];
            granule.region_bound[1] := granule.region_bound[2];
          end
          else if granule.region_bound[1] > granule.region_bound[2] then
            granule.region_bound[1] := granule.region_bound[2];
          granule.block_type := LONG_BLOCK;
          granule.mixed_flag := 0;
          granule.sb_gain[0] := 0;
          granule.sb_gain[1] := 0;
          granule.sb_gain[2] := 0;
        end
        else
        begin
          // special blocks
          granule.block_type := ShortInt(side_reader.Read(2));
          granule.mixed_flag := ShortInt(side_reader.Read(1));
          granule.region_table[0] := ShortInt(side_reader.Read(5));
          granule.region_table[1] := ShortInt(side_reader.Read(5));
          granule.sb_gain[0] := ShortInt(side_reader.Read(3));
          granule.sb_gain[1] := ShortInt(side_reader.Read(3));
          granule.sb_gain[2] := ShortInt(side_reader.Read(3));
          if granule.block_type <> SHORT_BLOCK then
          begin
            granule.region0_size := 8;
            granule.region1_size := 0;
            granule.region_bound[0] :=
              bandwidth_bounds(frame.mpeg, frame.samples, 8);
          end
          else
          begin
            granule.region0_size := 9;
            granule.region1_size := 0;
            granule.region_bound[0] :=
              bandwidth_bounds_short(frame.mpeg, frame.samples, 9 div 3) * 3;
          end;
          granule.region_bound[1] := Clamped(0, 576, granule.big_val_pairs shl 1);
          if granule.region_bound[0] > granule.region_bound[1] then
            granule.region_bound[0] := granule.region_bound[1];
          granule.region_bound[2] := granule.region_bound[1];
          granule.region_table[2] := 0;
        end;

        if lsf then granule.preemphasis := 0
        else granule.preemphasis := ShortInt(side_reader.Read(1));
        granule.coarse_scalefactors := ShortInt(side_reader.Read(1));
        granule.select_htabB := ShortInt(side_reader.Read(1));
        granule.sv_bound := 0;

        if granule.main_data_bit = 0 then
          if (granule.big_val_pairs <> 0) or (granule.slength <> 0) or
             (granule.scalefac_compress <> 0) then
            frame.n := -1;   // trouble indicator
      end;
  finally
    side_reader.Free;
  end;

  // total main data size
  frame.main_bits := 0;
  for gr := 0 to ngr - 1 do
    for ch := 0 to nch - 1 do
      frame.main_bits := frame.main_bits + frame.granules[ch][gr].main_data_bit;
  frame.main_size := (frame.main_bits + 7) shr 3;

  frame.aux_size :=
    frame.frame_size - frame.fixed_size + frame.bit_reservoir - frame.main_size;

  Result := frame;
end;

end.
