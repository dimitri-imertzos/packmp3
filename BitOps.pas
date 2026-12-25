unit BitOps;

{ ======================================================================
  Pure Delphi port of bitops.h / bitops.cpp from packMP3.

  Bitwise / bytewise array readers and writers, plus a unified
  file / memory / stream I/O class.

  Original C++ used raw malloc/realloc buffers and FILE*. This port uses
  Delphi dynamic byte arrays (TBytes) and TStream. Class and method names
  are kept close to the originals so the dependent modules
  (aricoder, huffmp3, packmp3) port cleanly on top of this.

  Target: Delphi 10.x / 11 / 12 (relies on TBytes, inline, TStream).
  ====================================================================== }

interface

uses
  {$IFDEF FPC}
  SysUtils, Classes;
  {$ELSE}
  System.SysUtils, System.Classes;
  {$ENDIF}

const
  { source / stream type constants (were TYPE_* macros) }
  TYPE_FILE   = 0;
  TYPE_MEMORY = 1;
  TYPE_STREAM = 2;

  { io mode constants (were MODE_* macros) }
  MODE_READ  = 0;
  MODE_WRITE = 1;

  BTST_BUFF = 1024 * 1024;

{ ----------------------------------------------------------------------
  bit macros from bitops.h, as inline functions.

  In C these operate on unsigned char / unsigned int with well-defined
  unsigned shift behaviour. Here we use Cardinal (UInt32) throughout to
  match that, and the callers pass byte values in.
  ---------------------------------------------------------------------- }

function RBITS(c, n: Cardinal): Cardinal; inline;      // right n bits of a byte
function LBITS(c, n: Cardinal): Cardinal; inline;      // left  n bits of a byte
function MBITS(c, l, r: Cardinal): Cardinal; inline;   // middle bits of a byte
function RBITS32(c, n: Cardinal): Cardinal; inline;
function LBITS32(c, n: Cardinal): Cardinal; inline;
function MBITS32(c, l, r: Cardinal): Cardinal; inline;
function BITN(c, n: Cardinal): Cardinal; inline;       // n-th bit
function FDIV2(v, p: Integer): Integer; inline;        // signed divide by 2^p

type
  { --------------------------------------------------------------------
    class to read arrays bitwise  (abitreader)
    -------------------------------------------------------------------- }
  TABitReader = class
  private
    FData: TBytes;   // NOT owned - borrowed reference to caller's buffer
    FLByte: Integer; // length in bytes
    FCByte: Integer; // current byte
    FCBit: Integer;  // bits left in current byte (8..1)
  public
    Eof: Boolean;
    PEof: Integer;   // # of bits requested past end of data

    { array is borrowed, not copied and not freed by this class }
    constructor Create(const AArray: TBytes; ASize: Integer);
    function Read(nbits: Integer): Cardinal;
    function ReadBit: Byte;
    function Unpad(FillBit: Byte): Byte;
    function GetPos: Integer;
    function GetBitP: Integer;
    procedure SetPos(PByte, PBit: Integer);
    procedure RewindBits(nbits: Integer);
  end;

  { --------------------------------------------------------------------
    class to write arrays bitwise  (abitwriter)
    -------------------------------------------------------------------- }
  TABitWriter = class
  private
    FData: TBytes;
    FDSize: Integer; // allocated capacity
    FAdds: Integer;  // growth increment
    FCByte: Integer;
    FCBit: Integer;
    procedure EnsureCapacity(NeededByte: Integer);
  public
    Error: Boolean;
    FillBit: Byte;

    constructor Create(ASize: Integer);
    procedure Write(Val: Cardinal; nbits: Integer);
    procedure WriteBit(Bit: Byte);
    procedure Pad(AFillBit: Byte);
    { returns the finished buffer, trimmed to actual length (Length = GetPos) }
    function GetPtr: TBytes;
    function GetPos: Integer;
    function GetBitP: Integer;
  end;

  { --------------------------------------------------------------------
    class to read arrays bytewise  (abytereader)
    -------------------------------------------------------------------- }
  TAByteReader = class
  private
    FData: TBytes;   // borrowed
    FLByte: Integer;
    FCByte: Integer;
  public
    Eof: Boolean;

    constructor Create(const AArray: TBytes; ASize: Integer);
    { read 1 byte; returns count read (0 or 1) }
    function Read(var AByte: Byte): Integer; overload;
    { read n bytes into ABuf starting at AOffset; returns count read }
    function ReadN(var ABuf: TBytes; AOffset, n: Integer): Integer;
    procedure Seek(Pos: Integer);
    function GetSize: Integer;
    function GetPos: Integer;
  end;

  { --------------------------------------------------------------------
    class to write arrays bytewise  (abytewriter)
    -------------------------------------------------------------------- }
  TAByteWriter = class
  private
    FData: TBytes;
    FDSize: Integer;
    FAdds: Integer;
    FCByte: Integer;
    procedure EnsureCapacity(NeededByte: Integer);
  public
    Error: Boolean;

    constructor Create(ASize: Integer);
    procedure Write(AByte: Byte); overload;
    { write n bytes from ABuf starting at AOffset }
    procedure WriteN(const ABuf: TBytes; AOffset, n: Integer);
    { returns finished buffer trimmed to actual length }
    function GetPtr: TBytes;
    { returns internal buffer WITHOUT trimming (length may exceed GetPos) }
    function PeekPtr: TBytes;
    function GetPos: Integer;
    procedure Reset;
  end;

  { --------------------------------------------------------------------
    unified input / output from file, memory, or stream  (iostream)

    NOTE: the original "stream" type meant C stdin/stdout. In Delphi we
    generalise it to an arbitrary TStream you supply. For file type you
    pass a filename (string) via CreateFile; for memory you pass a TBytes
    via CreateMem; for stream you pass a TStream via CreateStream.
    -------------------------------------------------------------------- }
  TIOStream = class
  private
    FMWrt: TAByteWriter;
    FMRdr: TAByteReader;

    FFileStream: TStream;    // used for TYPE_FILE and TYPE_STREAM
    FOwnsFileStream: Boolean;

    FFileName: string;       // for TYPE_FILE (needed on switch_mode reopen)
    FExtStream: TStream;     // for TYPE_STREAM (external, not owned)

    FSource: TBytes;         // for TYPE_MEMORY read source
    FSrcType: Integer;
    FSrcSize: Integer;
    FMode: Integer;

    procedure OpenFile;
    procedure OpenMem;
    procedure OpenStream;

    function WriteFile(const From: TBytes; Off, Count: Integer): Integer;
    function ReadFile(var ATo: TBytes; Off, Count: Integer): Integer;
    function WriteMem(const From: TBytes; Off, Count: Integer): Integer;
    function ReadMem(var ATo: TBytes; Off, Count: Integer): Integer;
  public
    { file source: AName = path, AMode = MODE_READ / MODE_WRITE }
    constructor CreateFile(const AName: string; AMode: Integer);
    { memory source: ASource = initial data (read) or capacity hint (write) }
    constructor CreateMem(const ASource: TBytes; ASrcSize, AMode: Integer);
    { generic stream source: AStream external, not freed here }
    constructor CreateStream(AStream: TStream; AMode: Integer);
    destructor Destroy; override;

    procedure SwitchMode;
    { read Count items of TpSize bytes each into ATo; returns item count }
    function Read(var ATo: TBytes; TpSize, DtSize: Integer): Integer;
    { write Count items of TpSize bytes each from From; returns item count }
    function Write(const From: TBytes; TpSize, DtSize: Integer): Integer;
    function Flush: Integer;
    function Rewind: Integer;
    function GetPos: Integer;
    function GetSize: Integer;
    { valid only for memory mode; returns current buffer }
    function GetPtr: TBytes;
    function ChkErr: Boolean;
    function ChkEof: Boolean;
  end;

implementation

{ ====================== bit macro helpers ============================ }

function RBITS(c, n: Cardinal): Cardinal;
begin
  Result := c and ($FF shr (8 - n));
end;

function LBITS(c, n: Cardinal): Cardinal;
begin
  Result := c shr (8 - n);
end;

function MBITS(c, l, r: Cardinal): Cardinal;
begin
  Result := RBITS(c, l) shr r;
end;

function RBITS32(c, n: Cardinal): Cardinal;
begin
  Result := c and ($FFFFFFFF shr (32 - n));
end;

function LBITS32(c, n: Cardinal): Cardinal;
begin
  Result := c shr (32 - n);
end;

function MBITS32(c, l, r: Cardinal): Cardinal;
begin
  Result := RBITS32(c, l) shr r;
end;

function BITN(c, n: Cardinal): Cardinal;
begin
  Result := (c shr n) and $1;
end;

function FDIV2(v, p: Integer): Integer;
begin
  if v < 0 then
    Result := -((-v) shr p)
  else
    Result := v shr p;
end;

{ ========================== TABitReader ============================== }

constructor TABitReader.Create(const AArray: TBytes; ASize: Integer);
begin
  inherited Create;
  FCByte := 0;
  FCBit := 8;
  PEof := 0;
  Eof := False;
  FData := AArray;   // reference copy; TBytes is a managed reference, no data copy semantics
  FLByte := ASize;
end;

function TABitReader.Read(nbits: Integer): Cardinal;
begin
  Result := 0;

  // safety check for eof
  if Eof then
  begin
    Inc(PEof, nbits);
    Exit(0);
  end;

  while nbits >= FCBit do
  begin
    Dec(nbits, FCBit);
    Result := Result or (RBITS(FData[FCByte], FCBit) shl nbits);
    FCBit := 8;
    Inc(FCByte);
    if FCByte >= FLByte then
    begin
      PEof := nbits;
      Eof := True;
      Exit(Result);
    end;
  end;

  if nbits > 0 then
  begin
    Result := Result or MBITS(FData[FCByte], FCBit, FCBit - nbits);
    Dec(FCBit, nbits);
  end;
end;

function TABitReader.ReadBit: Byte;
begin
  // safety check for eof
  if Eof then
  begin
    Inc(PEof);
    Exit(0);
  end;

  Dec(FCBit);
  Result := BITN(FData[FCByte], FCBit);
  if FCBit = 0 then
  begin
    Inc(FCByte);
    if FCByte = FLByte then
      Eof := True;
    FCBit := 8;
  end;
end;

function TABitReader.Unpad(FillBit: Byte): Byte;
begin
  if (FCBit = 8) or Eof then
    Exit(FillBit)
  else
  begin
    Result := Read(1);
    while FCBit <> 8 do
      Read(1);
  end;
end;

function TABitReader.GetPos: Integer;
begin
  Result := FCByte;
end;

function TABitReader.GetBitP: Integer;
begin
  Result := FCBit;
end;

procedure TABitReader.SetPos(PByte, PBit: Integer);
begin
  if PByte < FLByte then
  begin
    Eof := False;
    FCByte := PByte;
    FCBit := PBit;
  end
  else
  begin
    Eof := True;
    FCByte := FLByte;
    FCBit := 8;
    PEof := ((PByte - FLByte) * 8) + 8 - PBit;
  end;
end;

procedure TABitReader.RewindBits(nbits: Integer);
begin
  if Eof then
  begin
    if nbits > PEof then
      Dec(nbits, PEof)
    else
    begin
      Dec(PEof, nbits);
      Exit;
    end;
    Eof := False;
  end;

  Inc(FCBit, nbits);
  while FCBit > 8 do
  begin
    Dec(FCByte);
    Dec(FCBit, 8);
  end;
  if FCByte < 0 then
  begin
    FCByte := 0;
    FCBit := 8;
  end;
end;

{ ========================== TABitWriter ============================== }

constructor TABitWriter.Create(ASize: Integer);
begin
  inherited Create;
  FillBit := 1;
  FAdds := 65536;
  FCByte := 0;
  FCBit := 8;
  Error := False;

  if ASize > 0 then
    FDSize := ASize
  else
    FDSize := FAdds;

  SetLength(FData, FDSize);
  // TBytes from SetLength is already zero-filled
end;

procedure TABitWriter.EnsureCapacity(NeededByte: Integer);
var
  OldSize: Integer;
begin
  if NeededByte > (FDSize - 5) then
  begin
    OldSize := FDSize;
    Inc(FDSize, FAdds);
    try
      SetLength(FData, FDSize);
    except
      Error := True;
      Exit;
    end;
    // zero the newly grown region (SetLength preserves old, zero-fills new,
    // but we mirror the original explicit clear from cbyte+1)
    FillChar(FData[OldSize], FDSize - OldSize, 0);
  end;
end;

procedure TABitWriter.Write(Val: Cardinal; nbits: Integer);
begin
  if Error then Exit;

  EnsureCapacity(FCByte);
  if Error then Exit;

  while nbits >= FCBit do
  begin
    FData[FCByte] := FData[FCByte] or Byte(MBITS32(Val, nbits, nbits - FCBit));
    Dec(nbits, FCBit);
    Inc(FCByte);
    FCBit := 8;
  end;

  if nbits > 0 then
  begin
    FData[FCByte] := FData[FCByte] or Byte(RBITS32(Val, nbits) shl (FCBit - nbits));
    Dec(FCBit, nbits);
  end;
end;

procedure TABitWriter.WriteBit(Bit: Byte);
begin
  if Error then Exit;

  if Bit <> 0 then
  begin
    Dec(FCBit);
    FData[FCByte] := FData[FCByte] or (Byte($1) shl FCBit);
  end
  else
    Dec(FCBit);

  if FCBit = 0 then
  begin
    Inc(FCByte);
    EnsureCapacity(FCByte);
    if Error then Exit;
    FCBit := 8;
  end;
end;

procedure TABitWriter.Pad(AFillBit: Byte);
begin
  while FCBit < 8 do
    Write(AFillBit, 1);
end;

function TABitWriter.GetPtr: TBytes;
begin
  // data is padded here
  Pad(FillBit);
  // trim to actual number of bytes written
  SetLength(FData, FCByte);
  Result := FData;
end;

function TABitWriter.GetPos: Integer;
begin
  Result := FCByte;
end;

function TABitWriter.GetBitP: Integer;
begin
  Result := FCBit;
end;

{ ========================== TAByteReader ============================= }

constructor TAByteReader.Create(const AArray: TBytes; ASize: Integer);
begin
  inherited Create;
  FCByte := 0;
  Eof := False;
  FData := AArray;
  FLByte := ASize;
  if (Length(FData) = 0) or (FLByte = 0) then
    Eof := True;
end;

function TAByteReader.Read(var AByte: Byte): Integer;
begin
  if FCByte >= FLByte then
  begin
    FCByte := FLByte;
    Eof := True;
    Result := 0;
  end
  else
  begin
    AByte := FData[FCByte];
    Inc(FCByte);
    Result := 1;
  end;
end;

function TAByteReader.ReadN(var ABuf: TBytes; AOffset, n: Integer): Integer;
var
  nl, i: Integer;
begin
  nl := FLByte - FCByte;
  if nl < n then
  begin
    for i := 0 to nl - 1 do
      ABuf[AOffset + i] := FData[FCByte + i];
    FCByte := FLByte;
    Eof := True;
    Result := nl;
  end
  else
  begin
    for i := 0 to n - 1 do
      ABuf[AOffset + i] := FData[FCByte + i];
    Inc(FCByte, n);
    Result := n;
  end;
end;

procedure TAByteReader.Seek(Pos: Integer);
begin
  if Pos >= FLByte then
  begin
    FCByte := FLByte;
    Eof := True;
  end
  else
  begin
    FCByte := Pos;
    Eof := False;
  end;
end;

function TAByteReader.GetSize: Integer;
begin
  Result := FLByte;
end;

function TAByteReader.GetPos: Integer;
begin
  Result := FCByte;
end;

{ ========================== TAByteWriter ============================= }

constructor TAByteWriter.Create(ASize: Integer);
begin
  inherited Create;
  FAdds := 65536;
  FCByte := 0;
  Error := False;
  if ASize > 0 then
    FDSize := ASize
  else
    FDSize := FAdds;
  SetLength(FData, FDSize);
end;

procedure TAByteWriter.EnsureCapacity(NeededByte: Integer);
begin
  while NeededByte >= (FDSize - 2) do
  begin
    Inc(FDSize, FAdds);
    try
      SetLength(FData, FDSize);
    except
      Error := True;
      Exit;
    end;
  end;
end;

procedure TAByteWriter.Write(AByte: Byte);
begin
  if Error then Exit;
  EnsureCapacity(FCByte);
  if Error then Exit;
  FData[FCByte] := AByte;
  Inc(FCByte);
end;

procedure TAByteWriter.WriteN(const ABuf: TBytes; AOffset, n: Integer);
var
  i: Integer;
begin
  if Error then Exit;
  EnsureCapacity(FCByte + n);
  if Error then Exit;
  for i := 0 to n - 1 do
  begin
    FData[FCByte] := ABuf[AOffset + i];
    Inc(FCByte);
  end;
end;

function TAByteWriter.GetPtr: TBytes;
begin
  if Error then Exit(nil);
  SetLength(FData, FCByte);
  Result := FData;
end;

function TAByteWriter.PeekPtr: TBytes;
begin
  Result := FData;
end;

function TAByteWriter.GetPos: Integer;
begin
  Result := FCByte;
end;

procedure TAByteWriter.Reset;
begin
  FCByte := 0;
end;

{ ============================ TIOStream ============================== }

constructor TIOStream.CreateFile(const AName: string; AMode: Integer);
begin
  inherited Create;
  FSrcType := TYPE_FILE;
  FMode := AMode;
  FFileName := AName;
  OpenFile;
end;

constructor TIOStream.CreateMem(const ASource: TBytes; ASrcSize, AMode: Integer);
begin
  inherited Create;
  FSrcType := TYPE_MEMORY;
  FMode := AMode;
  FSource := ASource;
  FSrcSize := ASrcSize;
  OpenMem;
end;

constructor TIOStream.CreateStream(AStream: TStream; AMode: Integer);
begin
  inherited Create;
  FSrcType := TYPE_STREAM;
  FMode := AMode;
  FExtStream := AStream;
  OpenStream;
end;

destructor TIOStream.Destroy;
var
  Buf: TBytes;
begin
  // if stream write mode: flush accumulated memory to the external stream
  if FSrcType = TYPE_STREAM then
  begin
    if FMode = MODE_WRITE then
      if (FMWrt <> nil) and (not FMWrt.Error) then
      begin
        Buf := FMWrt.GetPtr;
        if (FExtStream <> nil) and (Length(Buf) > 0) then
          FExtStream.WriteBuffer(Buf[0], Length(Buf));
      end;
  end;

  if FSrcType = TYPE_FILE then
  begin
    if FFileStream <> nil then
    begin
      if FOwnsFileStream then
        FFileStream.Free;
      FFileStream := nil;
    end;
  end;

  FMRdr.Free;
  FMWrt.Free;
  inherited Destroy;
end;

procedure TIOStream.OpenFile;
begin
  if FMode = MODE_READ then
    FFileStream := TFileStream.Create(FFileName, fmOpenRead or fmShareDenyWrite)
  else
    FFileStream := TFileStream.Create(FFileName, fmCreate);
  FOwnsFileStream := True;
end;

procedure TIOStream.OpenMem;
begin
  if FMode = MODE_READ then
    FMRdr := TAByteReader.Create(FSource, FSrcSize)
  else
    FMWrt := TAByteWriter.Create(FSrcSize);
end;

procedure TIOStream.OpenStream;
var
  Buffer: TBytes;
  StrWrt: TAByteWriter;
  i: Integer;
begin
  if FMode = MODE_READ then
  begin
    // slurp the whole external stream into a memory reader
    StrWrt := TAByteWriter.Create(0);
    try
      SetLength(Buffer, BTST_BUFF);
      repeat
        i := FExtStream.Read(Buffer[0], BTST_BUFF);
        if i > 0 then
          StrWrt.WriteN(Buffer, 0, i);
      until i <= 0;

      if StrWrt.Error then
      begin
        FSource := nil;
        FSrcSize := 0;
      end
      else
      begin
        FSource := StrWrt.GetPtr;
        FSrcSize := StrWrt.GetPos;
      end;
    finally
      StrWrt.Free;
    end;
    FMRdr := TAByteReader.Create(FSource, FSrcSize);
  end
  else
    // for writing, accumulate in a memory writer; flushed in Destroy
    FMWrt := TAByteWriter.Create(FSrcSize);
end;

procedure TIOStream.SwitchMode;
var
  Buf: TBytes;
begin
  if ChkErr then Exit;

  if FMode = MODE_READ then
  begin
    // reading -> writing (data may be lost)
    case FSrcType of
      TYPE_FILE:
        begin
          FFileStream.Free;
          FFileStream := TFileStream.Create(FFileName, fmCreate);
          FOwnsFileStream := True;
        end;
      TYPE_MEMORY, TYPE_STREAM:
        begin
          FreeAndNil(FMRdr);
          FMWrt := TAByteWriter.Create(FSrcSize);
        end;
    end;
    FMode := MODE_WRITE;
  end
  else
  begin
    // writing -> reading
    case FSrcType of
      TYPE_FILE:
        begin
          FFileStream.Free;
          FFileStream := TFileStream.Create(FFileName, fmOpenRead or fmShareDenyWrite);
          FOwnsFileStream := True;
        end;
      TYPE_MEMORY, TYPE_STREAM:
        begin
          Buf := FMWrt.GetPtr;
          FSource := Buf;
          FSrcSize := FMWrt.GetPos;
          FreeAndNil(FMWrt);
          FMRdr := TAByteReader.Create(FSource, FSrcSize);
        end;
    end;
    FMode := MODE_READ;
  end;
end;

function TIOStream.Read(var ATo: TBytes; TpSize, DtSize: Integer): Integer;
begin
  if FSrcType = TYPE_FILE then
    Result := ReadFile(ATo, 0, TpSize * DtSize)
  else
    Result := ReadMem(ATo, 0, TpSize * DtSize);
  // caller-facing count is in items, matching original (/ tpsize)
  if TpSize > 0 then
    Result := Result div TpSize;
end;

function TIOStream.Write(const From: TBytes; TpSize, DtSize: Integer): Integer;
var
  n: Integer;
begin
  n := TpSize * DtSize;
  if FSrcType = TYPE_FILE then
    Result := WriteFile(From, 0, n)
  else
    Result := WriteMem(From, 0, n);
end;

function TIOStream.Flush: Integer;
begin
  // TFileStream writes immediately; nothing to flush at OS layer here
  Result := GetPos;
end;

function TIOStream.Rewind: Integer;
begin
  if FSrcType = TYPE_FILE then
    FFileStream.Seek(Int64(0), soBeginning)
  else if FMode = MODE_READ then
    FMRdr.Seek(0)
  else
    FMWrt.Reset;
  Result := GetPos;
end;

function TIOStream.GetPos: Integer;
begin
  if FSrcType = TYPE_FILE then
    Result := Integer(FFileStream.Position)
  else if FMode = MODE_READ then
    Result := FMRdr.GetPos
  else
    Result := FMWrt.GetPos;
end;

function TIOStream.GetSize: Integer;
var
  Pos: Int64;
begin
  if FMode = MODE_READ then
  begin
    if FSrcType = TYPE_FILE then
    begin
      Pos := FFileStream.Position;
      Result := Integer(FFileStream.Size);
      FFileStream.Position := Pos;
    end
    else
      Result := FMRdr.GetSize;
  end
  else
    Result := GetPos;
end;

function TIOStream.GetPtr: TBytes;
begin
  if FSrcType = TYPE_MEMORY then
  begin
    if FMode = MODE_READ then
      Result := FSource
    else
      Result := FMWrt.GetPtr;
  end
  else
    Result := nil;
end;

function TIOStream.ChkErr: Boolean;
begin
  Result := False;
  if (FMode <> MODE_READ) and (FMode <> MODE_WRITE) then
    Result := True;
  if (FSrcType <> TYPE_FILE) and (FSrcType <> TYPE_MEMORY) and
     (FSrcType <> TYPE_STREAM) then
    Result := True;

  if FSrcType = TYPE_FILE then
  begin
    if FFileStream = nil then
      Result := True;
  end
  else if FMode = MODE_READ then
  begin
    if FMRdr = nil then
      Result := True;
  end
  else
  begin
    if FMWrt = nil then
      Result := True
    else if FMWrt.Error then
      Result := True;
  end;
end;

function TIOStream.ChkEof: Boolean;
begin
  if FMode = MODE_READ then
  begin
    if FSrcType = TYPE_FILE then
      Result := FFileStream.Position >= FFileStream.Size
    else
      Result := FMRdr.Eof;
  end
  else
    Result := False;
end;

{ ---- private file/mem read/write helpers ---- }

function TIOStream.WriteFile(const From: TBytes; Off, Count: Integer): Integer;
begin
  if Count > 0 then
    Result := FFileStream.Write(From[Off], Count)
  else
    Result := 0;
end;

function TIOStream.ReadFile(var ATo: TBytes; Off, Count: Integer): Integer;
begin
  if Length(ATo) < Off + Count then
    SetLength(ATo, Off + Count);
  if Count > 0 then
    Result := FFileStream.Read(ATo[Off], Count)
  else
    Result := 0;
end;

function TIOStream.WriteMem(const From: TBytes; Off, Count: Integer): Integer;
begin
  FMWrt.WriteN(From, Off, Count);
  if FMWrt.Error then
    Result := 0
  else
    Result := Count;
end;

function TIOStream.ReadMem(var ATo: TBytes; Off, Count: Integer): Integer;
begin
  if Length(ATo) < Off + Count then
    SetLength(ATo, Off + Count);
  Result := FMRdr.ReadN(ATo, Off, Count);
end;

end.
