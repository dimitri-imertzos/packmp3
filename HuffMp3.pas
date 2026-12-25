unit HuffMp3;

{ ======================================================================
  Pure Delphi port of huffmp3.h / huffmp3.cpp from packMP3.

  MP3 Huffman decoding (THuffmanReader) and encoding (THuffmanWriter),
  built on the bitwise readers/writers in BitOps and the flattened
  Huffman tables in HuffMp3Tbl.

  The C code used raw pointers into the huffman tables:
    decode_pair walked (table+ext) over a huffman_conv_set array;
    encode_pair indexed hcodes[v0][v1] over a huffman_code** .
  Here those tables are flattened to index form (see HuffMp3Tbl), so:
    * a decode "table" is identified by a convset base index; ext is a
      relative offset added to that base to reach a sibling convset.
    * an encode "table" is identified by a rowBase into ENC_ROWOFF; a row
      v0 gives an absolute base into ENC_CODE, then +v1 for the code.

  Target: Delphi 10.x / 11 / 12.
  ====================================================================== }

interface

uses
  {$IFDEF FPC}
  SysUtils,
  {$ELSE}
  System.SysUtils,
  {$ENDIF}
  BitOps, HuffMp3Tbl;

const
  BIT_BUFFER_SIZE = 16;   // careful changing this; must be >= 8 and >= HWIDTH_MAX

type
  { --------------------------------------------------------------------
    huffman decoding / data reading (huffman_reader)
    -------------------------------------------------------------------- }
  THuffmanReader = class
  private
    FBitReader: TABitReader;
    FBitBuffer: Cardinal;
    FCount: Integer;
    procedure AdvanceBitstream(n: Integer); inline;
    procedure AdvanceBitstream1; inline;
  public
    constructor Create(const AData: TBytes; ASize: Integer);
    destructor Destroy; override;

    { convsetBase identifies the decode table (a group of sibling convsets
      in the CONVSET array). vals returns [v0, v1]. }
    procedure DecodePair(convsetBase: Integer; var vals: array of Byte);
    { small-value quadruple: convsetBase identifies a single-convset table;
      vals returns 4 bytes. }
    procedure DecodeQuadruple(convsetBase: Integer; var vals: array of Byte);

    function ReadBits(n: Integer): Cardinal;
    function ReadBit: Byte;
    procedure ResetCounter;
    function GetCount: Integer;
    procedure RewindBits(n: Integer);
    procedure SetPos(pbyte, pbit: Integer);
    function GetPos: Integer;
  end;

  { --------------------------------------------------------------------
    huffman encoding / data writing (huffman_writer)
    -------------------------------------------------------------------- }
  THuffmanWriter = class
  private
    FBitWriter: TABitWriter;
    FCount: Integer;
  public
    constructor Create(adds: Integer);
    destructor Destroy; override;

    { encode a big-value pair. rowBase = BV_ENC_TABLE[t].rowBase; vals=[v0,v1]. }
    procedure EncodePair(rowBase: Integer; const vals: array of Byte);
    { encode a small-value quadruple. rowBase identifies the small-value enc
      table row (htabA/htabB); vals = 4 flags (0/1). }
    procedure EncodeQuadruple(rowBase: Integer; const vals: array of Byte);

    procedure WriteBits(bits: Cardinal; n: Integer);
    procedure WriteBit(bit: Byte);
    procedure ResetCounter;
    function GetCount: Integer;
    function GetPtr: TBytes;
    function GetPos: Integer;
  end;

{ small-value quadruple abs conversion table (was sv_qconv_abs[16][4]) }
const
  SV_QCONV_ABS: array[0..15, 0..3] of Byte = (
    (0,0,0,0),(0,0,0,1),(0,0,1,0),(0,0,1,1),
    (0,1,0,0),(0,1,0,1),(0,1,1,0),(0,1,1,1),
    (1,0,0,0),(1,0,0,1),(1,0,1,0),(1,0,1,1),
    (1,1,0,0),(1,1,0,1),(1,1,1,0),(1,1,1,1)
  );

implementation

{ ========================= THuffmanReader =========================== }

constructor THuffmanReader.Create(const AData: TBytes; ASize: Integer);
begin
  inherited Create;
  FBitReader := TABitReader.Create(AData, ASize);
  FBitBuffer := FBitReader.Read(BIT_BUFFER_SIZE);
  FCount := 0;
end;

destructor THuffmanReader.Destroy;
begin
  FBitReader.Free;
  inherited Destroy;
end;

procedure THuffmanReader.DecodePair(convsetBase: Integer; var vals: array of Byte);
var
  ext: Integer;
  cs: THuffConvSet;
  cnv: THuffConv;
begin
  // walk sibling convsets until ext = -1
  ext := 0;
  repeat
    cs := CONVSET[convsetBase + ext];
    cnv := CONV[cs.convBase + (FBitBuffer shr (BIT_BUFFER_SIZE - cs.hwidth))];
    AdvanceBitstream(cnv.len);
    ext := cnv.ext;
  until ext = -1;

  vals[0] := Byte(cnv.v0);
  vals[1] := Byte(cnv.v1);
end;

procedure THuffmanReader.DecodeQuadruple(convsetBase: Integer; var vals: array of Byte);
var
  cs: THuffConvSet;
  cnv: THuffConv;
  i: Integer;
begin
  cs := CONVSET[convsetBase];
  cnv := CONV[cs.convBase + (FBitBuffer shr (BIT_BUFFER_SIZE - cs.hwidth))];
  AdvanceBitstream(cnv.len);
  for i := 0 to 3 do
    vals[i] := SV_QCONV_ABS[cnv.v0, i];
end;

function THuffmanReader.ReadBits(n: Integer): Cardinal;
var
  bits: Cardinal;
begin
  if n <= BIT_BUFFER_SIZE then
    bits := FBitBuffer shr (BIT_BUFFER_SIZE - n)
  else
    bits := (FBitBuffer shl (n - BIT_BUFFER_SIZE)) or
            FBitReader.Read(n - BIT_BUFFER_SIZE);
  AdvanceBitstream(n);
  Result := bits;
end;

function THuffmanReader.ReadBit: Byte;
begin
  Result := Byte(FBitBuffer shr (BIT_BUFFER_SIZE - 1));
  AdvanceBitstream1;
end;

procedure THuffmanReader.ResetCounter;
begin
  FCount := 0;
end;

function THuffmanReader.GetCount: Integer;
begin
  Result := FCount;
end;

procedure THuffmanReader.RewindBits(n: Integer);
begin
  FBitReader.RewindBits(n + BIT_BUFFER_SIZE);
  FBitBuffer := FBitReader.Read(BIT_BUFFER_SIZE);
  if FCount > n then
    FCount := FCount - n
  else
    FCount := 0;
end;

procedure THuffmanReader.SetPos(pbyte, pbit: Integer);
begin
  FBitReader.SetPos(pbyte, pbit);
  FBitBuffer := FBitReader.Read(BIT_BUFFER_SIZE);
end;

function THuffmanReader.GetPos: Integer;
begin
  Result := FBitReader.GetPos -
    (BIT_BUFFER_SIZE + (8 - FBitReader.GetBitP)) div 8;
end;

procedure THuffmanReader.AdvanceBitstream(n: Integer);
begin
  if n >= BIT_BUFFER_SIZE then
    FBitBuffer := FBitReader.Read(BIT_BUFFER_SIZE)
  else
    FBitBuffer := ((FBitBuffer shl n) or FBitReader.Read(n)) and
                  ((Cardinal(1) shl BIT_BUFFER_SIZE) - 1);
  Inc(FCount, n);
end;

procedure THuffmanReader.AdvanceBitstream1;
begin
  FBitBuffer := ((FBitBuffer shl 1) or FBitReader.ReadBit) and
                ((Cardinal(1) shl BIT_BUFFER_SIZE) - 1);
  Inc(FCount);
end;

{ ========================= THuffmanWriter =========================== }

constructor THuffmanWriter.Create(adds: Integer);
begin
  inherited Create;
  if adds = 0 then
    adds := 5 * 1024 * 1024;
  FBitWriter := TABitWriter.Create(adds);
  FCount := 0;
end;

destructor THuffmanWriter.Destroy;
begin
  FBitWriter.Free;
  inherited Destroy;
end;

procedure THuffmanWriter.EncodePair(rowBase: Integer; const vals: array of Byte);
var
  rowAbs: Integer;      // absolute index into ENC_CODE for row v0
  hcode: THuffCode;
begin
  // ENC_ROWOFF[rowBase + v0] gives the absolute base of that row in ENC_CODE
  rowAbs := ENC_ROWOFF[rowBase + vals[0]];
  hcode := ENC_CODE[rowAbs + vals[1]];
  WriteBits(hcode.code, hcode.len);
end;

procedure THuffmanWriter.EncodeQuadruple(rowBase: Integer; const vals: array of Byte);
var
  bits, i: Integer;
  rowAbs: Integer;
  hcode: THuffCode;
begin
  bits := 0;
  for i := 0 to 3 do
  begin
    bits := bits shl 1;
    if vals[i] <> 0 then
      bits := bits or 1;
  end;
  // small-value tables are a single flat huffman_code[16]; rowBase points at
  // a one-entry ENC_ROWOFF whose value is the base of that array in ENC_CODE
  rowAbs := ENC_ROWOFF[rowBase];
  hcode := ENC_CODE[rowAbs + bits];
  WriteBits(hcode.code, hcode.len);
end;

procedure THuffmanWriter.WriteBits(bits: Cardinal; n: Integer);
begin
  FBitWriter.Write(bits, n);
  Inc(FCount, n);
end;

procedure THuffmanWriter.WriteBit(bit: Byte);
begin
  FBitWriter.WriteBit(bit);
  Inc(FCount);
end;

procedure THuffmanWriter.ResetCounter;
begin
  FCount := 0;
end;

function THuffmanWriter.GetCount: Integer;
begin
  Result := FCount;
end;

function THuffmanWriter.GetPtr: TBytes;
begin
  Result := FBitWriter.GetPtr;
end;

function THuffmanWriter.GetPos: Integer;
begin
  Result := FBitWriter.GetPos;
end;

end.
