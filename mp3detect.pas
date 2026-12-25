unit mp3detect;

{
  MP3 header bit layout (MSB first, 32 bits total):

  syncword   [31..21]  11 bits  all 1s = $7FF
  IDex       [20]       1 bit   0=MPEG2.5, 1=not-MPEG2.5
  ID         [19]       1 bit   0=MPEG2,   1=MPEG1  (only meaningful when IDex=1)
  layer      [18..17]   2 bits  11=L1, 10=L2, 01=L3, 00=reserved
  protection [16]       1 bit   0=CRC present
  bitrate    [15..12]   4 bits  bitrate index
  frequency  [11..10]   2 bits  sample-rate index
  padding    [9]        1 bit   1=padding slot added
  privatex   [8]        1 bit   user bit
  mode       [7..6]     2 bits  00=stereo 01=joint 10=dual 11=mono
  mode_ext   [5..4]     2 bits  joint-stereo extension bits
  copyright  [3]        1 bit
  original   [2]        1 bit
  emphasis   [1..0]     2 bits  02 is forbidden/reserved
}

interface

uses
  SysUtils;

type
  TMPEGVersion = (mpegReserved, mpeg25, mpeg2, mpeg1);
  TMPEGLayer   = (layerReserved, layer3, layer2, layer1);

  TMP3FrameHeader = record
    // Raw bit fields
    Syncword    : Word;
    IDex        : Byte;
    ID          : Byte;
    LayerBits   : Byte;   // raw 2-bit value from header
    Protection  : Byte;   // 0 = CRC present
    BitRateIdx  : Byte;
    FreqIdx     : Byte;
    Padding     : Byte;
    Privatex    : Byte;
    Mode        : Byte;
    ModeExt     : Byte;
    Copyright   : Byte;
    Original    : Byte;
    Emphasis    : Byte;
    // Decoded
    MPEGVersion    : TMPEGVersion;
    MPEGLayer      : TMPEGLayer;
    BitrateKbps    : Integer;
    SampleRateHz   : Integer;
    SamplesPerFrame: Integer;
    FrameSize      : Integer;   // bytes, including header
    HasCRC         : Boolean;
    IsValid        : Boolean;
  end;

  TMP3DetectionResult = record
    IsMP3        : Boolean;
    StartPosition: Int64;
    StreamSize   : Int64;   // bytes from StartPosition to end of last frame
    TotalFrames  : Integer;
    FirstHeader  : TMP3FrameHeader;
  end;

function ParseMP3Header(const Data: TBytes; Position: Int64): TMP3FrameHeader;
function IsValidMP3Header(const H: TMP3FrameHeader): Boolean;
function FindMP3Sync(const Data: TBytes; StartPos: Int64): Int64;
function DetectMP3Stream(const Data: TBytes; StartPos: Int64 = 0;
  MinFrames: Integer = 6): TMP3DetectionResult;
function CalcMP3StreamSize(const Data: TBytes; StartPos: Int64): Int64;
function DetectMP3StreamRaw(Input: PByte; Size: NativeInt; StartPos: Int64;
  MinFrames: Integer): TMP3DetectionResult;
  // Add to interface:
function CalcMP3StreamSizeRaw(Input: PByte; Size: NativeInt): Int64;
function ParseMP3HeaderRaw(Input: PByte; Size: NativeInt;
  Position: Int64): TMP3FrameHeader;
implementation

const
  // VERSION_MAP keyed by (IDex shl 1) or ID
  VERSION_MAP: array[0..3] of TMPEGVersion = (
    mpeg25,        // 00  IDex=0,ID=0
    mpeg25,        // 01  IDex=0,ID=1  (IDex=0 always -> 2.5)
    mpeg2,         // 10  IDex=1,ID=0
    mpeg1          // 11  IDex=1,ID=1
  );

  // LAYER_MAP keyed by raw 2-bit layer field
  LAYER_MAP: array[0..3] of TMPEGLayer = (
    layerReserved, // 00
    layer3,        // 01
    layer2,        // 10
    layer1         // 11
  );

  // BITRATE_TABLE[VersionGroup][LayerGroup][BitrateIndex]
  // VersionGroup: 0=MPEG1, 1=MPEG2/2.5
  // LayerGroup:   0=L1,    1=L2,    2=L3
  // -1 = bad (index $F)
  BITRATE_TABLE: array[0..1, 0..2, 0..15] of Integer = (
    (  // MPEG1
      (0,32,64,96,128,160,192,224,256,288,320,352,384,416,448,-1), // L1
      (0,32,48,56, 64, 80, 96,112,128,160,192,224,256,320,384,-1), // L2
      (0,32,40,48, 56, 64, 80, 96,112,128,160,192,224,256,320,-1)  // L3
    ),
    (  // MPEG2 / MPEG2.5
      (0,32,48,56, 64, 80, 96,112,128,144,160,176,192,224,256,-1), // L1
      (0, 8,16,24, 32, 40, 48, 56, 64, 80, 96,112,128,144,160,-1), // L2
      (0, 8,16,24, 32, 40, 48, 56, 64, 80, 96,112,128,144,160,-1)  // L3
    )
  );

  // SAMPLERATE_TABLE[TMPEGVersion][FrequencyIndex]
  SAMPLERATE_TABLE: array[TMPEGVersion, 0..3] of Integer = (
    (     0,     0,     0, 0),  // mpegReserved
    (11025, 12000,  8000, 0),   // mpeg25
    (22050, 24000, 16000, 0),   // mpeg2
    (44100, 48000, 32000, 0)    // mpeg1
  );

  // SAMPLES_PER_FRAME[LayerGroup][VersionGroup]
  // LayerGroup: 0=L1, 1=L2, 2=L3
  // VersionGroup: 0=MPEG1, 1=MPEG2/2.5
  SAMPLES_PER_FRAME: array[0..2, 0..1] of Integer = (
    ( 384,  384),   // L1
    (1152, 1152),   // L2
    (1152,  576)    // L3 - half for MPEG2/2.5
  );



// Implementation:
function CalcMP3StreamSizeRaw(Input: PByte; Size: NativeInt): Int64;
var
  CurPos: Int64;
  H: TMP3FrameHeader;
begin
  CurPos := 0;
  while CurPos + 3 < Size do
  begin
    H := ParseMP3HeaderRaw(Input, Size, CurPos);
    if not IsValidMP3Header(H) then Break;
    Inc(CurPos, H.FrameSize);
  end;
  Result := CurPos;
end;


function ParseMP3HeaderRaw(Input: PByte; Size: NativeInt;
  Position: Int64): TMP3FrameHeader;
var
  H: Cardinal;
  VersionKey, VerGrp, LayGrp: Integer;
begin
  FillChar(Result, SizeOf(Result), 0);

  if Position + 3 >= Size then Exit;

  H := (Cardinal((Input + Position    )^) shl 24)
    or (Cardinal((Input + Position + 1)^) shl 16)
    or (Cardinal((Input + Position + 2)^) shl  8)
    or  Cardinal((Input + Position + 3)^);

  Result.Syncword   := (H shr 21) and $7FF;
  Result.IDex       := (H shr 20) and $01;
  Result.ID         := (H shr 19) and $01;
  Result.LayerBits  := (H shr 17) and $03;
  Result.Protection := (H shr 16) and $01;
  Result.BitRateIdx := (H shr 12) and $0F;
  Result.FreqIdx    := (H shr 10) and $03;
  Result.Padding    := (H shr  9) and $01;
  Result.Privatex   := (H shr  8) and $01;
  Result.Mode       := (H shr  6) and $03;
  Result.ModeExt    := (H shr  4) and $03;
  Result.Copyright  := (H shr  3) and $01;
  Result.Original   := (H shr  2) and $01;
  Result.Emphasis   :=  H         and $03;

  if Result.Syncword <> $7FF then Exit;
  if Result.Emphasis = 2 then Exit;

  VersionKey := (Result.IDex shl 1) or Result.ID;
  Result.MPEGVersion := VERSION_MAP[VersionKey];
  Result.MPEGLayer   := LAYER_MAP[Result.LayerBits];
  if Result.MPEGLayer = layerReserved then Exit;

  Result.HasCRC := (Result.Protection = 0);

  if Result.MPEGVersion = mpeg1 then VerGrp := 0 else VerGrp := 1;
  case Result.MPEGLayer of
    layer1: LayGrp := 0;
    layer2: LayGrp := 1;
    layer3: LayGrp := 2;
  else Exit;
  end;

  Result.BitrateKbps := BITRATE_TABLE[VerGrp][LayGrp][Result.BitRateIdx];
  if Result.BitrateKbps <= 0 then Exit;

  Result.SampleRateHz := SAMPLERATE_TABLE[Result.MPEGVersion][Result.FreqIdx];
  if Result.SampleRateHz = 0 then Exit;

  Result.SamplesPerFrame := SAMPLES_PER_FRAME[LayGrp][VerGrp];

  case Result.MPEGLayer of
    layer1:
      Result.FrameSize :=
        (((12 * Result.BitrateKbps * 1000) div Result.SampleRateHz)
          + Result.Padding) * 4;
    layer2, layer3:
      Result.FrameSize :=
        ((144 * Result.BitrateKbps * 1000) div Result.SampleRateHz)
          + Result.Padding;
  end;

  if (Result.FrameSize < 24) or (Result.FrameSize > 2881) then Exit;

  Result.IsValid := True;
end;

function DetectMP3StreamRaw(Input: PByte; Size: NativeInt; StartPos: Int64;
  MinFrames: Integer): TMP3DetectionResult;
var
  CurPos      : Int64;
  ConsecFrames: Integer;
  H, FirstH   : TMP3FrameHeader;
begin
  FillChar(Result, SizeOf(Result), 0);

  // Inline sync scan - no TBytes, no allocation
  CurPos := StartPos;
  while CurPos + 3 < Size do
  begin
    if ((Input + CurPos)^ = $FF) and
       (((Input + CurPos + 1)^ and $E0) = $E0) then
    begin
      H := ParseMP3HeaderRaw(Input, Size, CurPos);
      if IsValidMP3Header(H) then Break;
    end;
    Inc(CurPos);
  end;
  if CurPos + 3 >= Size then Exit;  // no sync found

  ConsecFrames := 0;
  FillChar(FirstH, SizeOf(FirstH), 0);

  while CurPos + 3 < Size do
  begin
    H := ParseMP3HeaderRaw(Input, Size, CurPos);

    if IsValidMP3Header(H) then
    begin
      Inc(ConsecFrames);
      if ConsecFrames = 1 then
      begin
        FirstH := H;
        Result.StartPosition := CurPos;
      end;
      Inc(CurPos, H.FrameSize);

      if ConsecFrames >= MinFrames then
      begin
        Result.IsMP3       := True;
        Result.FirstHeader := FirstH;
        // Walk remaining frames to get full stream size
        while CurPos + 3 < Size do
        begin
          H := ParseMP3HeaderRaw(Input, Size, CurPos);
          if not IsValidMP3Header(H) then Break;
          Inc(ConsecFrames);
          Inc(CurPos, H.FrameSize);
        end;
        Result.TotalFrames := ConsecFrames;
        Result.StreamSize  := CurPos - Result.StartPosition;
        Break;
      end;
    end
    else
    begin
      ConsecFrames := 0;
      // Resume inline sync scan from next byte
      Inc(CurPos);
      while CurPos + 3 < Size do
      begin
        if ((Input + CurPos)^ = $FF) and
           (((Input + CurPos + 1)^ and $E0) = $E0) then
        begin
          H := ParseMP3HeaderRaw(Input, Size, CurPos);
          if IsValidMP3Header(H) then Break;
        end;
        Inc(CurPos);
      end;
    end;
  end;
end;

function ParseMP3Header(const Data: TBytes; Position: Int64): TMP3FrameHeader;
var
  H: Cardinal;
  VersionKey, VerGrp, LayGrp: Integer;
begin
  FillChar(Result, SizeOf(Result), 0);

  if Position + 3 >= Int64(Length(Data)) then
    Exit;

  H := (Cardinal(Data[Position    ]) shl 24)
    or (Cardinal(Data[Position + 1]) shl 16)
    or (Cardinal(Data[Position + 2]) shl  8)
    or  Cardinal(Data[Position + 3]);

  // Unpack bit fields
  Result.Syncword   := (H shr 21) and $7FF;
  Result.IDex       := (H shr 20) and $01;
  Result.ID         := (H shr 19) and $01;
  Result.LayerBits  := (H shr 17) and $03;
  Result.Protection := (H shr 16) and $01;
  Result.BitRateIdx := (H shr 12) and $0F;
  Result.FreqIdx    := (H shr 10) and $03;
  Result.Padding    := (H shr  9) and $01;
  Result.Privatex   := (H shr  8) and $01;
  Result.Mode       := (H shr  6) and $03;
  Result.ModeExt    := (H shr  4) and $03;
  Result.Copyright  := (H shr  3) and $01;
  Result.Original   := (H shr  2) and $01;
  Result.Emphasis   :=  H         and $03;

  if Result.Syncword <> $7FF then
    Exit;

  // Emphasis value $02 is explicitly forbidden
  if Result.Emphasis = 2 then
    Exit;

  // Decode version
  VersionKey := (Result.IDex shl 1) or Result.ID;
  Result.MPEGVersion := VERSION_MAP[VersionKey];

  // Decode layer
  Result.MPEGLayer := LAYER_MAP[Result.LayerBits];
  if Result.MPEGLayer = layerReserved then
    Exit;

  Result.HasCRC := (Result.Protection = 0);

  // Table index groups
  if Result.MPEGVersion = mpeg1 then VerGrp := 0 else VerGrp := 1;
  case Result.MPEGLayer of
    layer1: LayGrp := 0;
    layer2: LayGrp := 1;
    layer3: LayGrp := 2;
  else Exit;
  end;

  // Bitrate - index $F is bad; 0 = free (frame size unknown, skip)
  Result.BitrateKbps := BITRATE_TABLE[VerGrp][LayGrp][Result.BitRateIdx];
  if Result.BitrateKbps <= 0 then
    Exit;

  // Sample rate - index 3 is reserved
  Result.SampleRateHz := SAMPLERATE_TABLE[Result.MPEGVersion][Result.FreqIdx];
  if Result.SampleRateHz = 0 then
    Exit;

  Result.SamplesPerFrame := SAMPLES_PER_FRAME[LayGrp][VerGrp];

  // Frame size calculation
  //   Layer1:   ((12 * br * 1000) / sr + padding) * 4
  //   Layer2/3: (144 * br * 1000) / sr  + padding
  case Result.MPEGLayer of
    layer1:
      Result.FrameSize :=
        (((12 * Result.BitrateKbps * 1000) div Result.SampleRateHz)
          + Result.Padding) * 4;
    layer2, layer3:
      Result.FrameSize :=
        ((144 * Result.BitrateKbps * 1000) div Result.SampleRateHz)
          + Result.Padding;
  end;

  // Sanity bounds
  if (Result.FrameSize < 24) or (Result.FrameSize > 2881) then
    Exit;

  Result.IsValid := True;
end;

function IsValidMP3Header(const H: TMP3FrameHeader): Boolean;
begin
  Result := H.IsValid
    and (H.MPEGLayer   <> layerReserved)
    and (H.MPEGVersion <> mpegReserved)
    and (H.BitrateKbps  > 0)
    and (H.SampleRateHz > 0)
    and (H.FrameSize   >= 24)
    and (H.FrameSize   <= 2881);
end;

function FindMP3Sync(const Data: TBytes; StartPos: Int64): Int64;
var
  i, DataLen: Int64;
  H: TMP3FrameHeader;
begin
  Result  := -1;
  DataLen := Int64(Length(Data));

  if StartPos + 3 >= DataLen then Exit;

  for i := StartPos to DataLen - 4 do
  begin
    // Quick sync check first (fast reject)
    if (Data[i] = $FF) and ((Data[i + 1] and $E0) = $E0) then
    begin
      // FULL header validation
      H := ParseMP3Header(Data, i);

      if IsValidMP3Header(H) then
      begin
        Result := i;
        Exit;
      end;
    end;
  end;
end;

function DetectMP3Stream(const Data: TBytes; StartPos: Int64;
  MinFrames: Integer): TMP3DetectionResult;
var
  CurPos      : Int64;
  ConsecFrames: Integer;
  H, FirstH   : TMP3FrameHeader;
  DataLen     : Int64;
begin
  FillChar(Result, SizeOf(Result), 0);
  DataLen := Int64(Length(Data));

  CurPos := FindMP3Sync(Data, StartPos);
  if CurPos < 0 then Exit;

  ConsecFrames := 0;
  FillChar(FirstH, SizeOf(FirstH), 0);

  while (CurPos >= 0) and (CurPos + 3 < DataLen) do
  begin
    H := ParseMP3Header(Data, CurPos);

    if IsValidMP3Header(H) then
    begin
      Inc(ConsecFrames);
      if ConsecFrames = 1 then
      begin
        FirstH := H;
        Result.StartPosition := CurPos;
      end;

      Inc(CurPos, H.FrameSize);

      if ConsecFrames >= MinFrames then
      begin
        // Confirmed stream - keep walking to get full size
        Result.IsMP3       := True;
        Result.FirstHeader := FirstH;

        while CurPos + 3 < DataLen do
        begin
          H := ParseMP3Header(Data, CurPos);
          if not IsValidMP3Header(H) then Break;
          Inc(ConsecFrames);
          Inc(CurPos, H.FrameSize);
        end;

        Result.TotalFrames := ConsecFrames;
        Result.StreamSize  := CurPos - Result.StartPosition;
        Break;
      end;
    end
    else
    begin
      ConsecFrames := 0;
      CurPos := FindMP3Sync(Data, CurPos + 1);
    end;
  end;
end;

function CalcMP3StreamSize(const Data: TBytes; StartPos: Int64): Int64;
var
  CurPos: Int64;
  H: TMP3FrameHeader;
begin
  CurPos := StartPos;
  while CurPos + 3 < Int64(Length(Data)) do
  begin
    H := ParseMP3Header(Data, CurPos);
    if not IsValidMP3Header(H) then Break;
    Inc(CurPos, H.FrameSize);
  end;
  Result := CurPos - StartPos;
end;

end.
