program apicheck;
{ Compiles the exact call shapes PrecompMedia.pas now uses against the real
  native API, to prove the signatures and the memory-ownership rules line up.
  Nothing here runs -- it only has to compile. }
{$MODE DELPHI}{$POINTERMATH ON}
uses SysUtils, Classes, PackMp3Buf, PackMp3Engine;

type
  TStrInfo = record OldSize, NewSize: Integer; end;
  PStrInfo = ^TStrInfo;

var
  MP3Inst: TArray<TPackMp3>;
  OutBuff: PByte;
  OutSize: Cardinal;
  MP3OutCopy: TBytes;
  Result_: Boolean;
  Res: NativeInt;

procedure Output(Instance: Integer; Buf: PByte; Size: Cardinal);
begin
end;

{ --- MediaProcess, PACKMP3_CODEC branch --- }
procedure CompressSite(Instance: Integer; OldInput, NewInput: PByte;
  StreamInfo: PStrInfo);
begin
  Result_ := False;
  if not Assigned(MP3Inst[Instance]) then
    MP3Inst[Instance] := TPackMp3.Create;
  OutBuff := nil;
  OutSize := 0;
  if MP3Inst[Instance].Compress(OldInput, StreamInfo^.OldSize,
       OutBuff, OutSize) then
  try
    if OutSize < Cardinal(StreamInfo^.NewSize) then
    begin
      Move(OutBuff^, NewInput^, OutSize);
      StreamInfo^.NewSize := OutSize;
      Result_ := True;
    end;
  finally
    FreePackmp3Buffer(OutBuff);
  end;
end;

{ --- MediaRestore, PACKMP3_CODEC branch --- }
procedure RestoreSite(Instance: Integer; Input: Pointer; StreamInfo: PStrInfo);
begin
  Result_ := False;
  if not Assigned(MP3Inst[Instance]) then
    MP3Inst[Instance] := TPackMp3.Create;
  OutBuff := nil;
  OutSize := 0;
  if MP3Inst[Instance].Decompress(PByte(Input), StreamInfo.NewSize,
       OutBuff, OutSize) and (OutSize > 0) then
  try
    SetLength(MP3OutCopy, OutSize);
    Move(OutBuff^, MP3OutCopy[0], OutSize);
    Result_ := True;
  finally
    FreePackmp3Buffer(OutBuff);
  end;

  if Result_ then
  begin
    Output(Instance, @MP3OutCopy[0], OutSize);
    Res := OutSize;
  end;
end;

{ --- MediaInit / MediaFree --- }
procedure InitSite(Count: Integer);
var X: Integer;
begin
  SetLength(MP3Inst, Count);
  for X := Low(MP3Inst) to High(MP3Inst) do
    MP3Inst[X] := nil;
end;

procedure FreeSite;
var X: Integer;
begin
  for X := Low(MP3Inst) to High(MP3Inst) do
    FreeAndNil(MP3Inst[X]);
end;

{ --- the one-shot functions still work too, both overloads --- }
procedure OneShotSite(P: PByte; N: Cardinal);
var
  B: PByte;
  S: Cardinal;
  E: string;
begin
  if CompressWithPackmp3(P, N, B, S) then
    FreePackmp3Buffer(B);
  if CompressWithPackmp3(P, N, B, S, E) then
    FreePackmp3Buffer(B);
  if DecompressWithPackmp3(P, N, B, S) then
    FreePackmp3Buffer(B);
  if DecompressWithPackmp3(P, N, B, S, E) then
    FreePackmp3Buffer(B);
  E := LastPackmp3Error;
end;

{ --- reading engine state back out of a context --- }
procedure InspectSite(C: TPackMp3);
var
  bitrate, frames: Integer;
begin
  bitrate := C.Ctx.i_bitrate;
  frames := C.Ctx.g_nframes;
  if (bitrate < 0) or (frames < 0) then
    WriteLn(C.LastError);
  C.Reset;
end;

begin
  InitSite(4);
  FreeSite;
end.
