unit PackMp3Archive;

{ ======================================================================
  Pure Delphi port of the PMP archive layer from packmp3.cpp:

    pmp_write_header   ( packmp3.cpp 4347 )
    pmp_read_header    ( packmp3.cpp 4418 )
    pmp_encode_id3     ( packmp3.cpp 4522 )
    pmp_decode_id3     ( packmp3.cpp 4557 )
    mp3_build_frame    ( packmp3.cpp 3590 )
    compress_mp3       ( packmp3.cpp 2744 )
    uncompress_pmp     ( packmp3.cpp 2927 )

  Scope note: this follows the BUILD_LIB configuration of the C code, so
  the APIC cover-recompression records (guarded by !BUILD_LIB) and the
  STORE_ID3 variant are intentionally absent -- the library build never
  emits or reads them. Layer I/II ("M2") and chunked ("MK") containers
  are separate formats and out of scope, as before.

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
  PackMp3MainData, PackMp3Reader;

const
  { archive identification (packmp3.cpp 454/468/489) }
  APP_VERSION = 31;
  APP_VERSION_LEGACY_MIN = 20;
  PMP_MAGIC_0 = Ord('M');
  PMP_MAGIC_1 = Ord('S');

{ The decoded archive version is now ctx.pmp_archive_version. }

function pmp_write_header(ctx: TPackMp3Ctx; str: TIOStream): Boolean;
function pmp_read_header(ctx: TPackMp3Ctx; str: TIOStream): Boolean;
function pmp_encode_id3(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
function pmp_decode_id3(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
function mp3_build_frame(ctx: TPackMp3Ctx): TMp3Frame;

{ Frame muting: broken leading frames are blanked so the stream can be
  modelled, with the original field values stored for exact reconstruction. }
function mp3_mute_frame(ctx: TPackMp3Ctx; frame: TMp3Frame): Boolean;
function mp3_unmute_frame(ctx: TPackMp3Ctx; frame: TMp3Frame): Boolean;
function pmp_store_unmute_data(ctx: TPackMp3Ctx; str: TIOStream): Boolean;
function pmp_unstore_unmute_data(ctx: TPackMp3Ctx; str: TIOStream): Boolean;

{ Full pipeline. Frame list must already be built (read_mp3 + analyze_frames
  for compress; pmp_read_header does it for uncompress). }
function compress_mp3(ctx: TPackMp3Ctx; str_out: TIOStream): Boolean;
function uncompress_pmp(ctx: TPackMp3Ctx; str_in: TIOStream): Boolean;

implementation

const
  MEM_ERRMSG = 'out of memory error';

{ ===================== pmp_write_header ============================ }

function pmp_write_header(ctx: TPackMp3Ctx; str: TIOStream): Boolean;
var
  hdr: TBytes;
begin
  SetLength(hdr, 8);
  FillChar(hdr[0], 8, 0);

  // 1st byte: samplerate, channel mode, bitrate (zero if vbr/not global)
  hdr[0] := hdr[0] or Byte(ctx.i_samplerate shl 6);
  hdr[0] := hdr[0] or Byte(ctx.i_channels shl 4);
  if ctx.i_bitrate <> -1 then hdr[0] := hdr[0] or Byte(ctx.i_bitrate shl 0);

  // 2nd byte: padding, ms/int stereo, special blocks, subblock gain,
  //           sharing, preemphasis, coarse scalefactors
  if ctx.i_padding <> 0 then hdr[1] := hdr[1] or (1 shl 7);
  if ctx.i_stereo_ms <> 0 then hdr[1] := hdr[1] or (1 shl 6);
  if ctx.i_stereo_int <> 0 then hdr[1] := hdr[1] or (1 shl 5);
  if ctx.i_sblocks <> 0 then hdr[1] := hdr[1] or (1 shl 4);
  if ctx.i_sbgain <> 0 then hdr[1] := hdr[1] or (1 shl 3);
  if ctx.i_share <> 0 then hdr[1] := hdr[1] or (1 shl 2);
  if ctx.i_preemphasis <> 0 then hdr[1] := hdr[1] or (1 shl 1);
  if ctx.i_coarse <> 0 then hdr[1] := hdr[1] or (1 shl 0);

  // 3rd byte: protection/original/copyright/private bits, emphasis,
  //           data before/after indicators
  hdr[2] := hdr[2] or Byte(ctx.i_protection shl 7);
  hdr[2] := hdr[2] or Byte(ctx.i_original shl 6);
  hdr[2] := hdr[2] or Byte(ctx.i_copyright shl 5);
  hdr[2] := hdr[2] or Byte(ctx.i_privbit shl 4);
  hdr[2] := hdr[2] or Byte(ctx.i_emphasis shl 2);
  if ctx.data_before_size > 0 then hdr[2] := hdr[2] or (1 shl 1);
  if ctx.data_after_size > 0 then hdr[2] := hdr[2] or (1 shl 0);

  // 4th byte: bit reservoir, special block diffs, bad first frames,
  //           (APIC bits unused in the library build), MPEG version
  if ctx.i_bit_res <> 0 then hdr[3] := hdr[3] or (1 shl 7);
  if ctx.i_sb_diff <> 0 then hdr[3] := hdr[3] or (1 shl 6);
  if ctx.n_bad_first > 0 then hdr[3] := hdr[3] or (1 shl 5);
  hdr[3] := hdr[3] or Byte(ctx.i_mpeg and $3);

  // # of frames, big endian
  hdr[4] := Byte((ctx.g_nframes shr 24) and $FF);
  hdr[5] := Byte((ctx.g_nframes shr 16) and $FF);
  hdr[6] := Byte((ctx.g_nframes shr 8) and $FF);
  hdr[7] := Byte((ctx.g_nframes shr 0) and $FF);

  str.Write(hdr, 1, 8);
  Result := True;
end;

{ ====================== pmp_read_header ============================ }

function pmp_read_header(ctx: TPackMp3Ctx; str: TIOStream): Boolean;
var
  hdr: TBytes;
  n, got: Integer;
  frame: TMp3Frame;
begin
  Result := False;
  SetLength(hdr, 8);
  got := str.Read(hdr, 1, 8);
  if (got <> 8) or str.ChkEof then
  begin
    ctx.ErrorMessage := 'unexpected end of data';
    ctx.ErrorLevel := 2;
    Exit;
  end;

  // 1st byte
  ctx.i_samplerate := (hdr[0] shr 6) and $3;
  ctx.i_channels := (hdr[0] shr 4) and $3;
  ctx.i_bitrate := (hdr[0] shr 0) and $F;
  if ctx.i_bitrate = 0 then ctx.i_bitrate := -1;
  // 2nd byte (note the sign convention: -1 means "variable")
  ctx.i_padding := -((hdr[1] shr 7) and $1);
  ctx.i_stereo_ms := -((hdr[1] shr 6) and $1);
  ctx.i_stereo_int := ((hdr[1] shr 5) and $1);
  ctx.i_sblocks := ((hdr[1] shr 4) and $1);
  ctx.i_sbgain := -((hdr[1] shr 3) and $1);
  ctx.i_share := -((hdr[1] shr 2) and $1);
  ctx.i_preemphasis := -((hdr[1] shr 1) and $1);
  ctx.i_coarse := -((hdr[1] shr 0) and $1);
  // 3rd byte
  ctx.i_protection := (hdr[2] shr 7) and $1;
  ctx.i_original := (hdr[2] shr 6) and $1;
  ctx.i_copyright := (hdr[2] shr 5) and $1;
  ctx.i_privbit := (hdr[2] shr 4) and $1;
  ctx.i_emphasis := (hdr[2] shr 2) and $3;
  ctx.data_before_size := (hdr[2] shr 1) and $1;
  ctx.data_after_size := (hdr[2] shr 0) and $1;
  // 4th byte
  ctx.i_bit_res := -((hdr[3] shr 7) and $1);
  ctx.i_sb_diff := ((hdr[3] shr 6) and $1);
  ctx.n_bad_first := (hdr[3] shr 5) and $1;

  // v1.3+ stores the MPEG version in the byte 3 low bits; older archives
  // only ever held MPEG-1.
  if ctx.pmp_archive_version >= 13 then ctx.i_mpeg := hdr[3] and $3
                               else ctx.i_mpeg := MP3_V1_0;
  ctx.i_layer := LAYER_III;
  ctx.i_padbits := 0;
  ctx.i_mixed := 0;
  ctx.i_aux_h := -2;

  if (ctx.i_bitrate = $F) or (ctx.i_samplerate = $3) then
  begin
    ctx.ErrorMessage := 'not a proper .pm3 file';
    ctx.ErrorLevel := 2;
    Exit;
  end;

  // # of frames, big endian
  ctx.g_nframes := (Integer(hdr[4]) shl 24) or (Integer(hdr[5]) shl 16) or
               (Integer(hdr[6]) shl 8) or (Integer(hdr[7]) shl 0);

  // build frames structure
  for n := 0 to ctx.g_nframes - 1 do
  begin
    frame := mp3_build_frame(ctx);
    if frame = nil then Exit;
    mp3_append_frame(ctx, frame);
  end;

  // make some safe assumptions
  if ctx.i_channels = MP3_MONO then ctx.g_nchannels := 1 else ctx.g_nchannels := 2;
  ctx.g_samplerate := samplerate_table(ctx.i_mpeg, ctx.i_samplerate);
  if ctx.i_bitrate = -1 then ctx.g_bitrate := 0
                    else ctx.g_bitrate := bitrate_table(ctx.i_mpeg, LAYER_III, ctx.i_bitrate);

  Result := True;
end;

{ ======================= pmp_encode_id3 ============================ }

function pmp_encode_id3(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
var
  model: TModelS;
  i: Integer;
begin
  // little is known about tag/garbage data, so a generic markov model
  model := TModelS.Create(256 + 1, 256, 0, MODEL_MAX_COUNT);
  try
    if ctx.data_before_size > 0 then
    begin
      for i := 0 to ctx.data_before_size - 1 do
        EncodeAri(enc, model, ctx.data_before[i]);
      EncodeAri(enc, model, 256);      // end-of-data symbol
    end;
    if ctx.data_after_size > 0 then
    begin
      for i := 0 to ctx.data_after_size - 1 do
        EncodeAri(enc, model, ctx.data_after[i]);
      EncodeAri(enc, model, 256);
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

{ ======================= pmp_decode_id3 ============================ }

function pmp_decode_id3(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
var
  model: TModelS;
  bwrt: TAByteWriter;
  c: Integer;
begin
  Result := False;
  model := TModelS.Create(256 + 1, 256, 0, MODEL_MAX_COUNT);
  try
    if ctx.data_before_size > 0 then
    begin
      bwrt := TAByteWriter.Create(1024);
      try
        while True do
        begin
          c := DecodeAri(dec, model);
          if c = 256 then Break;
          bwrt.Write(Byte(c));
        end;
        if bwrt.Error then
        begin
          ctx.ErrorMessage := MEM_ERRMSG;
          ctx.ErrorLevel := 2;
          Exit;
        end;
        ctx.data_before := bwrt.GetPtr;
        ctx.data_before_size := bwrt.GetPos;
      finally
        bwrt.Free;
      end;
    end;

    if ctx.data_after_size > 0 then
    begin
      bwrt := TAByteWriter.Create(1024);
      try
        while True do
        begin
          c := DecodeAri(dec, model);
          if c = 256 then Break;
          bwrt.Write(Byte(c));
        end;
        if bwrt.Error then
        begin
          ctx.ErrorMessage := MEM_ERRMSG;
          ctx.ErrorLevel := 2;
          Exit;
        end;
        ctx.data_after := bwrt.GetPtr;
        ctx.data_after_size := bwrt.GetPos;
      finally
        bwrt.Free;
      end;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

{ ====================== mp3_build_frame ============================ }

function mp3_build_frame(ctx: TPackMp3Ctx): TMp3Frame;
var
  frame: TMp3Frame;
  granule: TGranuleInfo;
  ch, gr, nch, ngr, sib: Integer;
  lsf_bf: Boolean;
begin
  ngr := mp3_ngr(ctx.i_mpeg);

  frame := TMp3Frame.Create;
  frame.mpeg := ctx.i_mpeg;
  frame.layer := ctx.i_layer;
  frame.protection := ctx.i_protection;
  frame.bits := ctx.i_bitrate;
  frame.samples := ctx.i_samplerate;
  frame.padding := ctx.i_padding;
  frame.privbit := ctx.i_privbit;
  frame.channels := ctx.i_channels;
  frame.stereo_ms := ctx.i_stereo_ms;
  frame.stereo_int := ctx.i_stereo_int;
  frame.copyright := ctx.i_copyright;
  frame.original := ctx.i_original;
  frame.emphasis := ctx.i_emphasis;
  frame.bit_reservoir := 0;
  frame.padbits := ctx.i_padbits;

  // LSF side info is half-size: 9 (mono) / 17 (stereo) vs MPEG-1's 17 / 32
  lsf_bf := frame.mpeg <> MP3_V1_0;
  if frame.channels = MP3_MONO then
  begin
    if lsf_bf then sib := 9 else sib := 17;
    frame.nchannels := 1;
  end
  else
  begin
    if lsf_bf then sib := 17 else sib := 32;
    frame.nchannels := 2;
  end;
  if frame.protection <> 0 then frame.fixed_size := 4 + 2 + sib
                           else frame.fixed_size := 4 + sib;
  nch := frame.nchannels;

  SetLength(frame.granules, nch);
  for ch := 0 to nch - 1 do
  begin
    SetLength(frame.granules[ch], ngr);
    for gr := 0 to ngr - 1 do
      frame.granules[ch][gr] := TGranuleInfo.Create;
  end;

  for ch := 0 to nch - 1 do
    for gr := 0 to ngr - 1 do
    begin
      granule := frame.granules[ch][gr];
      if gr = 0 then granule.share := ctx.i_share else granule.share := 0;
      granule.window_switching := ctx.i_sblocks;
      granule.mixed_flag := ctx.i_mixed;
      granule.block_type := LONG_BLOCK;
      granule.sb_gain[0] := ctx.i_sbgain;
      granule.sb_gain[1] := ctx.i_sbgain;
      granule.sb_gain[2] := ctx.i_sbgain;
      granule.preemphasis := ctx.i_preemphasis;
      granule.coarse_scalefactors := ctx.i_coarse;
    end;

  Result := frame;
end;


{ ==================== frame muting / unmuting ====================== }

function mp3_mute_frame(ctx: TPackMp3Ctx; frame: TMp3Frame): Boolean;
var
  granule: TGranuleInfo;
  p, nch, ngr, gb, ums, ch, gr: Integer;
  lsf: Boolean;
begin
  // mute a single frame -> dangerous, be careful!
  // LSF has 1 granule and a 9-bit scalefac_compress, so it needs 5 bytes
  // per granule (vs MPEG-1's 4 bytes holding a 4-bit slength).
  nch := frame.nchannels;
  ngr := mp3_ngr(frame.mpeg);
  lsf := frame.mpeg <> MP3_V1_0;
  if lsf then gb := 5 else gb := 4;
  ums := 2 + (nch * ngr * gb);

  // store reconstruction data
  if ctx.unmute_data_size = 0 then
  begin
    SetLength(ctx.unmute_data, 1);
    ctx.unmute_data[0] := 0;
    ctx.unmute_data_size := 1;
  end;
  SetLength(ctx.unmute_data, ctx.unmute_data_size + ums);
  p := ctx.unmute_data_size;
  ctx.unmute_data_size := ctx.unmute_data_size + ums;

  // some bits are wasted here; muting frames should not be necessary anyway
  ctx.unmute_data[p] := Byte((Integer(frame.privbit) and $1) shl 7);
  ctx.unmute_data[p] := ctx.unmute_data[p] or Byte((Integer(frame.original) and $1) shl 6);
  ctx.unmute_data[p] := ctx.unmute_data[p] or Byte((Integer(frame.copyright) and $1) shl 5);
  ctx.unmute_data[p] := ctx.unmute_data[p] or Byte((frame.bit_reservoir shr 8) and $1);
  Inc(p);
  ctx.unmute_data[p] := Byte((frame.bit_reservoir shr 0) and $FF);
  Inc(p);

  for ch := 0 to nch - 1 do
    for gr := 0 to ngr - 1 do
    begin
      granule := frame.granules[ch][gr];
      if lsf then
      begin
        // 5 bytes: main_data_bit(12), big_val_pairs(9), scalefac_compress(9)
        ctx.unmute_data[p] := Byte(granule.main_data_bit and $FF); Inc(p);
        ctx.unmute_data[p] := Byte((granule.main_data_bit shr 8) and $0F); Inc(p);
        ctx.unmute_data[p] := Byte(granule.big_val_pairs and $FF); Inc(p);
        ctx.unmute_data[p] := Byte(((granule.big_val_pairs shr 8) and $1) or
          (((granule.scalefac_compress shr 8) and $1) shl 1)); Inc(p);
        ctx.unmute_data[p] := Byte(granule.scalefac_compress and $FF); Inc(p);
      end
      else
      begin
        // 4 bytes: main_data_bit(12), slength(4), big_val_pairs(9)
        ctx.unmute_data[p] := Byte((granule.main_data_bit shr 4) and $FF); Inc(p);
        ctx.unmute_data[p] := Byte(((granule.main_data_bit shl 4) and $F0) or
          (Integer(granule.slength) and $0F)); Inc(p);
        ctx.unmute_data[p] := Byte((granule.big_val_pairs shr 1) and $FF); Inc(p);
        ctx.unmute_data[p] := Byte((granule.big_val_pairs shl 7) and $80); Inc(p);
      end;
    end;

  // take count - careful this doesn't exceed 255
  ctx.unmute_data[0] := Byte(ctx.unmute_data[0] + 1);

  // mute frame - has to be done in order; all previous frames are muted too.
  // Move aux data around the bit reservoirs only for files that already
  // provide a bit reservoir; the decoder depends on this.
  if (frame.prev <> nil) and (ctx.i_bit_res <> 0) then
  begin
    frame.bit_reservoir := frame.bit_reservoir + frame.prev.aux_size;
    if frame.bit_reservoir >= 512 then
    begin
      frame.prev.aux_size := frame.bit_reservoir - 511;
      frame.bit_reservoir := 511;
    end
    else
      frame.prev.aux_size := 0;
  end
  else
    frame.bit_reservoir := 0;

  frame.aux_size := frame.frame_size - frame.fixed_size + frame.bit_reservoir;
  if frame.next <> nil then
    frame.aux_size := frame.aux_size - frame.next.bit_reservoir;
  frame.main_size := 0;
  frame.main_bits := 0;

  for ch := 0 to nch - 1 do
    for gr := 0 to ngr - 1 do
    begin
      granule := frame.granules[ch][gr];
      granule.main_data_bit := 0;
      granule.big_val_pairs := 0;
      granule.slength := 0;
      granule.scalefac_compress := 0;
      granule.region_bound[0] := 0;
      granule.region_bound[1] := 0;
      granule.region_bound[2] := 0;
    end;

  Result := True;
end;

function mp3_unmute_frame(ctx: TPackMp3Ctx; frame: TMp3Frame): Boolean;
var
  granule: TGranuleInfo;
  p, nch, ngr, gb, ums, ch, gr: Integer;
  lsf: Boolean;
begin
  // restore a single frame to its original, broken state
  nch := ctx.g_nchannels;
  ngr := mp3_ngr(frame.mpeg);
  lsf := frame.mpeg <> MP3_V1_0;
  if lsf then gb := 5 else gb := 4;
  ums := 2 + (nch * ngr * gb);
  p := 1 + (ctx.n_bad_first * ums);

  frame.privbit := (ctx.unmute_data[p] shr 7) and $1;
  frame.original := (ctx.unmute_data[p] shr 6) and $1;
  frame.copyright := (ctx.unmute_data[p] shr 5) and $1;
  // NOTE (faithful to C, packmp3.cpp:3873): the whole byte is shifted in,
  // not just bit 0, so the priv/original/copyright bits land in
  // bit_reservoir bits 13..15. mp3_build_fixed only emits the low 9 bits,
  // so the garbage is discarded there and round-trips still match. Kept
  // bit-identical on purpose -- masking here would diverge from the C.
  frame.bit_reservoir := SmallInt(ctx.unmute_data[p] shl 8);
  Inc(p);
  frame.bit_reservoir := frame.bit_reservoir or SmallInt(ctx.unmute_data[p]);
  Inc(p);

  for ch := 0 to nch - 1 do
    for gr := 0 to ngr - 1 do
    begin
      granule := frame.granules[ch][gr];
      if lsf then
      begin
        granule.main_data_bit := ctx.unmute_data[p]; Inc(p);
        granule.main_data_bit := granule.main_data_bit or
          SmallInt((ctx.unmute_data[p] and $0F) shl 8); Inc(p);
        granule.big_val_pairs := ctx.unmute_data[p]; Inc(p);
        granule.big_val_pairs := granule.big_val_pairs or
          SmallInt((ctx.unmute_data[p] and $1) shl 8);
        granule.scalefac_compress := SmallInt(((ctx.unmute_data[p] shr 1) and $1) shl 8);
        Inc(p);
        granule.scalefac_compress := granule.scalefac_compress or
          SmallInt(ctx.unmute_data[p]); Inc(p);
        granule.slength := 0;
      end
      else
      begin
        granule.main_data_bit := SmallInt(ctx.unmute_data[p] shl 4); Inc(p);
        granule.main_data_bit := granule.main_data_bit or SmallInt(ctx.unmute_data[p] shr 4);
        granule.slength := ctx.unmute_data[p] and $0F; Inc(p);
        granule.big_val_pairs := SmallInt(ctx.unmute_data[p] shl 1); Inc(p);
        granule.big_val_pairs := granule.big_val_pairs or SmallInt(ctx.unmute_data[p] shr 7);
        Inc(p);
      end;
    end;

  Result := True;
end;

function pmp_store_unmute_data(ctx: TPackMp3Ctx; str: TIOStream): Boolean;
begin
  str.Write(ctx.unmute_data, 1, ctx.unmute_data_size);
  Result := True;
end;

function pmp_unstore_unmute_data(ctx: TPackMp3Ctx; str: TIOStream): Boolean;
var
  buf: TBytes;
  n, got, i, gb: Integer;
begin
  Result := False;
  SetLength(buf, 1);
  got := str.Read(buf, 1, 1);
  if (got <> 1) or str.ChkEof then n := 0 else n := buf[0];

  if ctx.i_mpeg <> MP3_V1_0 then gb := 5 else gb := 4;
  ctx.unmute_data_size := 1 + n * (2 + (ctx.g_nchannels * mp3_ngr(ctx.i_mpeg) * gb));

  SetLength(ctx.unmute_data, ctx.unmute_data_size);
  FillChar(ctx.unmute_data[0], ctx.unmute_data_size, 0);
  ctx.unmute_data[0] := Byte(n);

  if ctx.unmute_data_size > 1 then
  begin
    SetLength(buf, ctx.unmute_data_size - 1);
    got := str.Read(buf, 1, ctx.unmute_data_size - 1);
    if (got <> ctx.unmute_data_size - 1) or str.ChkEof then
    begin
      ctx.ErrorMessage := 'unexpected end of data';
      ctx.ErrorLevel := 2;
      Exit;
    end;
    for i := 0 to ctx.unmute_data_size - 2 do
      ctx.unmute_data[i + 1] := buf[i];
  end;

  Result := True;
end;

{ ======================== compress_mp3 ============================= }

function compress_mp3(ctx: TPackMp3Ctx; str_out: TIOStream): Boolean;
var
  encoder: TAriCoder;
  head: TBytes;
  frame: TMp3Frame;
begin
  Result := False;

  // --- check for incompatibilities and problems ---
  if ctx.i_protection = -1 then
  begin
    ctx.ErrorMessage := 'inconsistent use of checksums, not supported';
    ctx.ErrorLevel := 2; Exit;
  end;
  if ctx.i_stereo_int = -1 then
  begin
    ctx.ErrorMessage := 'inconsistent use of int stereo, not supported';
    ctx.ErrorLevel := 2; Exit;
  end;
  if ctx.i_emphasis = -1 then
  begin
    ctx.ErrorMessage := 'inconsistent use of emphasis, not supported';
    ctx.ErrorLevel := 2; Exit;
  end;
  if ctx.i_mixed <> 0 then
  begin
    ctx.ErrorMessage := 'mixed blocks used, not supported';
    ctx.ErrorLevel := 2; Exit;
  end;

  // inconsistencies -> recoverable
  if ctx.i_privbit = -1 then
  begin
    ctx.ErrorMessage := 'inconsistent private bit';
    ctx.ErrorLevel := 1;
    ctx.i_privbit := 0;
  end;
  if ctx.i_copyright = -1 then
  begin
    ctx.ErrorMessage := 'inconsistent copyright bit';
    ctx.ErrorLevel := 1;
    ctx.i_copyright := 0;
  end;
  if ctx.i_original = -1 then
  begin
    ctx.ErrorMessage := 'inconsistent original bit';
    ctx.ErrorLevel := 1;
    ctx.i_original := 1;
  end;
  if ctx.i_padbits <> 0 then
  begin
    ctx.ErrorMessage := 'non-zero padbits found';
    ctx.ErrorLevel := 1;
    ctx.i_padbits := 0;
  end;

  // --- write PMP header ---
  SetLength(head, 3);
  head[0] := PMP_MAGIC_0;
  head[1] := PMP_MAGIC_1;
  head[2] := APP_VERSION;
  str_out.Write(head, 1, 3);

  if not pmp_write_header(ctx, str_out) then Exit;

  // --- mute frames, store fix data (only if broken) ---
  if ctx.n_bad_first > 0 then
  begin
    frame := ctx.firstframe;
    while ctx.n_bad_first > 0 do
    begin
      if not mp3_mute_frame(ctx, frame) then Exit;
      frame := frame.next;
      ctx.n_bad_first := ctx.n_bad_first - 1;
    end;
    if not pmp_store_unmute_data(ctx, str_out) then Exit;
  end;

  // --- actual compressed data writing starts here ---
  encoder := TAriCoder.Create(str_out, 1);
  try
    if (ctx.data_before_size > 0) or (ctx.data_after_size > 0) then
      if not pmp_encode_id3(ctx, encoder) then Exit;

    if ctx.i_padding <> 0 then
      if not pmp_encode_padding(ctx, encoder) then Exit;
    if ctx.i_sblocks <> 0 then
      if not pmp_encode_block_types(ctx, encoder) then Exit;
    if not pmp_encode_global_gain(ctx, encoder) then Exit;
    if not pmp_build_context(ctx) then Exit;
    if not pmp_encode_slength(ctx, encoder) then Exit;
    if not pmp_encode_region_data(ctx, encoder) then Exit;
    if ctx.i_share <> 0 then
      if not pmp_encode_sharing(ctx, encoder) then Exit;
    if ctx.i_preemphasis <> 0 then
      if not pmp_encode_preemphasis(ctx, encoder) then Exit;
    if ctx.i_coarse <> 0 then
      if not pmp_encode_coarse_sf(ctx, encoder) then Exit;
    if ctx.i_sbgain <> 0 then
      if not pmp_encode_subblock_gain(ctx, encoder) then Exit;
    if ctx.i_stereo_ms <> 0 then
      if not pmp_encode_stereo_ms(ctx, encoder) then Exit;
    if not pmp_encode_main_data(ctx, encoder) then Exit;
  finally
    encoder.Free;      // flushes
  end;

  if str_out.ChkErr then
  begin
    ctx.ErrorMessage := 'write error, possibly drive is full';
    ctx.ErrorLevel := 2;
    Exit;
  end;

  Result := True;
end;

{ ======================= uncompress_pmp ============================ }

function uncompress_pmp(ctx: TPackMp3Ctx; str_in: TIOStream): Boolean;
var
  decoder: TAriCoder;
  head: TBytes;
  frame: TMp3Frame;
  hcode, got: Integer;
begin
  Result := False;

  SetLength(head, 3);
  got := str_in.Read(head, 1, 3);
  if got <> 3 then
  begin
    ctx.ErrorMessage := 'unexpected end of data';
    ctx.ErrorLevel := 2;
    Exit;
  end;
  if (head[0] <> PMP_MAGIC_0) or (head[1] <> PMP_MAGIC_1) then
  begin
    ctx.ErrorMessage := 'not a proper .pm3 file';
    ctx.ErrorLevel := 2;
    Exit;
  end;

  hcode := head[2];
  if (hcode <> APP_VERSION) and (hcode < APP_VERSION_LEGACY_MIN) then
  begin
    ctx.ErrorMessage := Format('incompatible file, use packMP3 v%d.%d',
      [hcode div 10, hcode mod 10]);
    ctx.ErrorLevel := 2;
    Exit;
  end;
  if hcode > APP_VERSION then
  begin
    ctx.ErrorMessage := Format('file from a newer packMP3 build (v%d.%d); upgrade to decode',
      [hcode div 10, hcode mod 10]);
    ctx.ErrorLevel := 2;
    Exit;
  end;
  ctx.pmp_archive_version := hcode;

  if not pmp_read_header(ctx, str_in) then Exit;

  // --- unstore unmute fix data for later use (only if needed) ---
  if ctx.n_bad_first > 0 then
  begin
    if not pmp_unstore_unmute_data(ctx, str_in) then Exit;
    ctx.n_bad_first := 0;   // not a beautiful solution (as in the C)
  end;

  decoder := TAriCoder.Create(str_in, 0);
  try
    if (ctx.data_before_size > 0) or (ctx.data_after_size > 0) then
      if not pmp_decode_id3(ctx, decoder) then Exit;

    if ctx.i_padding <> 0 then
      if not pmp_decode_padding(ctx, decoder) then Exit;
    if ctx.i_sblocks <> 0 then
      if not pmp_decode_block_types(ctx, decoder) then Exit;
    if not pmp_decode_global_gain(ctx, decoder) then Exit;
    if not pmp_build_context(ctx) then Exit;
    if not pmp_decode_slength(ctx, decoder) then Exit;
    if not pmp_decode_region_data(ctx, decoder) then Exit;
    if ctx.i_share <> 0 then
      if not pmp_decode_sharing(ctx, decoder) then Exit;
    if ctx.i_preemphasis <> 0 then
      if not pmp_decode_preemphasis(ctx, decoder) then Exit;
    if ctx.i_coarse <> 0 then
      if not pmp_decode_coarse_sf(ctx, decoder) then Exit;
    if ctx.i_sbgain <> 0 then
      if not pmp_decode_subblock_gain(ctx, decoder) then Exit;
    if ctx.i_stereo_ms <> 0 then
      if not pmp_decode_stereo_ms(ctx, decoder) then Exit;
    if not pmp_decode_main_data(ctx, decoder) then Exit;
  finally
    decoder.Free;
  end;

  // --- unmute frames, reverse to the bad (but bit-identical) state ---
  if ctx.unmute_data_size > 0 then
  begin
    frame := ctx.firstframe;
    while ctx.n_bad_first < ctx.unmute_data[0] do
    begin
      mp3_unmute_frame(ctx, frame);
      frame := frame.next;
      Inc(ctx.n_bad_first);
    end;
  end;

  Result := True;
end;

end.
