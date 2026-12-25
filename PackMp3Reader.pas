unit PackMp3Reader;

{ ======================================================================
  Pure Delphi port of the MP3 ingest stage from packmp3.cpp:

    mp3_get_id3_size     ( packmp3.cpp 4095 )
    mp3_seek_firstframe  ( packmp3.cpp 4023 )
    mp3_append_frame     ( packmp3.cpp 3674 )
    read_mp3             ( packmp3.cpp 2393 )
    analyze_frames       ( packmp3.cpp 2625 )
    reset_buffers        ( packmp3.cpp 2301, frame-list part )

  Together these turn a raw MP3 byte buffer into the frame/granule list
  plus the concatenated main_data blob that the pmp_* coders consume.

  --- Notes on the translation ---------------------------------------

  * mp3_discard_frame is not needed: TMp3Frame owns its granules and is
    released by the Delphi memory manager, so "discard" is just Free.

  * mp3_append_frame kept C's static frame/granule counters as unit-level
    state, reset (as in C) whenever lastframe is nil.

  * Two guards were added where the C original dereferences NULL or reads
    out of bounds on malformed input; both are marked GUARD below and are
    unreachable for any file the C handles correctly.

  Target: Delphi 10.x / 11 / 12 (verified with fpc -Mdelphi).
  ====================================================================== }

{$IFDEF FPC}
  {$MODE DELPHI}
{$ENDIF}
{$POINTERMATH ON}
{$R-}
{$Q-}

interface

uses
  {$IFDEF FPC}
  SysUtils,
  {$ELSE}
  System.SysUtils,
  {$ENDIF}
  BitOps, PMp3Tbl, PackMp3Engine, PackMp3Coders;

{ Size of a leading ID3v1/ID3v2/Lyrics3/APE tag at data[offset..], or 0. }
function mp3_get_id3_size(const data: TBytes; offset, max_size: Integer): Integer;

{ Offset of the first frame that starts a run of 5 consistent frames, or -1. }
function mp3_seek_firstframe(const data: TBytes; size: Integer): Integer;

{ Append a parsed frame to the global frame chain and link its granules. }
function mp3_append_frame(ctx: TPackMp3Ctx; frame: TMp3Frame): Boolean;

{ Release the frame chain and the data buffers, so a new file can be read.
  NOTE: this is the faithful port of the C reset_buffers, which does NOT
  touch the i_* / g_* analysis config, gg_context, unmute_data or the
  lame_* predictor. Between two independent streams call ctx.Reset
  instead -- that clears everything. }
procedure reset_buffers(ctx: TPackMp3Ctx);

{ Parse the whole MP3 in Data into the frame chain + main_data. }
function read_mp3(ctx: TPackMp3Ctx; const Data: TBytes): Boolean;

{ Derive the i_* / g_* settings from the frame chain. }
function analyze_frames(ctx: TPackMp3Ctx): Boolean;

implementation

const
  MEM_ERRMSG = 'out of memory error';
  SHORT_BLOCK_ = 2;

{ mp3_append_frame's C statics are now ctx.af_lastgranule / ctx.af_n. }

{ ==================== mp3_get_id3_size ============================= }

function MemEq(const data: TBytes; offset: Integer; const s: AnsiString): Boolean;
var
  i: Integer;
begin
  Result := False;
  if offset < 0 then Exit;
  if offset + Length(s) > Length(data) then Exit;
  for i := 1 to Length(s) do
    if data[offset + i - 1] <> Byte(s[i]) then Exit;
  Result := True;
end;

function mp3_get_id3_size(const data: TBytes; offset, max_size: Integer): Integer;
var
  size, pos: Integer;
  unsynchronized: Boolean;
begin
  Result := 0;
  // check if at least 10 bytes are available
  if max_size < 10 then Exit;

  if MemEq(data, offset, 'ID3') then
  begin
    // ID3v2 tag -> find out size, start with 10
    size := 10;
    unsynchronized := ((data[offset + 5] shr 7) and $1) = 1;
    // footer present?
    if ((data[offset + 5] shr 4) and $1) = 1 then size := size + 10;
    size := size + (Integer(data[offset + 9]) shl 0);
    size := size + (Integer(data[offset + 8]) shl 7);
    size := size + (Integer(data[offset + 7]) shl 14);
    size := size + (Integer(data[offset + 6]) shl 21);
    if size > max_size then Exit;
    // pay attention to unsynchronization where needed
    if unsynchronized then
    begin
      pos := 0;
      while pos < size - 1 do
      begin
        if (data[offset + pos] = $FF) and (data[offset + pos + 1] = $00) then
        begin
          Inc(pos);
          Inc(size);
          if size > max_size then Exit;
        end;
        Inc(pos);
      end;
    end;
  end
  else if MemEq(data, offset, 'TAG') then
  begin
    // ID3v1 tag -> exactly 128 bytes
    size := 128;
    if size > max_size then Exit;
  end
  else if MemEq(data, offset, 'LYRICS') and (max_size >= 148) then
  begin
    // LYRICS3 tag, must be followed by ID3v1 -> doublecheck
    if MemEq(data, offset, 'LYRICSBEGIN') and
       MemEq(data, offset + max_size - 128, 'TAG') and
       MemEq(data, offset + max_size - 128 - 9, 'LYRICS') then
      size := max_size
    else
      Exit;
  end
  else if MemEq(data, offset, 'APETAGEX') then
  begin
    // APE tag -> keep all the data after
    size := max_size;
  end
  else
    Exit;   // no tag header found

  Result := size;
end;

{ =================== mp3_seek_firstframe =========================== }

function mp3_seek_firstframe(const data: TBytes; size: Integer): Integer;
var
  mpeg, layer, samples, channels, protection: Integer;
  bits, padding, frame_size: Integer;
  pos0, pos1, pos, n: Integer;
begin
  mpeg := -1; layer := -1; samples := -1; channels := -1; protection := -1;
  frame_size := 0;

  // check for ID3 or other tag at beginning of data
  pos0 := mp3_get_id3_size(data, 0, size);

  // calculate last tolerable seek position
  pos1 := pos0 + GARBAGE_TOLERANCE;
  if pos1 > size - 4 then pos1 := size - 4;

  while True do
  begin
    // seek for first frame candidate
    while pos0 < pos1 do
    begin
      if (data[pos0] = $FF) and ((data[pos0 + 1] and $E0) = $E0) then Break;
      Inc(pos0);
    end;
    // nothing found -> give up
    if pos0 >= pos1 then
    begin
      Result := -1;
      Exit;
    end;

    // check for consecutive frames
    pos := pos0;
    n := 0;
    while (n < 5) and (pos < size - 4) do
    begin
      if (data[pos] <> $FF) or ((data[pos + 1] and $E0) <> $E0) then Break;
      if n = 0 then
      begin
        mpeg := (data[pos + 1] shr 3) and $3;
        layer := (data[pos + 1] shr 1) and $3;
        protection := (data[pos + 1] shr 0) and $1;
        samples := (data[pos + 2] shr 2) and $3;
        channels := (data[pos + 3] shr 6) and $3;
      end
      else if (mpeg <> ((data[pos + 1] shr 3) and $3)) or
              (layer <> ((data[pos + 1] shr 1) and $3)) or
              (protection <> ((data[pos + 1] shr 0) and $1)) or
              (samples <> ((data[pos + 2] shr 2) and $3)) or
              (channels <> ((data[pos + 3] shr 6) and $3)) then
        Break;
      bits := (data[pos + 2] shr 4) and $F;
      padding := (data[pos + 2] shr 1) and $1;
      // check for problems
      if (mpeg = $1) or (layer = $0) or (bits = $0) or (bits = $F) or
         (samples = $3) then Break;
      // find out frame size
      frame_size := frame_size_table(mpeg, layer, samples, bits);
      if padding <> 0 then
      begin
        if layer = LAYER_I then frame_size := frame_size + 4
                           else frame_size := frame_size + 1;
      end;
      Inc(n);
      pos := pos + frame_size;
    end;

    // consider first frame proper if 5 consecutive frames are found
    if n >= 5 then Break;
    Inc(pos0);
  end;

  Result := pos0;
end;

{ ==================== mp3_append_frame ============================= }

function mp3_append_frame(ctx: TPackMp3Ctx; frame: TMp3Frame): Boolean;
var
  ch, gr, ngr: Integer;
  g: TGranuleInfo;
begin
  ngr := mp3_ngr(frame.mpeg);   // 2 for MPEG-1, 1 for MPEG-2/2.5

  // insert frame into the frame chain, set up links between frames
  if ctx.lastframe = nil then
  begin
    ctx.firstframe := frame;
    frame.prev := nil;
    ctx.af_lastgranule[0] := nil;
    ctx.af_lastgranule[1] := nil;
    ctx.af_n := 0;
  end
  else
  begin
    ctx.lastframe.next := frame;
    frame.prev := ctx.lastframe;
  end;
  ctx.lastframe := frame;

  // per-channel doubly-linked granule chain across frames
  for ch := 0 to frame.nchannels - 1 do
  begin
    for gr := 0 to ngr - 1 do
    begin
      g := frame.granules[ch][gr];
      g.n := ctx.af_n * ngr + gr;
      g.next := nil;
      if gr = 0 then
      begin
        g.prev := ctx.af_lastgranule[ch];
        if ctx.af_lastgranule[ch] <> nil then ctx.af_lastgranule[ch].next := g;
      end
      else
      begin
        g.prev := frame.granules[ch][gr - 1];
        frame.granules[ch][gr - 1].next := g;
      end;
    end;
    ctx.af_lastgranule[ch] := frame.granules[ch][ngr - 1];
  end;

  frame.n := ctx.af_n;
  Inc(ctx.af_n);
  frame.next := nil;

  Result := True;
end;

{ ====================== reset_buffers ============================== }

procedure reset_buffers(ctx: TPackMp3Ctx);
var
  f, nx: TMp3Frame;
begin
  f := ctx.firstframe;
  while f <> nil do
  begin
    nx := f.next;
    f.Free;              // TMp3Frame.Destroy releases its granules
    f := nx;
  end;
  ctx.firstframe := nil;
  ctx.lastframe := nil;
  ctx.af_lastgranule[0] := nil;
  ctx.af_lastgranule[1] := nil;
  ctx.af_n := 0;

  SetLength(ctx.main_data, 0);
  ctx.main_data_size := 0;
  SetLength(ctx.data_before, 0);
  SetLength(ctx.data_after, 0);
  ctx.data_before_size := 0;
  ctx.data_after_size := 0;
  ctx.mp3filesize := 0;
  ctx.n_bad_first := 0;

  ctx.ErrorLevel := 0;
  ctx.ErrorMessage := '';
end;

{ ========================== read_mp3 =============================== }

function read_mp3(ctx: TPackMp3Ctx; const Data: TBytes): Boolean;
var
  main_data_begin, main_data_end: Integer;
  mpeg, layer, samples, channels: Integer;
  data_writer: TAByteWriter;
  frame: TMp3Frame;
  incomplete_last_frame: Boolean;
  typ, pos, i: Integer;
  crcWarn: Boolean;
begin
  Result := False;

  mpeg := -1; layer := -1; samples := -1; channels := -1;
  incomplete_last_frame := False;

  ctx.mp3filesize := Length(Data);
  if ctx.mp3filesize <= 0 then
  begin
    ctx.ErrorMessage := MEM_ERRMSG;
    ctx.ErrorLevel := 2;
    Exit;
  end;

  // find first proper mpeg audio frame
  pos := mp3_seek_firstframe(Data, ctx.mp3filesize);
  if pos = -1 then
  begin
    ctx.ErrorMessage := 'no mpeg audio data recognized';
    ctx.ErrorLevel := 2;
    Exit;
  end;
  main_data_begin := pos;

  // check first frame header for MPEG and LAYER version
  if ctx.mp3filesize - pos >= 2 then
  begin
    typ := (Data[pos + 1] and $1E) shr 1;    // MBITS( data[pos+1], 5, 1 )
    if (typ <> MPEG1_LAYER_III) and (typ <> MPEG2_LAYER_III) and
       (typ <> MPEG2_5_LAYER_III) then
    begin
      ctx.ErrorMessage := 'file is not MPEG Layer III, not supported';
      ctx.ErrorLevel := 2;
      Exit;
    end;
  end;

  // read frames until end of stream or a bad frame is encountered
  data_writer := TAByteWriter.Create(0);
  try
    while pos < ctx.mp3filesize do
    begin
      frame := mp3_read_frame(ctx, Data, pos, ctx.mp3filesize - pos, crcWarn);
      if frame = nil then
      begin
        if ctx.ErrorLevel = 2 then
        begin
          if ctx.lastframe <> nil then
            ctx.ErrorMessage := ctx.ErrorMessage +
              Format(' (frame #%d at 0x%X)', [ctx.lastframe.n + 1, pos])
          else
            ctx.ErrorMessage := ctx.ErrorMessage + Format(' (frame #0 at 0x%X)', [pos]);
          Exit;
        end
        else
          Break;
      end
      else if frame.frame_size > ctx.mp3filesize - pos then
      begin
        // incomplete last frame
        incomplete_last_frame := True;
        frame.Free;
        Break;
      end
      else if (frame.mpeg <> mpeg) or (frame.layer <> layer) or
              (frame.samples <> samples) or (frame.channels <> channels) then
      begin
        // check for inconsistencies
        if mpeg = -1 then
        begin
          mpeg := frame.mpeg;
          layer := frame.layer;
          samples := frame.samples;
          channels := frame.channels;
        end
        else
        begin
          frame.Free;
          Break;
        end;
      end;

      if ctx.lastframe <> nil then
      begin
        // fix previous frame's aux size, check for problems
        if frame.aux_size < 0 then
        begin
          // main data out of bounds
          if ctx.lastframe.n > MAX_BAD_FIRST - 2 then begin frame.Free; Break; end
          else ctx.n_bad_first := ctx.lastframe.n + 2;
        end
        else if ctx.lastframe.aux_size < frame.bit_reservoir then
        begin
          // overlapping main data
          if ctx.lastframe.n > MAX_BAD_FIRST - 1 then begin frame.Free; Break; end
          else ctx.n_bad_first := ctx.lastframe.n + 1;
        end
        else if frame.n = -1 then
        begin
          // obvious contradiction (see mp3_read_frame)
          if ctx.lastframe.n > MAX_BAD_FIRST - 2 then begin frame.Free; Break; end
          else ctx.n_bad_first := ctx.lastframe.n + 2;
        end;
        ctx.lastframe.aux_size := ctx.lastframe.aux_size - frame.bit_reservoir;
      end
      else if (frame.aux_size < 0) or (frame.n = -1) then
        ctx.n_bad_first := 1;

      // update main index, store main data
      frame.main_index := data_writer.GetPos - frame.bit_reservoir;
      data_writer.WriteN(Data, pos + frame.fixed_size,
        frame.frame_size - frame.fixed_size);

      // insert frame into the frame chain
      mp3_append_frame(ctx, frame);

      // check for pointing to empty space
      if frame.main_index < 0 then ctx.n_bad_first := frame.n + 1;

      // advance to next physical frame
      pos := pos + frame.frame_size;
    end;

    // store main data
    ctx.main_data_size := data_writer.GetPos;
    if ctx.main_data_size > 0 then ctx.main_data := data_writer.GetPtr;
  finally
    data_writer.Free;
  end;

  // GUARD: the C original does `lastframe->n + 1 - n_bad_first < 5` without
  // a NULL check. A truncated or wholly unparseable stream leaves lastframe
  // NULL and crashes there (packmp3.cpp:2525). Report it instead.
  if ctx.lastframe = nil then
  begin
    ctx.ErrorMessage := 'corrupted file, no complete frames found';
    ctx.ErrorLevel := 2;
    Exit;
  end;

  // check number of proper frames (must be at least 5)
  if ctx.lastframe.n + 1 - ctx.n_bad_first < 5 then
  begin
    ctx.ErrorMessage := 'corrupted file, compression not possible';
    ctx.ErrorLevel := 2;
    Exit;
  end;

  // end of main mp3 data processing
  main_data_end := pos;

  // check for ID3 tags at end of file
  if (not incomplete_last_frame) and (main_data_end < ctx.mp3filesize) then
  begin
    if main_data_end + mp3_get_id3_size(Data, main_data_end,
         ctx.mp3filesize - main_data_end) <> ctx.mp3filesize then
    begin
      // allow a tolerance of unidentified garbage data at EOF
      if ctx.mp3filesize - main_data_end > GARBAGE_TOLERANCE then
      begin
        ctx.ErrorMessage := Format('synching failure (frame #%d at 0x%X)',
          [ctx.lastframe.n + 1, pos]);
        ctx.ErrorLevel := 2;
        Exit;
      end;
    end;
  end;

  // store id3 tags and garbage data
  ctx.data_after_size := ctx.mp3filesize - main_data_end;
  ctx.data_before_size := main_data_begin;

  if ctx.data_after_size > 0 then
  begin
    SetLength(ctx.data_after, ctx.data_after_size);
    for i := 0 to ctx.data_after_size - 1 do
      ctx.data_after[i] := Data[main_data_end + i];
  end;
  if ctx.data_before_size > 0 then
  begin
    SetLength(ctx.data_before, ctx.data_before_size);
    for i := 0 to ctx.data_before_size - 1 do
      ctx.data_before[i] := Data[i];
  end;

  Result := True;
end;

{ ======================= analyze_frames ============================ }

function analyze_frames(ctx: TPackMp3Ctx): Boolean;
var
  frame: TMp3Frame;
  granule: TGranuleInfo;
  aux0, aux1, sbx_gain: Boolean;
  nch, ch, gr: Integer;
begin
  Result := False;
  aux0 := False;
  aux1 := False;

  if ctx.firstframe = nil then
  begin
    ctx.ErrorMessage := 'no frames to analyze';
    ctx.ErrorLevel := 2;
    Exit;
  end;

  // (re)set analysis data
  ctx.i_mpeg := ctx.firstframe.mpeg;
  ctx.i_layer := ctx.firstframe.layer;
  ctx.i_samplerate := ctx.firstframe.samples;
  ctx.i_bitrate := ctx.firstframe.bits;
  ctx.i_protection := ctx.firstframe.protection;
  ctx.i_padding := ctx.firstframe.padding;
  ctx.i_privbit := ctx.firstframe.privbit;
  ctx.i_channels := ctx.firstframe.channels;
  ctx.i_stereo_ms := ctx.firstframe.stereo_ms;
  ctx.i_stereo_int := ctx.firstframe.stereo_int;
  ctx.i_copyright := ctx.firstframe.copyright;
  ctx.i_original := ctx.firstframe.original;
  ctx.i_emphasis := ctx.firstframe.emphasis;
  ctx.i_padbits := ctx.firstframe.padbits;
  if ctx.firstframe.bit_reservoir > 0 then ctx.i_bit_res := 1 else ctx.i_bit_res := 0;
  if ctx.firstframe.aux_size > 0 then
  begin
    ctx.i_aux_h := 1;
    aux0 := True;
  end
  else
    ctx.i_aux_h := 0;

  // for granules
  granule := ctx.firstframe.granules[0][0];
  if granule.share <> 0 then ctx.i_share := 1 else ctx.i_share := 0;
  if granule.window_switching <> 0 then ctx.i_sblocks := 1 else ctx.i_sblocks := 0;
  if granule.mixed_flag <> 0 then ctx.i_mixed := 1 else ctx.i_mixed := 0;
  ctx.i_preemphasis := granule.preemphasis;
  ctx.i_coarse := granule.coarse_scalefactors;
  // easy way out for these - tested in the loop below
  ctx.i_sb_diff := 0;
  ctx.i_sbgain := 0;

  // analyse frames, check for redundancies and errors
  frame := ctx.firstframe;
  while frame <> nil do
  begin
    // special tolerance for these, as they often get mixed up in frame #0
    if (ctx.i_privbit <> -1) and (ctx.i_privbit <> frame.privbit) then
    begin
      if frame.n = 1 then
      begin
        if ctx.n_bad_first = 0 then ctx.n_bad_first := 1;
        ctx.i_privbit := frame.privbit;
      end
      else ctx.i_privbit := -1;
    end;
    if (ctx.i_copyright <> -1) and (ctx.i_copyright <> frame.copyright) then
    begin
      if frame.n = 1 then
      begin
        if ctx.n_bad_first = 0 then ctx.n_bad_first := 1;
        ctx.i_copyright := frame.copyright;
      end
      else ctx.i_copyright := -1;
    end;
    if (ctx.i_original <> -1) and (ctx.i_original <> frame.original) then
    begin
      if frame.n = 1 then
      begin
        if ctx.n_bad_first = 0 then ctx.n_bad_first := 1;
        ctx.i_original := frame.original;
      end
      else ctx.i_original := -1;
    end;

    if (ctx.i_protection <> -1) and (ctx.i_protection <> frame.protection) then ctx.i_protection := -1;
    if (ctx.i_bitrate <> -1) and (ctx.i_bitrate <> frame.bits) then ctx.i_bitrate := -1;
    if (ctx.i_padding <> -1) and (ctx.i_padding <> frame.padding) then ctx.i_padding := -1;
    if (ctx.i_stereo_ms <> -1) and (ctx.i_stereo_ms <> frame.stereo_ms) then ctx.i_stereo_ms := -1;
    if (ctx.i_stereo_int <> -1) and (ctx.i_stereo_int <> frame.stereo_int) then ctx.i_stereo_int := -1;
    if (ctx.i_emphasis <> -1) and (ctx.i_emphasis <> frame.emphasis) then ctx.i_emphasis := -1;
    if (ctx.i_padbits <> -1) and (ctx.i_padbits <> frame.padbits) then ctx.i_padbits := -1;
    if (ctx.i_bit_res <> 1) and (frame.bit_reservoir > 0) then ctx.i_bit_res := 1;

    if ctx.i_aux_h <> -1 then
    begin
      // no auxiliary before aux0 or after aux1
      if frame.aux_size > 0 then
      begin
        if not aux0 then aux1 := True;
      end
      else
      begin
        if aux1 then ctx.i_aux_h := -1;
        if aux0 then aux0 := False;
      end;
    end;

    nch := frame.nchannels;
    for ch := 0 to nch - 1 do
      for gr := 0 to mp3_ngr(frame.mpeg) - 1 do
      begin
        granule := frame.granules[ch][gr];
        sbx_gain := (granule.sb_gain[0] <> 0) or (granule.sb_gain[1] <> 0) or
                    (granule.sb_gain[2] <> 0);
        if (ctx.i_share <> 1) and (granule.share <> 0) then ctx.i_share := 1;
        if (ctx.i_sblocks <> 1) and (granule.window_switching <> 0) then ctx.i_sblocks := 1;
        if (ctx.i_mixed <> 1) and (granule.mixed_flag <> 0) then ctx.i_mixed := 1;
        if (ctx.i_preemphasis <> -1) and (ctx.i_preemphasis <> granule.preemphasis) then
          ctx.i_preemphasis := -1;
        if (ctx.i_coarse <> -1) and (ctx.i_coarse <> granule.coarse_scalefactors) then
          ctx.i_coarse := -1;
        if (ctx.i_sbgain <> -1) and sbx_gain then
        begin
          if granule.block_type = SHORT_BLOCK_ then ctx.i_sbgain := 1
                                               else ctx.i_sbgain := -1;
        end;
        if (ctx.i_sb_diff <> 1) and (ch = 1) then
          if granule.block_type <> frame.granules[0][gr].block_type then
            ctx.i_sb_diff := 1;
      end;

    frame := frame.next;
  end;

  // last check for aux data handling
  if (ctx.i_aux_h <> -1) and aux1 then ctx.i_aux_h := 1;

  // fill in some global info
  ctx.g_nframes := ctx.lastframe.n + 1;
  if ctx.i_channels = MP3_MONO then ctx.g_nchannels := 1 else ctx.g_nchannels := 2;
  ctx.g_samplerate := samplerate_table(ctx.i_mpeg, ctx.i_samplerate);
  if ctx.i_bitrate = -1 then ctx.g_bitrate := 0
                    else ctx.g_bitrate := bitrate_table(ctx.i_mpeg, LAYER_III, ctx.i_bitrate);

  Result := True;
end;

end.
