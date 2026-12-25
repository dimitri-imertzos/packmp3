unit PackMp3Coders;

{ ======================================================================
  Native Delphi port of the packMP3 PMP field coders (packmp3.cpp),
  LAYER 4 chunk 1: the shared engine state, pmp_build_context, and the
  twelve small pmp_encode_*/pmp_decode_* field-coder pairs that sit around
  pmp_encode_main_data / pmp_decode_main_data.

  These drive the arithmetic models (TModelS / TModelB from AriCoder) over
  the frame/granule linked lists built by the (Layer 5) analyze stage.
  Faithful translation; the desync-prone ordering of shift_context /
  encode_ari / update is preserved exactly.

  Shared globals from packmp3.cpp become unit-level variables here
  (firstframe, g_nchannels, i_* config, gg_context, etc.).

  INIT_MODEL_S(a,b,c) -> TModelS.Create(a,b,c,8191)
  INIT_MODEL_B(a,b)   -> TModelB.Create(a,b,8191)

  Target: Delphi 10.x / 11 / 12.
  ====================================================================== }

interface

uses
  {$IFDEF FPC}
  SysUtils,
  {$ELSE}
  System.SysUtils,
  {$ENDIF}
  AriCoder, PMp3Tbl, PackMp3Engine;

const
  MODEL_MAX_COUNT = 8191;   // c_lim used by INIT_MODEL_S/B

{ All of the engine state that used to live in this var block is now
  made up of fields of TPackMp3Ctx (see PackMp3Engine), and every
  routine below takes that context as its first parameter. }

{ context builder }
function pmp_build_context(ctx: TPackMp3Ctx): Boolean;

{ ---- field coder pairs ---- }
function pmp_encode_padding(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
function pmp_decode_padding(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
function pmp_encode_block_types(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
function pmp_decode_block_types(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
function pmp_encode_global_gain(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
function pmp_decode_global_gain(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
function pmp_encode_slength(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
function pmp_decode_slength(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
function pmp_encode_stereo_ms(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
function pmp_decode_stereo_ms(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
function pmp_encode_region_data(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
function pmp_decode_region_data(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
function pmp_encode_sharing(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
function pmp_decode_sharing(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
function pmp_encode_preemphasis(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
function pmp_decode_preemphasis(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
function pmp_encode_coarse_sf(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
function pmp_decode_coarse_sf(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
function pmp_encode_subblock_gain(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
function pmp_decode_subblock_gain(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;

implementation

function Clamped(lo, hi, v: Integer): Integer; inline;
begin
  if v < lo then Result := lo
  else if v > hi then Result := hi
  else Result := v;
end;

function IfThenI(cond: Boolean; a, b: Integer): Integer; inline;
begin
  if cond then Result := a else Result := b;
end;

function InitS(a, b, c: Integer): TModelS; inline;
begin
  Result := TModelS.Create(a, b, c, MODEL_MAX_COUNT);
end;

function InitB(a, b: Integer): TModelB; inline;
begin
  Result := TModelB.Create(a, b, MODEL_MAX_COUNT);
end;

{ ======================= pmp_build_context ========================= }

function pmp_build_context(ctx: TPackMp3Ctx): Boolean;
var
  granule: TGranuleInfo;
  count_gg: array[0..1, 0..255] of Integer;
  ngr, lbound, inc0, inc1, i, ch: Integer;
  gidx: Integer;   // index walking gg_context[ch]
  g0idx: Integer;
begin
  SetLength(ctx.gg_context[0], 0);
  SetLength(ctx.gg_context[1], 0);

  ngr := ctx.g_nframes * 2;   // granules per channel (upper bound; MPEG-1)

  SetLength(ctx.gg_context[0], ngr);
  SetLength(ctx.gg_context[1], ngr);

  FillChar(count_gg[0][0], 256 * SizeOf(Integer), 0);
  FillChar(count_gg[1][0], 256 * SizeOf(Integer), 0);

  // channel 0 occurrences
  gidx := 0;
  granule := ctx.firstframe.granules[0][0];
  while granule <> nil do
  begin
    ctx.gg_context[0][gidx] := Byte(granule.global_gain);
    Inc(count_gg[0][ctx.gg_context[0][gidx]]);
    Inc(gidx);
    granule := granule.next;
  end;
  for i := 1 to 255 do
    count_gg[0][i] := count_gg[0][i] + count_gg[0][i - 1];

  // channel 1
  if ctx.g_nchannels = 2 then
  begin
    gidx := 0;
    g0idx := 0;
    granule := ctx.firstframe.granules[1][0];
    while granule <> nil do
    begin
      ctx.gg_context[1][gidx] := Byte(granule.global_gain);
      Inc(count_gg[1][ctx.gg_context[1][gidx]]);
      Inc(gidx);
      Inc(g0idx);
      granule := granule.next;
    end;
    for i := 1 to 255 do
      count_gg[1][i] := count_gg[1][i] + count_gg[1][i - 1];
  end;

  // analyse and process gg_context per channel
  for ch := 0 to ctx.g_nchannels - 1 do
  begin
    lbound := 0; inc0 := 0; inc1 := 0;
    for i := 0 to (256 - GG_CONTEXT_SIZE) - 1 do
    begin
      inc1 := count_gg[ch][i + GG_CONTEXT_SIZE] - count_gg[ch][i];
      if inc1 >= inc0 then
      begin
        inc0 := inc1;
        lbound := i;
      end;
    end;
    for i := 0 to ngr - 1 do
    begin
      if ctx.gg_context[ch][i] >= lbound then
      begin
        ctx.gg_context[ch][i] := ctx.gg_context[ch][i] - lbound;
        if ctx.gg_context[ch][i] >= GG_CONTEXT_SIZE then
          ctx.gg_context[ch][i] := GG_CONTEXT_SIZE - 1;
      end
      else
        ctx.gg_context[ch][i] := 0;
    end;
  end;

  Result := True;
end;

{ ========================= padding ================================ }

function pmp_encode_padding(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
var
  model: TModelS;
  run: Integer;
  bit: Integer;
  frame: TMp3Frame;
begin
  run := 0; bit := 0;
  model := InitS(PADDING_MAX_RUN + 1, PADDING_MAX_RUN + 1, 1);
  try
    frame := ctx.firstframe;
    while frame <> nil do
    begin
      if frame.padding <> bit then
      begin
        bit := bit xor $1;
        while run >= PADDING_MAX_RUN + 1 do
        begin
          EncodeAri(enc, model, PADDING_MAX_RUN);
          model.ShiftContext(PADDING_MAX_RUN);
          EncodeAri(enc, model, 0);
          model.ShiftContext(0);
          run := run - PADDING_MAX_RUN;
        end;
        EncodeAri(enc, model, run);
        model.ShiftContext(run);
        run := 0;
      end;
      Inc(run);
      frame := frame.next;
    end;
    if run > 0 then
    begin
      while run >= PADDING_MAX_RUN + 1 do
      begin
        EncodeAri(enc, model, PADDING_MAX_RUN);
        model.ShiftContext(PADDING_MAX_RUN);
        EncodeAri(enc, model, 0);
        model.ShiftContext(0);
        run := run - PADDING_MAX_RUN;
      end;
      EncodeAri(enc, model, run);
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

function pmp_decode_padding(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
var
  model: TModelS;
  run: Integer;
  bit: Integer;
  frame: TMp3Frame;
begin
  run := 0; bit := 0;
  model := InitS(PADDING_MAX_RUN + 1, PADDING_MAX_RUN + 1, 1);
  try
    run := DecodeAri(dec, model);
    model.ShiftContext(run);
    frame := ctx.firstframe;
    while frame <> nil do
    begin
      while run = 0 do
      begin
        bit := bit xor $1;
        run := DecodeAri(dec, model);
        model.ShiftContext(run);
      end;
      run := run - 1;
      frame.padding := bit;
      frame := frame.next;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

{ ======================= block types ============================== }

function pmp_encode_block_types(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
var
  granule: TGranuleInfo;
  mod_sw, mod_bt: TModelS;
  run, bit, mctx, c, ch: Integer;
begin
  mod_sw := InitS(SWITCHING_MAX_RUN + 1, SWITCHING_MAX_RUN + 1, 1);
  mod_bt := InitS(4, 4, 1);
  try
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      if (ctx.i_sb_diff = 0) and (ch = 1) then Break;
      mod_sw.ShiftContext(0); run := 0;
      bit := 0;
      granule := ctx.firstframe.granules[ch][0];
      while granule <> nil do
      begin
        if granule.window_switching <> bit then
        begin
          bit := bit xor $1;
          while run >= SWITCHING_MAX_RUN + 1 do
          begin
            EncodeAri(enc, mod_sw, SWITCHING_MAX_RUN);
            mod_sw.ShiftContext(SWITCHING_MAX_RUN);
            EncodeAri(enc, mod_sw, 0);
            mod_sw.ShiftContext(0);
            run := run - SWITCHING_MAX_RUN;
          end;
          EncodeAri(enc, mod_sw, run);
          mod_sw.ShiftContext(run);
          run := 0;
        end;
        Inc(run);
        granule := granule.next;
      end;
      if run > 0 then
      begin
        while run >= SWITCHING_MAX_RUN + 1 do
        begin
          EncodeAri(enc, mod_sw, SWITCHING_MAX_RUN);
          mod_sw.ShiftContext(SWITCHING_MAX_RUN);
          EncodeAri(enc, mod_sw, 0);
          mod_sw.ShiftContext(0);
          run := run - SWITCHING_MAX_RUN;
        end;
        EncodeAri(enc, mod_sw, run);
        mod_sw.ShiftContext(run);
      end;
      // block types
      c := STOP_BLOCK;
      granule := ctx.firstframe.granules[ch][0];
      while granule <> nil do
      begin
        if granule.window_switching <> 0 then
        begin
          if c = STOP_BLOCK then mctx := START_BLOCK
          else if granule.next <> nil then
          begin
            if granule.next.window_switching <> 0 then mctx := SHORT_BLOCK
            else mctx := STOP_BLOCK;
          end
          else mctx := STOP_BLOCK;
          mod_bt.ShiftContext(mctx);
          c := granule.block_type;
          EncodeAri(enc, mod_bt, c);
        end;
        granule := granule.next;
      end;
    end;
  finally
    mod_sw.Free;
    mod_bt.Free;
  end;
  Result := True;
end;

function pmp_decode_block_types(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
var
  granule0, granule1: TGranuleInfo;
  mod_sw, mod_bt: TModelS;
  bit, run, mctx, c, ch: Integer;
begin
  mod_sw := InitS(SWITCHING_MAX_RUN + 1, SWITCHING_MAX_RUN + 1, 1);
  mod_bt := InitS(4, 4, 1);
  try
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      if (ctx.i_sb_diff = 0) and (ch = 1) then Break;
      mod_sw.ShiftContext(0);
      run := DecodeAri(dec, mod_sw);
      mod_sw.ShiftContext(run);
      bit := 0;
      granule0 := ctx.firstframe.granules[ch][0];
      while granule0 <> nil do
      begin
        while run = 0 do
        begin
          bit := bit xor $1;
          run := DecodeAri(dec, mod_sw);
          mod_sw.ShiftContext(run);
        end;
        run := run - 1;
        granule0.window_switching := bit;
        granule0 := granule0.next;
      end;
      c := STOP_BLOCK;
      granule0 := ctx.firstframe.granules[ch][0];
      while granule0 <> nil do
      begin
        if granule0.window_switching <> 0 then
        begin
          if c = STOP_BLOCK then mctx := START_BLOCK
          else if granule0.next <> nil then
          begin
            if granule0.next.window_switching <> 0 then mctx := SHORT_BLOCK
            else mctx := STOP_BLOCK;
          end
          else mctx := STOP_BLOCK;
          mod_bt.ShiftContext(mctx);
          c := DecodeAri(dec, mod_bt);
          granule0.block_type := c;
        end
        else
          granule0.block_type := LONG_BLOCK;
        granule0 := granule0.next;
      end;
    end;
  finally
    mod_sw.Free;
    mod_bt.Free;
  end;

  // copy ch0 block types to ch1 if identical
  if (ctx.i_sb_diff = 0) and (ctx.g_nchannels = 2) then
  begin
    granule1 := ctx.firstframe.granules[1][0];
    granule0 := ctx.firstframe.granules[0][0];
    while granule0 <> nil do
    begin
      granule1.window_switching := granule0.window_switching;
      granule1.block_type := granule0.block_type;
      granule1 := granule1.next;
      granule0 := granule0.next;
    end;
  end;

  Result := True;
end;

{ ======================= global gain ============================== }

function pmp_encode_global_gain(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
var
  granule0, granule1: TGranuleInfo;
  model: TModelS;
  last, c: Integer;
begin
  last := 0; c := 0;
  model := InitS(256, 0, 0);
  try
    granule0 := ctx.firstframe.granules[0][0];
    while granule0 <> nil do
    begin
      c := (granule0.global_gain - last) and $FF;
      last := granule0.global_gain;
      EncodeAri(enc, model, c);
      granule0 := granule0.next;
    end;
    if ctx.g_nchannels = 2 then
    begin
      granule0 := ctx.firstframe.granules[0][0];
      granule1 := ctx.firstframe.granules[1][0];
      while granule1 <> nil do
      begin
        c := (granule1.global_gain - granule0.global_gain) and $FF;
        granule0 := granule0.next;
        EncodeAri(enc, model, c);
        granule1 := granule1.next;
      end;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

function pmp_decode_global_gain(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
var
  granule0, granule1: TGranuleInfo;
  model: TModelS;
  last, c: Integer;
begin
  last := 0; c := 0;
  model := InitS(256, 0, 0);
  try
    granule0 := ctx.firstframe.granules[0][0];
    while granule0 <> nil do
    begin
      c := DecodeAri(dec, model);
      last := (c + last) and $FF;
      granule0.global_gain := last;
      granule0 := granule0.next;
    end;
    if ctx.g_nchannels = 2 then
    begin
      granule0 := ctx.firstframe.granules[0][0];
      granule1 := ctx.firstframe.granules[1][0];
      while granule1 <> nil do
      begin
        c := DecodeAri(dec, model);
        granule1.global_gain := (c + granule0.global_gain) and $FF;
        granule0 := granule0.next;
        granule1 := granule1.next;
      end;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

{ ========================== slength =============================== }

function pmp_encode_slength(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
var
  gidx: Integer;
  granule: TGranuleInfo;
  model: TModelS;
  ch, c, nsym, mc: Integer;
  lsf: Boolean;
begin
  lsf := ctx.i_mpeg <> MP3_V1_0;
  if lsf then nsym := 512 else nsym := 16;
  if GG_CONTEXT_SIZE > nsym then mc := GG_CONTEXT_SIZE else mc := nsym;
  model := InitS(nsym, mc, 2);
  try
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      model.FlushModel(1);
      gidx := 0; c := 0;
      granule := ctx.firstframe.granules[ch][0];
      while granule <> nil do
      begin
        ShiftModel(model, ctx.gg_context[ch][gidx], c);
        Inc(gidx);
        if lsf then c := granule.scalefac_compress else c := granule.slength;
        EncodeAri(enc, model, c);
        granule := granule.next;
      end;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

function pmp_decode_slength(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
var
  gidx: Integer;
  granule: TGranuleInfo;
  model: TModelS;
  ch, c, nsym, mc: Integer;
  lsf: Boolean;
begin
  lsf := ctx.i_mpeg <> MP3_V1_0;
  if lsf then nsym := 512 else nsym := 16;
  if GG_CONTEXT_SIZE > nsym then mc := GG_CONTEXT_SIZE else mc := nsym;
  model := InitS(nsym, mc, 2);
  try
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      model.FlushModel(1);
      gidx := 0; c := 0;
      granule := ctx.firstframe.granules[ch][0];
      while granule <> nil do
      begin
        ShiftModel(model, ctx.gg_context[ch][gidx], c);
        Inc(gidx);
        c := DecodeAri(dec, model);
        if lsf then granule.scalefac_compress := c else granule.slength := c;
        granule := granule.next;
      end;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

{ ========================= stereo ms ============================== }

function pmp_encode_stereo_ms(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
var
  model: TModelB;
  mctx: Integer;
  frame: TMp3Frame;
begin
  mctx := 0;
  model := InitB(16, 1);
  try
    frame := ctx.firstframe;
    while frame <> nil do
    begin
      model.ShiftContext(mctx);
      EncodeAri(enc, model, frame.stereo_ms);
      mctx := ((mctx shl 1) or frame.stereo_ms) and $F;
      frame := frame.next;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

function pmp_decode_stereo_ms(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
var
  model: TModelB;
  mctx: Integer;
  frame: TMp3Frame;
begin
  mctx := 0;
  model := InitB(16, 1);
  try
    frame := ctx.firstframe;
    while frame <> nil do
    begin
      model.ShiftContext(mctx);
      frame.stereo_ms := DecodeAri(dec, model);
      mctx := ((mctx shl 1) or frame.stereo_ms) and $F;
      frame := frame.next;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

{ ======================= region data ============================== }

function pmp_encode_region_data(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
var
  gidx: Integer;
  granule: TGranuleInfo;
  mod_t0, mod_t1, mod_t2, mod_s0, mod_s1, mod_bv: TModelS;
  mod_ts: TModelB;
  t_r0, t_r1, t_r2, t_sv, s_r0, s_r2, ctx_sv, ch: Integer;
begin
  mod_t0 := InitS(32, IfThenI(GG_CONTEXT_SIZE > 32, GG_CONTEXT_SIZE, 32), 2);
  mod_t1 := InitS(32, 32, 2);
  mod_t2 := InitS(32, 32, 2);
  mod_ts := InitB(16, 1);
  mod_s0 := InitS(16, 22, 2);
  mod_s1 := InitS(8, 22, 2);
  mod_bv := InitS((576 div 2) + 1, 1 + 1, 1);
  try
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      mod_s0.FlushModel(1);
      mod_s1.FlushModel(1);
      mod_bv.FlushModel(1);
      gidx := 0; ctx_sv := 0;
      t_r0 := 0; t_r1 := 0; t_r2 := 0; t_sv := 0;
      s_r0 := 0; s_r2 := 0;
      granule := ctx.firstframe.granules[ch][0];
      while granule <> nil do
      begin
        if granule.big_val_pairs > 576 div 2 then
        begin
          ctx.ErrorMessage := 'big value pairs out of bounds';
          ctx.ErrorLevel := 2;
          Exit(False);
        end;
        if granule.window_switching <> 0 then
        begin
          if granule.block_type = SHORT_BLOCK then mod_bv.ShiftContext(1)
          else mod_bv.ShiftContext(0);
          EncodeAri(enc, mod_bv, granule.big_val_pairs);
          s_r0 := 0;
        end
        else
        begin
          s_r2 := mp3_bandwidth_conv(ctx.i_samplerate, granule.big_val_pairs shl 1);
          mod_bv.ShiftContext(0);
          EncodeAri(enc, mod_bv, granule.big_val_pairs);
          ShiftModel(mod_s0, s_r0, s_r2);
          s_r0 := granule.region0_size;
          EncodeAri(enc, mod_s0, s_r0);
          ShiftModel(mod_s1, s_r0, s_r2);
          EncodeAri(enc, mod_s1, granule.region1_size);
          Inc(s_r0);
        end;
        ShiftModel(mod_t0, ctx.gg_context[ch][gidx], t_r0);
        t_r0 := granule.region_table[0];
        EncodeAri(enc, mod_t0, t_r0);
        ShiftModel(mod_t1, t_r0, s_r0);
        t_r1 := granule.region_table[1];
        EncodeAri(enc, mod_t1, t_r1);
        if granule.window_switching = 0 then
        begin
          ShiftModel(mod_t2, t_r0, t_r1);
          t_r2 := granule.region_table[2];
          EncodeAri(enc, mod_t2, t_r2);
        end;
        mod_ts.ShiftContext(ctx_sv);
        t_sv := granule.select_htabB;
        EncodeAri(enc, mod_ts, t_sv);
        ctx_sv := ((ctx_sv shl 1) or t_sv) and $F;
        Inc(gidx);
        granule := granule.next;
      end;
    end;
  finally
    mod_t0.Free; mod_t1.Free; mod_t2.Free; mod_ts.Free;
    mod_s0.Free; mod_s1.Free; mod_bv.Free;
  end;
  Result := True;
end;

function pmp_decode_region_data(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
var
  gidx: Integer;
  granule: TGranuleInfo;
  mod_t0, mod_t1, mod_t2, mod_s0, mod_s1, mod_bv: TModelS;
  mod_ts: TModelB;
  t_r0, t_r1, t_r2, t_sv, s_r0, s_r2, ctx_sv, ch: Integer;
begin
  mod_t0 := InitS(32, IfThenI(GG_CONTEXT_SIZE > 32, GG_CONTEXT_SIZE, 32), 2);
  mod_t1 := InitS(32, 32, 2);
  mod_t2 := InitS(32, 32, 2);
  mod_ts := InitB(16, 1);
  mod_s0 := InitS(16, 22, 2);
  mod_s1 := InitS(8, 22, 2);
  mod_bv := InitS((576 div 2) + 1, 1 + 1, 1);
  try
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      mod_s0.FlushModel(1);
      mod_s1.FlushModel(1);
      mod_bv.FlushModel(1);
      gidx := 0; ctx_sv := 0;
      t_r0 := 0; t_r1 := 0; t_r2 := 0; t_sv := 0;
      s_r0 := 0; s_r2 := 0;
      granule := ctx.firstframe.granules[ch][0];
      while granule <> nil do
      begin
        if granule.window_switching = 0 then
        begin
          mod_bv.ShiftContext(0);
          granule.big_val_pairs := DecodeAri(dec, mod_bv);
          s_r2 := mp3_bandwidth_conv(ctx.i_samplerate, granule.big_val_pairs shl 1);
          ShiftModel(mod_s0, s_r0, s_r2);
          s_r0 := DecodeAri(dec, mod_s0);
          granule.region0_size := s_r0;
          ShiftModel(mod_s1, s_r0, s_r2);
          granule.region1_size := DecodeAri(dec, mod_s1);
          granule.region_bound[0] :=
            bandwidth_bounds(ctx.i_mpeg, ctx.i_samplerate, s_r0 + 1);
          granule.region_bound[1] :=
            bandwidth_bounds(ctx.i_mpeg, ctx.i_samplerate, s_r0 + granule.region1_size + 2);
          granule.region_bound[2] := Clamped(0, 576, granule.big_val_pairs shl 1);
          if granule.region_bound[0] > granule.region_bound[2] then
          begin
            granule.region_bound[0] := granule.region_bound[2];
            granule.region_bound[1] := granule.region_bound[2];
          end
          else if granule.region_bound[1] > granule.region_bound[2] then
            granule.region_bound[1] := granule.region_bound[2];
          Inc(s_r0);
        end
        else if granule.block_type <> SHORT_BLOCK then
        begin
          granule.region0_size := 8;
          granule.region1_size := 0;
          granule.region_bound[0] := bandwidth_bounds(ctx.i_mpeg, ctx.i_samplerate, 8);
          mod_bv.ShiftContext(0);
          granule.big_val_pairs := DecodeAri(dec, mod_bv);
          granule.region_bound[1] := Clamped(0, 576, granule.big_val_pairs shl 1);
          if granule.region_bound[0] > granule.region_bound[1] then
            granule.region_bound[0] := granule.region_bound[1];
          granule.region_bound[2] := granule.region_bound[1];
          s_r0 := 0;
        end
        else
        begin
          granule.region0_size := 9;
          granule.region1_size := 0;
          granule.region_bound[0] :=
            bandwidth_bounds_short(ctx.i_mpeg, ctx.i_samplerate, 9 div 3) * 3;
          mod_bv.ShiftContext(1);
          granule.big_val_pairs := DecodeAri(dec, mod_bv);
          granule.region_bound[1] := Clamped(0, 576, granule.big_val_pairs shl 1);
          if granule.region_bound[0] > granule.region_bound[1] then
            granule.region_bound[0] := granule.region_bound[1];
          granule.region_bound[2] := granule.region_bound[1];
          s_r0 := 0;
        end;
        ShiftModel(mod_t0, ctx.gg_context[ch][gidx], t_r0);
        t_r0 := DecodeAri(dec, mod_t0);
        granule.region_table[0] := t_r0;
        ShiftModel(mod_t1, t_r0, s_r0);
        t_r1 := DecodeAri(dec, mod_t1);
        granule.region_table[1] := t_r1;
        if granule.window_switching = 0 then
        begin
          ShiftModel(mod_t2, t_r0, t_r1);
          t_r2 := DecodeAri(dec, mod_t2);
          granule.region_table[2] := t_r2;
        end
        else
          granule.region_table[2] := 0;
        mod_ts.ShiftContext(ctx_sv);
        t_sv := DecodeAri(dec, mod_ts);
        granule.select_htabB := t_sv;
        ctx_sv := ((ctx_sv shl 1) or t_sv) and $F;
        Inc(gidx);
        granule := granule.next;
      end;
    end;
  finally
    mod_t0.Free; mod_t1.Free; mod_t2.Free; mod_ts.Free;
    mod_s0.Free; mod_s1.Free; mod_bv.Free;
  end;
  Result := True;
end;

{ ========================== sharing =============================== }

function pmp_encode_sharing(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
var
  granule: TGranuleInfo;
  model: TModelS;
  ch, c: Integer;
begin
  model := InitS(16, 16, 3);
  try
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      model.FlushModel(1);
      c := 0;
      granule := ctx.firstframe.granules[ch][0];
      while granule <> nil do
      begin
        ShiftModel(model, c, granule.slength, granule.next.slength);
        c := granule.share;
        EncodeAri(enc, model, c);
        granule := granule.next.next;
      end;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

function pmp_decode_sharing(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
var
  granule: TGranuleInfo;
  model: TModelS;
  ch, c: Integer;
begin
  model := InitS(16, 16, 3);
  try
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      model.FlushModel(1);
      c := 0;
      granule := ctx.firstframe.granules[ch][0];
      while granule <> nil do
      begin
        ShiftModel(model, c, granule.slength, granule.next.slength);
        c := DecodeAri(dec, model);
        granule.share := c;
        granule := granule.next.next;
      end;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

{ ======================= preemphasis ============================== }

function pmp_encode_preemphasis(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
var
  granule: TGranuleInfo;
  model: TModelB;
  mctx, ch, c: Integer;
begin
  model := InitB(16, 1);
  try
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      model.FlushModel(1);
      mctx := 0;
      granule := ctx.firstframe.granules[ch][0];
      while granule <> nil do
      begin
        model.ShiftContext(mctx);
        c := granule.preemphasis;
        EncodeAri(enc, model, c);
        mctx := ((mctx shl 1) or c) and $F;
        granule := granule.next;
      end;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

function pmp_decode_preemphasis(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
var
  granule: TGranuleInfo;
  model: TModelB;
  mctx, ch, c: Integer;
begin
  model := InitB(16, 1);
  try
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      model.FlushModel(1);
      mctx := 0;
      granule := ctx.firstframe.granules[ch][0];
      while granule <> nil do
      begin
        model.ShiftContext(mctx);
        c := DecodeAri(dec, model);
        granule.preemphasis := c;
        mctx := ((mctx shl 1) or c) and $F;
        granule := granule.next;
      end;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

{ ========================= coarse sf ============================== }

function pmp_encode_coarse_sf(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
var
  granule: TGranuleInfo;
  model: TModelB;
  mctx, ch, c: Integer;
begin
  model := InitB(16, 1);
  try
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      model.FlushModel(1);
      mctx := 0;
      granule := ctx.firstframe.granules[ch][0];
      while granule <> nil do
      begin
        model.ShiftContext(mctx);
        c := granule.coarse_scalefactors;
        EncodeAri(enc, model, c);
        mctx := ((mctx shl 1) or c) and $F;
        granule := granule.next;
      end;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

function pmp_decode_coarse_sf(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
var
  granule: TGranuleInfo;
  model: TModelB;
  mctx, ch, c: Integer;
begin
  model := InitB(16, 1);
  try
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      model.FlushModel(1);
      mctx := 0;
      granule := ctx.firstframe.granules[ch][0];
      while granule <> nil do
      begin
        model.ShiftContext(mctx);
        c := DecodeAri(dec, model);
        granule.coarse_scalefactors := c;
        mctx := ((mctx shl 1) or c) and $F;
        granule := granule.next;
      end;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

{ ======================= subblock gain ============================ }

function pmp_encode_subblock_gain(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
var
  granule: TGranuleInfo;
  model: TModelS;
  ch, sb: Integer;
begin
  model := InitS(8, 8, 1);
  try
    model.ShiftContext(0);
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      granule := ctx.firstframe.granules[ch][0];
      while granule <> nil do
      begin
        if granule.window_switching <> 0 then
          for sb := 0 to 2 do
          begin
            EncodeAri(enc, model, granule.sb_gain[sb]);
            model.ShiftContext(granule.sb_gain[sb]);
          end;
        granule := granule.next;
      end;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

function pmp_decode_subblock_gain(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
var
  granule: TGranuleInfo;
  model: TModelS;
  ch, sb: Integer;
begin
  model := InitS(8, 8, 1);
  try
    model.ShiftContext(0);
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      granule := ctx.firstframe.granules[ch][0];
      while granule <> nil do
      begin
        if granule.window_switching <> 0 then
          for sb := 0 to 2 do
          begin
            granule.sb_gain[sb] := DecodeAri(dec, model);
            model.ShiftContext(granule.sb_gain[sb]);
          end
        else
        begin
          granule.sb_gain[0] := 0;
          granule.sb_gain[1] := 0;
          granule.sb_gain[2] := 0;
        end;
        granule := granule.next;
      end;
    end;
  finally
    model.Free;
  end;
  Result := True;
end;

end.
