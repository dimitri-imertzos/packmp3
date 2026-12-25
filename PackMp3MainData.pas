unit PackMp3MainData;

{ ======================================================================
  Pure Delphi port of the main-data coders from packmp3.cpp:

    pmp_encode_main_data  ( packmp3.cpp 6247..6958 )
    pmp_decode_main_data  ( packmp3.cpp 6964..7682 )

  plus the two helpers they depend on:

    mp3_lsf_scf_params    ( packmp3.cpp 3339 )
    pmp_predict_lame_anc  ( packmp3.cpp 7771 )

  These are the largest and most intricate routines in the codebase. They
  carry scalefactors, coefficients, signs, linbits, the small-value bound,
  stuffing bits, per-frame bitrate and the ancillary/padding tail.

  --- Notes on the translation ---------------------------------------

  * C pointer arithmetic with a -1 slot ( abs = abs_c + 1 ) is preserved
    with POINTERMATH-enabled PByte pointers, because the neighbourhood
    context loop genuinely reads abs[-1] and abs[578]. Buffers are sized
    578+1+1 exactly as in C, so those two guard slots stay zero.

  * Identifiers that collide with Delphi built-ins were renamed:
        abs -> pabs, len -> plen, sgn -> psgn, swap -> swapb.
    Dec() is never called on a loop counter; "x := x - 1" is used instead
    so the `dec` parameter name cannot shadow the built-in procedure.

  * The model tables mod_abv[ch][flags][17..23] and [25..31] are aliases
    of [16] and [24] in C. Object references alias the same way here, so
    only the 15 unique slots are freed (see ABV_UNIQUE).

  * Range and overflow checks are off in this unit: several context
    updates rely on C unsigned char truncation semantics.

  * One quirk is reproduced deliberately: in the backwards big-value
    pass the "table 0" branch does memset( abs+rlb, 0, p-rlb ) and then
    p = rlb -- which leaves abs[p_old] uncleared and starts the next
    region one slot high. Encoder and decoder share the quirk, so the
    stream stays self-consistent. Do not "fix" it.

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
  AriCoder, HuffMp3, HuffMp3Tbl, PMp3Tbl, PackMp3Engine, PackMp3Coders;

type
  TIntArr4 = array[0..3] of Integer;
  TWordArray = array of Word;

{ MPEG-2/2.5 (LSF) scalefactor partitioning. Fills scfsz (bits per value)
  and scfcnt (count of values) for the four partitions; returns the total
  number of scalefactors. }
function mp3_lsf_scf_params(frame: TMp3Frame; granule: TGranuleInfo; ch: Integer;
  var scfsz: TIntArr4; var scfcnt: TIntArr4): Integer;

function pmp_encode_main_data(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
function pmp_decode_main_data(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;

{$IFDEF PMP_COVERAGE}
{ Branch-hit counters, for the verification harness only. Compiled out
  entirely unless PMP_COVERAGE is defined -- which is why they are still
  plain globals: a PMP_COVERAGE build is a single-threaded diagnostic
  build. Do NOT define PMP_COVERAGE in a multi-threaded build. }
var
  cov_bad_coding: Integer = 0;    // huffman overrun -> rollback
  cov_svb_broken: Integer = 0;    // sv_bound below region_bound[2]
  cov_pad_pred_ok: Integer = 0;   // ancillary prediction matched
  cov_pad_pred_no: Integer = 0;   // ancillary prediction missed
  cov_stuffing: Integer = 0;      // non-zero stuffing bits
  cov_tbl0_back: Integer = 0;     // backwards table-0 branch (the quirk)
{$ENDIF}

implementation

const
  SHORT_BLOCK = 2;
  { PNA_BUF_SIZE / LAME_STR_SIZE now live in PackMp3Engine, because the
    lame_* predictor state they size is a field of TPackMp3Ctx. }
  MEM_ERRMSG = 'out of memory error';

  { indices of mod_abv that own a distinct object (the rest are aliases) }
  ABV_UNIQUE: array[0..14] of Integer =
    (1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 24);

{ ===================== small local helpers ========================= }

function InitS(a, b, c: Integer): TModelS; inline;
begin
  Result := TModelS.Create(a, b, c, MODEL_MAX_COUNT);
end;

function InitB(a, b: Integer): TModelB; inline;
begin
  Result := TModelB.Create(a, b, MODEL_MAX_COUNT);
end;

{ BITN( c, n ) from bitops.h }
function BitN(c, n: Integer): Integer; inline;
begin
  Result := (c shr n) and $1;
end;

{ ==================== mp3_lsf_scf_params =========================== }

function mp3_lsf_scf_params(frame: TMp3Frame; granule: TGranuleInfo; ch: Integer;
  var scfsz: TIntArr4; var scfcnt: TIntArr4): Integer;
const
  g_mod: array[0..(6 * 4) - 1] of Byte =
    (5, 5, 4, 4,  5, 5, 4, 1,  4, 3, 1, 1,  5, 6, 6, 1,  4, 4, 4, 1,  4, 3, 1, 1);
  g_scf_part: array[0..2, 0..27] of Byte = (
    (6, 5, 5, 5, 6, 5, 5, 5, 6, 5, 7, 3, 11, 10, 0, 0, 7, 7, 7, 0, 6, 6, 6, 3, 8, 8, 5, 0),
    (8, 9, 6, 12, 6, 9, 9, 9, 6, 9, 12, 6, 15, 18, 0, 0, 6, 15, 12, 0, 6, 12, 9, 6, 6, 18, 9, 0),
    (9, 9, 6, 12, 9, 9, 9, 9, 9, 9, 12, 6, 18, 18, 0, 0, 12, 12, 12, 0, 12, 9, 9, 6, 15, 12, 9, 0)
  );
var
  ist, sfc, kk, modprod, i, tot, prow: Integer;
begin
  if (frame.channels = MP3_JOINT_STEREO) and (frame.stereo_int <> 0) and (ch = 1) then
    ist := 1
  else
    ist := 0;

  sfc := Integer(granule.scalefac_compress) shr ist;
  kk := ist * 12;
  tot := 0;
  modprod := 1;

  while sfc >= 0 do
  begin
    modprod := 1;
    for i := 3 downto 0 do
    begin
      scfsz[i] := (sfc div modprod) mod g_mod[kk + i];
      modprod := modprod * g_mod[kk + i];
    end;
    sfc := sfc - modprod;
    kk := kk + 4;
  end;

  if granule.block_type = SHORT_BLOCK then
  begin
    if granule.mixed_flag <> 0 then prow := 1 else prow := 2;
  end
  else
    prow := 0;

  for i := 0 to 3 do
  begin
    scfcnt[i] := g_scf_part[prow][kk + i];
    tot := tot + scfcnt[i];
  end;

  Result := tot;
end;

{ =================== pmp_predict_lame_anc ========================== }

{ The lame_* predictor state is now ctx.lame_* (see PackMp3Engine), so
  two threads predicting two different streams cannot collide. }

{ Predict the LAME ancillary/padding tail.
  nbits < 0 re-initialises the predictor.
  Otherwise returns nil when the prediction matched ref exactly, or a
  pointer to the prediction buffer when it did not (or when ref = nil). }
function pmp_predict_lame_anc(ctx: TPackMp3Ctx; nbits: Integer; ref: PByte): PByte;
const
  b01 = $55;
  b10 = $AA;
  b00 = $00;
  b11 = $FF;
var
  offset, nbytes, i: Integer;
begin
  Result := @ctx.lame_pred[0];

  if nbits < 0 then
  begin
    ctx.lame_bit := 0;
    ctx.lame_str_len := 4;
    ctx.lame_str[0] := Ord('L');
    ctx.lame_str[1] := Ord('A');
    ctx.lame_str[2] := Ord('M');
    ctx.lame_str[3] := Ord('E');
    ctx.lame_alt_pred := False;
    Exit;
  end;

  offset := nbits mod 8;
  nbytes := nbits div 8;

  if not ctx.lame_alt_pred then
  begin
    // option 0 - lame predictor
    i := 0;
    while (nbits >= 8) and (i < 4) do          // 'LAME'
    begin
      ctx.lame_pred[i] := ctx.lame_str[i];
      nbits := nbits - 8;
      Inc(i);
    end;
    if nbits >= 32 then
      while (nbits >= 8) and (i < ctx.lame_str_len) do   // version number
      begin
        ctx.lame_pred[i] := ctx.lame_str[i];
        nbits := nbits - 8;
        Inc(i);
      end;
    while nbits > 0 do                          // switching bits
    begin
      if ctx.lame_bit = 0 then ctx.lame_pred[i] := b01 else ctx.lame_pred[i] := b10;
      nbits := nbits - 8;
      Inc(i);
    end;
    ctx.lame_bit := ctx.lame_bit xor (offset mod 2);
  end;
  // else: keep the prediction as is

  if ref <> nil then
  begin
    if ((nbytes = 0) or CompareMem(@ctx.lame_pred[0], ref, nbytes)) and
       (ref[nbytes] = ((Integer(ctx.lame_pred[nbytes]) shr (8 - offset)) and $FF)) then
    begin
      Result := nil;     // match
      Exit;
    end;

    // no match - check alternatives / relearn version number
    if (nbytes >= 8) and CompareMem(ref, @ctx.lame_str[0], 4) then
    begin
      i := 4;
      while (i < 4 + 16) and (i < nbytes) do
      begin
        if ref[i] = b01 then
        begin
          ctx.lame_bit := 0;
          Break;
        end
        else if ref[i] = b10 then
        begin
          ctx.lame_bit := 1;
          Break;
        end;
        ctx.lame_str[i] := ref[i];
        Inc(i);
      end;
      ctx.lame_str_len := i;
    end
    else if (nbytes = 0) and (offset > 1) then
    begin
      if ((b00 xor ref[0]) shr (8 - offset)) = 0 then
      begin
        FillChar(ctx.lame_pred[0], PNA_BUF_SIZE, b00);
        ctx.lame_alt_pred := True;
      end
      else if ((b11 xor ref[0]) shr (8 - offset)) = 0 then
      begin
        FillChar(ctx.lame_pred[0], PNA_BUF_SIZE, b11);
        ctx.lame_alt_pred := True;
      end
      else
        ctx.lame_alt_pred := False;
    end
    else if nbytes >= 1 then
    begin
      if ref[0] = b00 then
      begin
        FillChar(ctx.lame_pred[0], PNA_BUF_SIZE, b00);
        ctx.lame_alt_pred := True;
      end
      else if ref[0] = b11 then
      begin
        FillChar(ctx.lame_pred[0], PNA_BUF_SIZE, b11);
        ctx.lame_alt_pred := True;
      end
      else
        ctx.lame_alt_pred := False;
    end;
  end;
  // else: no reference, so prediction is assumed correct
end;

{ ===================== pmp_encode_main_data ======================== }

function pmp_encode_main_data(ctx: TPackMp3Ctx; enc: TAriCoder): Boolean;
var
  pad_and_aux: TBytes;
  frame: TMp3Frame;
  granule: TGranuleInfo;
  { per-channel storage }
  scf_c, scf_l_long, scf_l_short: array[0..1] of TBytes;
  abs_c, sgn_c, len_c: array[0..1] of TBytes;
  lbt_c: array[0..1] of TWordArray;
  absl_ctx_h, abss_ctx_h: array[0..1] of TBytes;
  sgnl_ctx_h, sgns_ctx_h: array[0..1] of TBytes;
  lenl_ctx_h, lens_ctx_h: array[0..1] of TBytes;
  { working pointers }
  scf, scf_prev: PByte;
  pabs, psgn, plen: PByte;
  ctx_h_abs, ctx_h_sgn, ctx_h_len: PByte;
  lbt: PWord;
  swapb: TBytes;
  pna_c: PByte;
  { contexts }
  ctx_scf, ctx_abs, ctx_pat: Byte;
  ctx_svb: array[0..1] of Byte;
  ctx_nst, ctx_bst, ctx_aux, ctx_pad: Byte;
  { statistical models }
  mod_scf: array[0..1, 0..4, 0..9] of TModelS;
  mod_abv: array[0..1, 0..7, 0..31] of TModelS;
  mod_asv: array[0..1, 0..7, 0..1] of TModelB;
  mod_sgn: array[0..1, 0..7] of TModelB;
  mod_len: array[0..1, 0..13] of TModelS;
  mod_res, mod_bst, mod_pad, mod_pap, mod_asc, mod_sgc: TModelB;
  mod_svb, mod_bvf, mod_nst, mod_aux, mod_btr, mod_abc, mod_lnc, mod_sfc: TModelS;
  { huffman reader over the raw main data }
  huffman: THuffmanReader;
  { decoding settings }
  convsetBase, linbits, tbl, rlb, sl: Integer;
  { general }
  bitp, bitc, lmaxp, sbl, flags, flagsMax: Integer;
  j_coding, bad_coding: Boolean;
  shared: array[0..1, 0..3] of Integer;
  ch, gr, p, g, r, i, c, n, j: Integer;
  scfsz, scfcnt: TIntArr4;
  vals: array[0..3] of Byte;
begin
  Result := False;

  FillChar(mod_scf, SizeOf(mod_scf), 0);
  FillChar(mod_abv, SizeOf(mod_abv), 0);
  FillChar(mod_asv, SizeOf(mod_asv), 0);
  FillChar(mod_sgn, SizeOf(mod_sgn), 0);
  FillChar(mod_len, SizeOf(mod_len), 0);
  mod_res := nil; mod_bst := nil; mod_pad := nil; mod_pap := nil;
  mod_svb := nil; mod_bvf := nil; mod_nst := nil; mod_aux := nil; mod_btr := nil;
  huffman := nil;

  SetLength(pad_and_aux, PNA_BUF_SIZE);

  ctx_svb[0] := 0; ctx_svb[1] := 0;
  ctx_nst := 0; ctx_bst := 0; ctx_aux := 0; ctx_pad := 0;
  bitp := 0; bitc := 0; lmaxp := 0; sbl := 0; flags := 0;
  bad_coding := False;
  FillChar(shared, SizeOf(shared), 0);

  try
    // --- PRE-PROCESSING: INIT MODELS / HUFFMAN READER / CONTEXT ---
    j_coding := (ctx.i_channels = MP3_STEREO) or (ctx.i_channels = MP3_JOINT_STEREO);
    huffman := THuffmanReader.Create(ctx.main_data, ctx.main_data_size);
    pmp_predict_lame_anc(ctx, -1, nil);

    mod_svb := InitS((576 div 4) + 1 + 1, (576 div 4) + 1 + 1, 1);
    mod_bvf := InitS((576 div 2) + 1, 0, 0);
    mod_nst := InitS(STUFFING_STEP + 1, STUFFING_STEP + 1, 1);
    mod_bst := InitB(16, 1);
    mod_pad := InitB(256, 1);
    mod_pap := InitB(0, 0);
    mod_aux := InitS(AUX_DATA_STEP + 1, AUX_DATA_STEP + 1, 1);
    mod_btr := InitS(16, 16, 1);
    mod_res := InitB(13 + 1, 2);

    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      for g := 0 to 9 do
      begin
        mod_scf[ch][0][g] := InitS(2, 16, 2);
        mod_scf[ch][1][g] := InitS(4, 16, 2);
        mod_scf[ch][2][g] := InitS(8, 16, 2);
        mod_scf[ch][3][g] := InitS(16, 16, 2);
        mod_scf[ch][4][g] := InitS(32, 16, 2);   // LSF intensity-stereo scf_size = 5
      end;

      if j_coding and (ch <> 0) then flagsMax := $8 else flagsMax := $2;
      for flags := 0 to flagsMax - 1 do
      begin
        mod_abv[ch][flags][1] := InitS(1 + 1, 16, 2);
        mod_abv[ch][flags][2] := InitS(2 + 1, 16, 2);
        mod_abv[ch][flags][3] := InitS(2 + 1, 16, 2);
        mod_abv[ch][flags][5] := InitS(3 + 1, 16, 2);
        mod_abv[ch][flags][6] := InitS(3 + 1, 16, 2);
        mod_abv[ch][flags][7] := InitS(5 + 1, 16, 2);
        mod_abv[ch][flags][8] := InitS(5 + 1, 16, 2);
        mod_abv[ch][flags][9] := InitS(5 + 1, 16, 2);
        mod_abv[ch][flags][10] := InitS(7 + 1, 16, 2);
        mod_abv[ch][flags][11] := InitS(7 + 1, 16, 2);
        mod_abv[ch][flags][12] := InitS(7 + 1, 16, 2);
        mod_abv[ch][flags][13] := InitS(15 + 1, 16, 2);
        mod_abv[ch][flags][15] := InitS(15 + 1, 16, 2);
        mod_abv[ch][flags][16] := InitS(15 + 1, 16, 2);
        for i := 17 to 23 do mod_abv[ch][flags][i] := mod_abv[ch][flags][16];
        mod_abv[ch][flags][24] := InitS(15 + 1, 16, 2);
        for i := 25 to 31 do mod_abv[ch][flags][i] := mod_abv[ch][flags][24];
        mod_asv[ch][flags][0] := InitB(16, 2);
        mod_asv[ch][flags][1] := InitB(16, 2);
        mod_sgn[ch][flags] := InitB(16, 2);
      end;

      for i := 1 to 13 do
        mod_len[ch][i] := InitS(i + 1, 13 + 1, 1);
    end;

    // --- PRE-PROCESSING: ALLOCATION OF MEMORY ---
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      SetLength(scf_c[ch], 40);          // 40: LSF short needs up to 36
      SetLength(scf_l_long[ch], 40);
      SetLength(scf_l_short[ch], 40);
      SetLength(abs_c[ch], 578 + 1 + 1);
      SetLength(sgn_c[ch], 578 + 1 + 1);
      SetLength(len_c[ch], 578 + 1 + 1);
      SetLength(lbt_c[ch], 576);
      SetLength(absl_ctx_h[ch], 578 + 1 + 1);
      SetLength(abss_ctx_h[ch], 578 + 1 + 1);
      SetLength(sgnl_ctx_h[ch], 578 + 1 + 1);
      SetLength(sgns_ctx_h[ch], 578 + 1 + 1);
      SetLength(lenl_ctx_h[ch], 578 + 1 + 1);
      SetLength(lens_ctx_h[ch], 578 + 1 + 1);
    end;

    // --- MAIN PROCESSING LOOP: ENCODING AND DECODING ---
    frame := ctx.firstframe;
    while frame <> nil do
    begin
      for gr := 0 to mp3_ngr(frame.mpeg) - 1 do
        for ch := 0 to ctx.g_nchannels - 1 do
        begin
          // --- MAIN DATA DECODING: PREPARATIONS ---
          granule := frame.granules[ch][gr];
          if granule.block_type = SHORT_BLOCK then sbl := 1 else sbl := 0;
          lmaxp := granule.main_data_bit;
          pabs := @abs_c[ch][1];
          psgn := @sgn_c[ch][1];
          plen := @len_c[ch][1];
          lbt := @lbt_c[ch][0];

          // set compression flags (note: reads the previous flags value)
          if (not j_coding) or (ch = 0) then
            flags := sbl
          else
            flags := (sbl shl 0) or
                     (Integer(frame.stereo_ms) shl 1) or
                     ((flags xor sbl) shl 2);

          // store sharing info
          if gr = 0 then
          begin
            shared[ch][0] := (Integer(granule.share) shr 3) and $1;
            shared[ch][1] := (Integer(granule.share) shr 2) and $1;
            shared[ch][2] := (Integer(granule.share) shr 1) and $1;
            shared[ch][3] := (Integer(granule.share) shr 0) and $1;
          end;

          huffman.ResetCounter;
          bitc := 0;
          bad_coding := False;

          // ---> SCALEFACTOR PROCESSING <---
          if frame.mpeg <> MP3_V1_0 then
          begin
            // --- MPEG-2/2.5 (LSF): scfcnt[g] values of scfsz[g] bits, linear ---
            mp3_lsf_scf_params(frame, granule, ch, scfsz, scfcnt);
            scf := @scf_c[ch][0];
            scf_prev := @scf_l_long[ch][0];
            ctx_scf := 0;
            p := 0;
            for g := 0 to 3 do
            begin
              sl := scfsz[g];
              if sl = 0 then
              begin
                for j := 0 to scfcnt[g] - 1 do
                begin
                  scf[p] := 0;
                  Inc(p);
                end;
              end
              else
              begin
                mod_sfc := mod_scf[ch][sl - 1][g];
                for j := 0 to scfcnt[g] - 1 do
                begin
                  scf[p] := huffman.ReadBits(sl);
                  ShiftModel(mod_sfc, ctx_scf, scf_prev[p]);
                  EncodeAri(enc, mod_sfc, scf[p]);
                  ctx_scf := scf[p];
                  Inc(p);
                end;
              end;
            end;
            swapb := scf_c[ch]; scf_c[ch] := scf_l_long[ch]; scf_l_long[ch] := swapb;
          end
          else if sbl = 0 then
          begin
            // --- LONG BLOCKS: 21 scalefactors with/without sharing ---
            scf := @scf_c[ch][0];
            scf_prev := @scf_l_long[ch][0];
            ctx_scf := 0;
            p := 0;
            for g := 0 to 3 do
            begin
              if g < 2 then sl := slength_table(granule.slength, 0)
                       else sl := slength_table(granule.slength, 1);
              if (gr and shared[ch][g]) <> 0 then
              begin
                // shared
                Move(scf_prev[p], scf[p], scf_width_FLAT[g]);
                p := scf_bounds_FLAT[g];
                ctx_scf := scf[p - 1];
              end
              else if sl = 0 then
              begin
                // zero slength
                FillChar(scf[p], scf_width_FLAT[g], 0);
                p := scf_bounds_FLAT[g];
                ctx_scf := 0;
              end
              else
              begin
                if shared[ch][g] <> 0 then mod_sfc := mod_scf[ch][sl - 1][g or $4]
                                      else mod_sfc := mod_scf[ch][sl - 1][g];
                while p < scf_bounds_FLAT[g] do
                begin
                  scf[p] := huffman.ReadBits(sl);
                  ShiftModel(mod_sfc, ctx_scf, scf_prev[p]);
                  EncodeAri(enc, mod_sfc, scf[p]);
                  ctx_scf := scf[p];
                  Inc(p);
                end;
              end;
            end;
            swapb := scf_c[ch]; scf_c[ch] := scf_l_long[ch]; scf_l_long[ch] := swapb;
          end
          else
          begin
            // --- SHORT BLOCKS (only non shared) ---
            for i := 0 to 2 do          // 3 subblocks
            begin
              scf := @scf_c[ch][0];
              scf_prev := @scf_l_short[ch][0];
              ctx_scf := 0;
              p := 0;
              for g := 0 to 1 do        // lo/hi groups
              begin
                sl := slength_table(granule.slength, g);
                if sl = 0 then
                begin
                  FillChar(scf[p], scf_lh_width_short_FLAT[g], 0);
                  p := scf_lh_bounds_short_FLAT[g];
                end
                else
                begin
                  mod_sfc := mod_scf[ch][sl - 1][g or $8];
                  while p < scf_lh_bounds_short_FLAT[g] do
                  begin
                    scf[p] := huffman.ReadBits(sl);
                    ShiftModel(mod_sfc, ctx_scf, scf_prev[p]);
                    EncodeAri(enc, mod_sfc, scf[p]);
                    ctx_scf := scf[p];
                    Inc(p);
                  end;
                end;
              end;
              swapb := scf_c[ch]; scf_c[ch] := scf_l_short[ch]; scf_l_short[ch] := swapb;
            end;
          end;

          // sanity check - main data not big enough (no rollback for scfs)
          if huffman.GetCount > lmaxp then
          begin
            ctx.ErrorMessage := Format('huffman decoding error (in frame #%d)', [frame.n]);
            ctx.ErrorLevel := 2;
            Exit;
          end;

          // ---> COEFFICIENTS PROCESSING <---

          // --- COEFFICIENT DECODING: BIG VALUES ---
          p := 0;
          r := 0;
          while (r < 3) and (not bad_coding) do
          begin
            tbl := granule.region_table[r];
            if tbl = 0 then           // tbl0 skipping
            begin
              p := granule.region_bound[r];
              Inc(r);
              Continue;
            end;
            convsetBase := BV_DEC_TABLE[tbl].convsetBase;
            if convsetBase < 0 then   // illegal table?
            begin
              ctx.ErrorMessage := Format('bad huffman table (%d) used (in frame #%d)',
                [tbl, frame.n]);
              ctx.ErrorLevel := 2;
              Exit;
            end;
            linbits := BV_DEC_TABLE[tbl].linbits;

            while p < granule.region_bound[r] do
            begin
              huffman.DecodePair(convsetBase, vals);
              pabs[p] := vals[0];
              pabs[p + 1] := vals[1];
              for i := 0 to 1 do
              begin
                if pabs[p] > 0 then
                begin
                  if (linbits > 0) and (pabs[p] = 15) then
                  begin
                    lbt[p] := huffman.ReadBits(linbits);
                    plen[p] := BITLEN8192P(lbt[p]);
                  end;
                  psgn[p] := huffman.ReadBit;
                end;
                Inc(p);
              end;
              if huffman.GetCount > lmaxp then   // bad coding rollback
              begin
                {$IFDEF PMP_COVERAGE} Inc(cov_bad_coding); {$ENDIF}
                bad_coding := True;
                p := p - 1; pabs[p] := 0; psgn[p] := 0; plen[p] := 0;
                p := p - 1; pabs[p] := 0; psgn[p] := 0; plen[p] := 0;
                huffman.RewindBits(huffman.GetCount - bitc);
                Break;
              end;
              bitc := huffman.GetCount;
            end;
            Inc(r);
          end;

          // --- COEFFICIENT DECODING: SMALL VALUES ---
          if not bad_coding then
          begin
            if granule.select_htabB <> 0 then convsetBase := HTABB_DEC_CONVSETBASE
                                         else convsetBase := HTABA_DEC_CONVSETBASE;
            bitc := huffman.GetCount;
            while p < 576 do
            begin
              if bitc = lmaxp then Break;
              huffman.DecodeQuadruple(convsetBase, vals);
              pabs[p] := vals[0];
              pabs[p + 1] := vals[1];
              pabs[p + 2] := vals[2];
              pabs[p + 3] := vals[3];
              for i := 0 to 3 do
              begin
                if pabs[p] > 0 then psgn[p] := huffman.ReadBit;
                Inc(p);
              end;
              if huffman.GetCount > lmaxp then   // bad coding rollback
              begin
                {$IFDEF PMP_COVERAGE} Inc(cov_bad_coding); {$ENDIF}
                bad_coding := True;
                for i := 0 to 3 do
                begin
                  p := p - 1;
                  pabs[p] := 0;
                  psgn[p] := 0;
                end;
                huffman.RewindBits(huffman.GetCount - bitc);
                Break;
              end;
              bitc := huffman.GetCount;
            end;
          end;

          // --- SETTING AND ENCODING OF SV BOUND ---
          granule.sv_bound := p;
          if sbl = 0 then mod_svb.ShiftContext(ctx_svb[ch])
                     else mod_svb.ShiftContext(144 + 1);
          if p >= granule.region_bound[2] then
          begin
            // proper files: encode actual sv bound
            c := granule.sv_bound shr 2;
            EncodeAri(enc, mod_svb, c);
            if sbl = 0 then ctx_svb[ch] := c;
          end
          else
          begin
            // broken files: encode negative diff with r2 bound
            {$IFDEF PMP_COVERAGE} Inc(cov_svb_broken); {$ENDIF}
            EncodeAri(enc, mod_svb, 144 + 1);
            c := (granule.region_bound[2] - granule.sv_bound) shr 1;
            EncodeAri(enc, mod_bvf, c);
            granule.region_bound[2] := p;
            for i := 1 downto 0 do
              if p < granule.region_bound[i] then granule.region_bound[i] := p
              else Break;
          end;

          // --- COEFFICIENT ENCODING: PREPARATIONS ---
          if sbl = 0 then
          begin
            ctx_h_abs := @absl_ctx_h[ch][1];
            ctx_h_sgn := @sgnl_ctx_h[ch][1];
            ctx_h_len := @lenl_ctx_h[ch][1];
          end
          else
          begin
            ctx_h_abs := @abss_ctx_h[ch][1];
            ctx_h_sgn := @sgns_ctx_h[ch][1];
            ctx_h_len := @lens_ctx_h[ch][1];
          end;
          ctx_abs := 0;
          ctx_pat := 0;
          rlb := granule.region_bound[2];
          mod_sgc := mod_sgn[ch][flags];

          // --- COEFFICIENT ENCODING: SMALL VALUES ---
          mod_asc := mod_asv[ch][flags][granule.select_htabB];
          p := granule.sv_bound - 1;
          while p >= rlb do
          begin
            ShiftModel(mod_asc, ctx_pat, ctx_h_abs[p]);
            EncodeAri(enc, mod_asc, pabs[p]);                    // absolutes
            ctx_pat := ((ctx_pat shl 1) or pabs[p]) and $F;
            ctx_abs := (2 * pabs[p] + 5 * ctx_abs + 3) div 7;
            if pabs[p] = 1 then
            begin
              ShiftModel(mod_sgc, ctx_h_abs[p], ctx_h_sgn[p]);
              EncodeAri(enc, mod_sgc, psgn[p]);                  // signs
            end;
            p := p - 1;
          end;

          // --- COEFFICIENT ENCODING: BIG VALUES ---
          for r := 2 downto 0 do
          begin
            if r = 0 then rlb := 0 else rlb := granule.region_bound[r - 1];
            if p < rlb then Continue;
            tbl := granule.region_table[r];
            if tbl = 0 then                 // tbl0 skipping
            begin
              {$IFDEF PMP_COVERAGE} Inc(cov_tbl0_back); {$ENDIF}
              FillChar(pabs[rlb], p - rlb, 0);
              p := rlb;
              ctx_abs := 0;
              Continue;
            end;
            linbits := BV_DEC_TABLE[tbl].linbits;
            mod_abc := mod_abv[ch][flags][tbl];
            mod_lnc := mod_len[ch][linbits];

            while p >= rlb do
            begin
              ShiftModel(mod_abc, ctx_abs, ctx_h_abs[p]);
              EncodeAri(enc, mod_abc, pabs[p]);                  // absolutes
              ctx_abs := (2 * pabs[p] + 5 * ctx_abs + 3) div 7;
              if pabs[p] > 0 then
              begin
                ShiftModel(mod_sgc, ctx_h_abs[p], ctx_h_sgn[p]);
                EncodeAri(enc, mod_sgc, psgn[p]);                // signs
                if (linbits > 0) and (pabs[p] = 15) then
                begin
                  mod_lnc.ShiftContext(ctx_h_len[p]);
                  EncodeAri(enc, mod_lnc, plen[p]);              // bitlengths
                  for i := plen[p] - 2 downto 0 do
                  begin
                    ShiftModel(mod_res, plen[p], i);             // bit residuals
                    EncodeAri(enc, mod_res, BitN(lbt[p], i));
                  end;
                end;
              end;
              p := p - 1;
            end;
          end;

          // --- COEFFICIENTS FINISHED: UPDATE CONTEXT ---
          p := granule.sv_bound;
          if p < 578 then FillChar(pabs[p], 578 - p, 0);
          if (not j_coding) or (ch = 0) then
          begin
            // channel 0 context
            for i := 578 - 1 downto 0 do
            begin
              ctx_h_abs[i] := (2 * pabs[i] + pabs[i - 1] + pabs[i + 1] +
                               3 * ctx_h_abs[i] + 3) div 7;
              if pabs[i] > 0 then
              begin
                ctx_h_sgn[i] := ((ctx_h_sgn[i] shl 1) or (psgn[i] and $1)) and $F;
                if pabs[i] = 15 then
                  ctx_h_len[i] := (2 * plen[i] + ctx_h_len[i] + 2) div 3
                else
                  ctx_h_len[i] := ctx_h_len[i] shr 1;
              end
              else
              begin
                ctx_h_sgn[i] := (ctx_h_sgn[i] shl 1) and $F;
                ctx_h_len[i] := ctx_h_len[i] shr 1;
              end;
            end;

            if j_coding then
            begin
              // channel 1 context
              if sbl = 0 then
              begin
                ctx_h_abs := @absl_ctx_h[1][1];
                ctx_h_sgn := @sgnl_ctx_h[1][1];
                ctx_h_len := @lenl_ctx_h[1][1];
              end
              else
              begin
                ctx_h_abs := @abss_ctx_h[1][1];
                ctx_h_sgn := @sgns_ctx_h[1][1];
                ctx_h_len := @lens_ctx_h[1][1];
              end;
              if p < 578 then
              begin
                FillChar(ctx_h_abs[p], 578 - p, 0);
                FillChar(ctx_h_sgn[p], 578 - p, 2);
                FillChar(ctx_h_len[p], 578 - p, 0);
              end;
              for i := p - 1 downto 0 do
              begin
                ctx_h_abs[i] := pabs[i];
                if pabs[i] > 0 then
                begin
                  ctx_h_sgn[i] := psgn[i];
                  if pabs[i] = 15 then ctx_h_len[i] := plen[i]
                                  else ctx_h_len[i] := 0;
                end
                else
                begin
                  ctx_h_sgn[i] := 2;
                  ctx_h_len[i] := 0;
                end;
              end;
            end;
          end;

          // ---> RECONSTRUCTION INFORMATION: STUFFING BITS <---
          n := lmaxp - bitc;               // # of stuffing bits
          if n < 0 then                    // guard (see aux note below)
          begin
            ctx.ErrorMessage := Format('bad stuffing bit count (%d, in frame #%d)',
              [n, frame.n]);
            ctx.ErrorLevel := 2;
            Exit;
          end;
          if n = 0 then                    // the preferred case
          begin
            mod_nst.ShiftContext(ctx_nst);
            EncodeAri(enc, mod_nst, 0);
            ctx_nst := 0;
          end
          else
          begin
            {$IFDEF PMP_COVERAGE} Inc(cov_stuffing); {$ENDIF}
            while n >= STUFFING_STEP do
            begin
              mod_nst.ShiftContext(ctx_nst);
              EncodeAri(enc, mod_nst, STUFFING_STEP);
              ctx_nst := STUFFING_STEP;
              n := n - STUFFING_STEP;
            end;
            mod_nst.ShiftContext(ctx_nst);
            EncodeAri(enc, mod_nst, n);
            ctx_nst := n;
            // encode stuffing bits
            while bitc < lmaxp do
            begin
              mod_bst.ShiftContext(ctx_bst);
              c := huffman.ReadBit;
              EncodeAri(enc, mod_bst, c);
              ctx_bst := ((ctx_bst shl 1) or c) and $F;
              Inc(bitc);
            end;
          end;

          // ---> GRANULE FINISHED! <---
          bitp := bitp + lmaxp;
        end;

      // ---> ENCODE BITRATE <---
      if ctx.i_bitrate = -1 then
      begin
        mod_btr.ShiftContext(mp3_bitrate_pred(ctx.i_samplerate, frame.main_size));
        EncodeAri(enc, mod_btr, frame.bits);
      end;

      // ---> RECONSTRUCTION INFORMATION: AUX DATA AND PADDING <---
      if (frame <> ctx.lastframe) and (ctx.i_bit_res <> 0) then
      begin
        if frame.aux_size + frame.next.bit_reservoir < 511 then
          n := frame.aux_size                          // byte size of aux data
        else
          n := 511 - frame.next.bit_reservoir;         // space from bit reservoir
        // Guard absent from the C original: on a corrupted stream aux_size or
        // (511 - bit_reservoir) can go negative, and encode_ari() then indexes
        // the model with a negative symbol. In C that is a heap overflow
        // (packmp3.cpp:6867); here we fail cleanly instead. Unreachable for
        // any input the C handles without UB, so byte-exactness is unaffected.
        if n < 0 then
        begin
          ctx.ErrorMessage := Format('bad aux data size (%d, in frame #%d)', [n, frame.n]);
          ctx.ErrorLevel := 2;
          Exit;
        end;
        while n >= AUX_DATA_STEP do
        begin
          mod_aux.ShiftContext(ctx_aux);
          EncodeAri(enc, mod_aux, AUX_DATA_STEP);
          ctx_aux := AUX_DATA_STEP;
          n := n - AUX_DATA_STEP;
        end;
        mod_aux.ShiftContext(ctx_aux);
        EncodeAri(enc, mod_aux, n);
        ctx_aux := n;
      end;

      // # of padding and aux data bits
      n := ((frame.main_size + frame.aux_size) * 8) - bitp;
      if (n < 0) or (n > (PNA_BUF_SIZE - 1) * 8) then
      begin
        ctx.ErrorMessage := Format('bad padding/aux size (%d bits, in frame #%d)',
          [n, frame.n]);
        ctx.ErrorLevel := 2;
        Exit;
      end;

      // locally store padding and aux data
      pna_c := @pad_and_aux[0];
      i := n;
      while i >= 8 do
      begin
        pna_c^ := Byte(huffman.ReadBits(8));
        Inc(pna_c);
        i := i - 8;
      end;
      pna_c^ := Byte(huffman.ReadBits(i));

      // make and check prediction
      if pmp_predict_lame_anc(ctx, n, @pad_and_aux[0]) = nil then
      begin
        {$IFDEF PMP_COVERAGE} Inc(cov_pad_pred_ok); {$ENDIF}
        EncodeAri(enc, mod_pap, 1)          // prediction matches
      end
      else
      begin
        {$IFDEF PMP_COVERAGE} Inc(cov_pad_pred_no); {$ENDIF}
        EncodeAri(enc, mod_pap, 0);         // prediction doesn't match
        huffman.RewindBits(n);
        ctx_pad := $FF;
        while n > 0 do
        begin
          mod_pad.ShiftContext(ctx_pad);
          c := huffman.ReadBit;
          EncodeAri(enc, mod_pad, c);
          ctx_pad := ((ctx_pad shl 1) or c) and $FF;
          n := n - 1;
        end;
      end;

      // ---> FRAME FINISHED! <----
      frame := frame.next;
      bitp := 0;
    end;

    Result := True;

  finally
    // ---> AFTER ENCODING: CLEAN UP <---
    huffman.Free;
    mod_svb.Free;
    mod_bvf.Free;
    mod_nst.Free;
    mod_bst.Free;
    mod_pad.Free;
    mod_pap.Free;
    mod_aux.Free;
    mod_btr.Free;
    mod_res.Free;
    for ch := 0 to 1 do
    begin
      for sl := 0 to 4 do
        for g := 0 to 9 do
          mod_scf[ch][sl][g].Free;
      for flags := 0 to 7 do
      begin
        for i := 0 to High(ABV_UNIQUE) do
          mod_abv[ch][flags][ABV_UNIQUE[i]].Free;
        mod_asv[ch][flags][0].Free;
        mod_asv[ch][flags][1].Free;
        mod_sgn[ch][flags].Free;
      end;
      for i := 0 to 13 do
        mod_len[ch][i].Free;
    end;
  end;
end;

{ ===================== pmp_decode_main_data ======================== }

function pmp_decode_main_data(ctx: TPackMp3Ctx; dec: TAriCoder): Boolean;
var
  pad_and_aux: TBytes;
  frame: TMp3Frame;
  granule: TGranuleInfo;
  { per-channel storage }
  scf_c, scf_l_long, scf_l_short: array[0..1] of TBytes;
  abs_c, sgn_c, len_c: array[0..1] of TBytes;
  lbt_c: array[0..1] of TWordArray;
  absl_ctx_h, abss_ctx_h: array[0..1] of TBytes;
  sgnl_ctx_h, sgns_ctx_h: array[0..1] of TBytes;
  lenl_ctx_h, lens_ctx_h: array[0..1] of TBytes;
  { working pointers }
  scf, scf_prev: PByte;
  pabs, psgn, plen: PByte;
  ctx_h_abs, ctx_h_sgn, ctx_h_len: PByte;
  lbt: PWord;
  swapb: TBytes;
  pna_c: PByte;
  { contexts }
  ctx_scf, ctx_abs, ctx_pat: Byte;
  ctx_svb: array[0..1] of Byte;
  ctx_nst, ctx_bst, ctx_aux, ctx_pad: Byte;
  { statistical models }
  mod_scf: array[0..1, 0..4, 0..9] of TModelS;
  mod_abv: array[0..1, 0..7, 0..31] of TModelS;
  mod_asv: array[0..1, 0..7, 0..1] of TModelB;
  mod_sgn: array[0..1, 0..7] of TModelB;
  mod_len: array[0..1, 0..13] of TModelS;
  mod_res, mod_bst, mod_pad, mod_pap, mod_asc, mod_sgc: TModelB;
  mod_svb, mod_bvf, mod_nst, mod_aux, mod_btr, mod_abc, mod_lnc, mod_sfc: TModelS;
  { huffman writer producing the reconstructed main data }
  huffman: THuffmanWriter;
  { encoding settings }
  rowBase, linbits, tbl, rlb, sl, bitres: Integer;
  { general }
  bitp, sbl, flags, flagsMax: Integer;
  j_coding: Boolean;
  shared: array[0..1, 0..3] of Integer;
  ch, gr, p, g, r, i, c, n, j: Integer;
  scfsz, scfcnt: TIntArr4;
  vals: array[0..3] of Byte;
begin
  Result := False;

  FillChar(mod_scf, SizeOf(mod_scf), 0);
  FillChar(mod_abv, SizeOf(mod_abv), 0);
  FillChar(mod_asv, SizeOf(mod_asv), 0);
  FillChar(mod_sgn, SizeOf(mod_sgn), 0);
  FillChar(mod_len, SizeOf(mod_len), 0);
  mod_res := nil; mod_bst := nil; mod_pad := nil; mod_pap := nil;
  mod_svb := nil; mod_bvf := nil; mod_nst := nil; mod_aux := nil; mod_btr := nil;
  huffman := nil;

  SetLength(pad_and_aux, PNA_BUF_SIZE);

  ctx_svb[0] := 0; ctx_svb[1] := 0;
  ctx_nst := 0; ctx_bst := 0; ctx_aux := 0; ctx_pad := 0;
  bitp := 0; sbl := 0; flags := 0; bitres := 0;
  FillChar(shared, SizeOf(shared), 0);

  try
    // --- PRE-PROCESSING: INIT MODELS / HUFFMAN WRITER / CONTEXT ---
    j_coding := (ctx.i_channels = MP3_STEREO) or (ctx.i_channels = MP3_JOINT_STEREO);
    huffman := THuffmanWriter.Create(0);
    pmp_predict_lame_anc(ctx, -1, nil);

    mod_svb := InitS((576 div 4) + 1 + 1, (576 div 4) + 1 + 1, 1);
    mod_bvf := InitS((576 div 2) + 1, 0, 0);
    mod_nst := InitS(STUFFING_STEP + 1, STUFFING_STEP + 1, 1);
    mod_bst := InitB(16, 1);
    mod_pad := InitB(256, 1);
    mod_pap := InitB(0, 0);
    mod_aux := InitS(AUX_DATA_STEP + 1, AUX_DATA_STEP + 1, 1);
    mod_btr := InitS(16, 16, 1);
    mod_res := InitB(13 + 1, 2);

    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      for g := 0 to 9 do
      begin
        mod_scf[ch][0][g] := InitS(2, 16, 2);
        mod_scf[ch][1][g] := InitS(4, 16, 2);
        mod_scf[ch][2][g] := InitS(8, 16, 2);
        mod_scf[ch][3][g] := InitS(16, 16, 2);
        mod_scf[ch][4][g] := InitS(32, 16, 2);
      end;

      if j_coding and (ch <> 0) then flagsMax := $8 else flagsMax := $2;
      for flags := 0 to flagsMax - 1 do
      begin
        mod_abv[ch][flags][1] := InitS(1 + 1, 16, 2);
        mod_abv[ch][flags][2] := InitS(2 + 1, 16, 2);
        mod_abv[ch][flags][3] := InitS(2 + 1, 16, 2);
        mod_abv[ch][flags][5] := InitS(3 + 1, 16, 2);
        mod_abv[ch][flags][6] := InitS(3 + 1, 16, 2);
        mod_abv[ch][flags][7] := InitS(5 + 1, 16, 2);
        mod_abv[ch][flags][8] := InitS(5 + 1, 16, 2);
        mod_abv[ch][flags][9] := InitS(5 + 1, 16, 2);
        mod_abv[ch][flags][10] := InitS(7 + 1, 16, 2);
        mod_abv[ch][flags][11] := InitS(7 + 1, 16, 2);
        mod_abv[ch][flags][12] := InitS(7 + 1, 16, 2);
        mod_abv[ch][flags][13] := InitS(15 + 1, 16, 2);
        mod_abv[ch][flags][15] := InitS(15 + 1, 16, 2);
        mod_abv[ch][flags][16] := InitS(15 + 1, 16, 2);
        for i := 17 to 23 do mod_abv[ch][flags][i] := mod_abv[ch][flags][16];
        mod_abv[ch][flags][24] := InitS(15 + 1, 16, 2);
        for i := 25 to 31 do mod_abv[ch][flags][i] := mod_abv[ch][flags][24];
        mod_asv[ch][flags][0] := InitB(16, 2);
        mod_asv[ch][flags][1] := InitB(16, 2);
        mod_sgn[ch][flags] := InitB(16, 2);
      end;

      for i := 1 to 13 do
        mod_len[ch][i] := InitS(i + 1, 13 + 1, 1);
    end;

    // --- PRE-PROCESSING: ALLOCATION OF MEMORY ---
    for ch := 0 to ctx.g_nchannels - 1 do
    begin
      SetLength(scf_c[ch], 40);
      SetLength(scf_l_long[ch], 40);
      SetLength(scf_l_short[ch], 40);
      SetLength(abs_c[ch], 578 + 1 + 1);
      SetLength(sgn_c[ch], 578 + 1 + 1);
      SetLength(len_c[ch], 578 + 1 + 1);
      SetLength(lbt_c[ch], 576);
      SetLength(absl_ctx_h[ch], 578 + 1 + 1);
      SetLength(abss_ctx_h[ch], 578 + 1 + 1);
      SetLength(sgnl_ctx_h[ch], 578 + 1 + 1);
      SetLength(sgns_ctx_h[ch], 578 + 1 + 1);
      SetLength(lenl_ctx_h[ch], 578 + 1 + 1);
      SetLength(lens_ctx_h[ch], 578 + 1 + 1);
    end;

    // --- MAIN PROCESSING LOOP: DECODING AND ENCODING ---
    frame := ctx.firstframe;
    while frame <> nil do
    begin
      // record main index
      frame.main_index := huffman.GetPos;

      for gr := 0 to mp3_ngr(frame.mpeg) - 1 do
        for ch := 0 to ctx.g_nchannels - 1 do
        begin
          granule := frame.granules[ch][gr];
          if granule.block_type = SHORT_BLOCK then sbl := 1 else sbl := 0;
          pabs := @abs_c[ch][1];
          psgn := @sgn_c[ch][1];
          plen := @len_c[ch][1];
          lbt := @lbt_c[ch][0];

          if (not j_coding) or (ch = 0) then
            flags := sbl
          else
            flags := (sbl shl 0) or
                     (Integer(frame.stereo_ms) shl 1) or
                     ((flags xor sbl) shl 2);

          if gr = 0 then
          begin
            shared[ch][0] := (Integer(granule.share) shr 3) and $1;
            shared[ch][1] := (Integer(granule.share) shr 2) and $1;
            shared[ch][2] := (Integer(granule.share) shr 1) and $1;
            shared[ch][3] := (Integer(granule.share) shr 0) and $1;
          end;

          huffman.ResetCounter;
          // store bit reservoir state
          frame.bit_reservoir := bitres;

          // ---> SCALEFACTOR PROCESSING <---
          if frame.mpeg <> MP3_V1_0 then
          begin
            // --- MPEG-2/2.5 (LSF) ---
            mp3_lsf_scf_params(frame, granule, ch, scfsz, scfcnt);
            scf := @scf_c[ch][0];
            scf_prev := @scf_l_long[ch][0];
            ctx_scf := 0;
            p := 0;
            for g := 0 to 3 do
            begin
              sl := scfsz[g];
              if sl = 0 then
              begin
                for j := 0 to scfcnt[g] - 1 do
                begin
                  scf[p] := 0;
                  Inc(p);
                end;
              end
              else
              begin
                mod_sfc := mod_scf[ch][sl - 1][g];
                for j := 0 to scfcnt[g] - 1 do
                begin
                  ShiftModel(mod_sfc, ctx_scf, scf_prev[p]);
                  scf[p] := DecodeAri(dec, mod_sfc);
                  huffman.WriteBits(scf[p], sl);
                  ctx_scf := scf[p];
                  Inc(p);
                end;
              end;
            end;
            swapb := scf_c[ch]; scf_c[ch] := scf_l_long[ch]; scf_l_long[ch] := swapb;
          end
          else if sbl = 0 then
          begin
            // --- LONG BLOCKS ---
            scf := @scf_c[ch][0];
            scf_prev := @scf_l_long[ch][0];
            ctx_scf := 0;
            p := 0;
            for g := 0 to 3 do
            begin
              if g < 2 then sl := slength_table(granule.slength, 0)
                       else sl := slength_table(granule.slength, 1);
              if (gr and shared[ch][g]) <> 0 then
              begin
                Move(scf_prev[p], scf[p], scf_width_FLAT[g]);
                p := scf_bounds_FLAT[g];
                ctx_scf := scf[p - 1];
              end
              else if sl = 0 then
              begin
                FillChar(scf[p], scf_width_FLAT[g], 0);
                p := scf_bounds_FLAT[g];
                ctx_scf := 0;
              end
              else
              begin
                if shared[ch][g] <> 0 then mod_sfc := mod_scf[ch][sl - 1][g or $4]
                                      else mod_sfc := mod_scf[ch][sl - 1][g];
                while p < scf_bounds_FLAT[g] do
                begin
                  ShiftModel(mod_sfc, ctx_scf, scf_prev[p]);
                  scf[p] := DecodeAri(dec, mod_sfc);
                  huffman.WriteBits(scf[p], sl);
                  ctx_scf := scf[p];
                  Inc(p);
                end;
              end;
            end;
            swapb := scf_c[ch]; scf_c[ch] := scf_l_long[ch]; scf_l_long[ch] := swapb;
          end
          else
          begin
            // --- SHORT BLOCKS ---
            for i := 0 to 2 do
            begin
              scf := @scf_c[ch][0];
              scf_prev := @scf_l_short[ch][0];
              ctx_scf := 0;
              p := 0;
              for g := 0 to 1 do
              begin
                sl := slength_table(granule.slength, g);
                if sl = 0 then
                begin
                  FillChar(scf[p], scf_lh_width_short_FLAT[g], 0);
                  p := scf_lh_bounds_short_FLAT[g];
                end
                else
                begin
                  mod_sfc := mod_scf[ch][sl - 1][g or $8];
                  while p < scf_lh_bounds_short_FLAT[g] do
                  begin
                    ShiftModel(mod_sfc, ctx_scf, scf_prev[p]);
                    scf[p] := DecodeAri(dec, mod_sfc);
                    huffman.WriteBits(scf[p], sl);
                    ctx_scf := scf[p];
                    Inc(p);
                  end;
                end;
              end;
              swapb := scf_c[ch]; scf_c[ch] := scf_l_short[ch]; scf_l_short[ch] := swapb;
            end;
          end;

          // ---> COEFFICIENTS PROCESSING <---

          // --- DECODING AND FIXING OF SV BOUND ---
          if sbl = 0 then mod_svb.ShiftContext(ctx_svb[ch])
                     else mod_svb.ShiftContext(144 + 1);
          c := DecodeAri(dec, mod_svb);
          if c <= 144 then                       // proper files
          begin
            granule.sv_bound := c shl 2;
            if (granule.region_bound[2] mod 4) = 2 then
              granule.sv_bound := granule.sv_bound + 2;
            if sbl = 0 then ctx_svb[ch] := c;
          end
          else                                   // broken files
          begin
            c := DecodeAri(dec, mod_bvf);
            granule.sv_bound := granule.region_bound[2] - (c shl 1);
            granule.region_bound[2] := granule.sv_bound;
            for i := 1 downto 0 do
              if granule.sv_bound < granule.region_bound[i] then
                granule.region_bound[i] := granule.sv_bound
              else
                Break;
          end;

          // --- COEFFICIENT DECODING: PREPARATIONS ---
          if granule.block_type <> SHORT_BLOCK then
          begin
            ctx_h_abs := @absl_ctx_h[ch][1];
            ctx_h_sgn := @sgnl_ctx_h[ch][1];
            ctx_h_len := @lenl_ctx_h[ch][1];
          end
          else
          begin
            ctx_h_abs := @abss_ctx_h[ch][1];
            ctx_h_sgn := @sgns_ctx_h[ch][1];
            ctx_h_len := @lens_ctx_h[ch][1];
          end;
          ctx_abs := 0;
          ctx_pat := 0;
          rlb := granule.region_bound[2];
          mod_sgc := mod_sgn[ch][flags];

          // --- COEFFICIENT DECODING: SMALL VALUES ---
          mod_asc := mod_asv[ch][flags][granule.select_htabB];
          p := granule.sv_bound - 1;
          while p >= rlb do
          begin
            ShiftModel(mod_asc, ctx_pat, ctx_h_abs[p]);
            pabs[p] := DecodeAri(dec, mod_asc);                  // absolutes
            ctx_pat := ((ctx_pat shl 1) or pabs[p]) and $F;
            ctx_abs := (2 * pabs[p] + 5 * ctx_abs + 3) div 7;
            if pabs[p] = 1 then
            begin
              ShiftModel(mod_sgc, ctx_h_abs[p], ctx_h_sgn[p]);
              psgn[p] := DecodeAri(dec, mod_sgc);                // signs
            end;
            p := p - 1;
          end;

          // --- COEFFICIENT DECODING: BIG VALUES ---
          for r := 2 downto 0 do
          begin
            if r = 0 then rlb := 0 else rlb := granule.region_bound[r - 1];
            if p < rlb then Continue;
            tbl := granule.region_table[r];
            if tbl = 0 then                 // tbl0 skipping
            begin
              FillChar(pabs[rlb], p - rlb, 0);
              p := rlb;
              ctx_abs := 0;
              Continue;
            end;
            linbits := BV_ENC_TABLE[tbl].linbits;
            mod_abc := mod_abv[ch][flags][tbl];
            mod_lnc := mod_len[ch][linbits];

            while p >= rlb do
            begin
              ShiftModel(mod_abc, ctx_abs, ctx_h_abs[p]);
              pabs[p] := DecodeAri(dec, mod_abc);                // absolutes
              ctx_abs := (2 * pabs[p] + 5 * ctx_abs + 3) div 7;
              if pabs[p] > 0 then
              begin
                ShiftModel(mod_sgc, ctx_h_abs[p], ctx_h_sgn[p]);
                psgn[p] := DecodeAri(dec, mod_sgc);              // signs
                if (linbits > 0) and (pabs[p] = 15) then
                begin
                  mod_lnc.ShiftContext(ctx_h_len[p]);
                  plen[p] := DecodeAri(dec, mod_lnc);            // bitlengths
                  if plen[p] > 0 then
                  begin
                    lbt[p] := 1;
                    for i := plen[p] - 2 downto 0 do
                    begin
                      ShiftModel(mod_res, plen[p], i);           // bit residuals
                      lbt[p] := (lbt[p] shl 1) or DecodeAri(dec, mod_res);
                    end;
                  end
                  else
                    lbt[p] := 0;
                end;
              end;
              p := p - 1;
            end;
          end;

          // --- COEFFICIENT ENCODING: BIG VALUES ---
          p := 0;
          for r := 0 to 2 do
          begin
            tbl := granule.region_table[r];
            if tbl = 0 then                 // tbl0 skipping
            begin
              p := granule.region_bound[r];
              Continue;
            end;
            rowBase := BV_ENC_TABLE[tbl].rowBase;
            linbits := BV_ENC_TABLE[tbl].linbits;

            while p < granule.region_bound[r] do
            begin
              vals[0] := pabs[p];
              vals[1] := pabs[p + 1];
              huffman.EncodePair(rowBase, vals);
              for i := 0 to 1 do
              begin
                if pabs[p] > 0 then
                begin
                  if (linbits > 0) and (pabs[p] = 15) then
                    huffman.WriteBits(lbt[p], linbits);
                  huffman.WriteBit(psgn[p]);
                end;
                Inc(p);
              end;
            end;
          end;

          // --- COEFFICIENT ENCODING: SMALL VALUES ---
          if granule.select_htabB <> 0 then rowBase := HTABB_ENC_ROWBASE
                                       else rowBase := HTABA_ENC_ROWBASE;
          while p < granule.sv_bound do
          begin
            vals[0] := pabs[p];
            vals[1] := pabs[p + 1];
            vals[2] := pabs[p + 2];
            vals[3] := pabs[p + 3];
            huffman.EncodeQuadruple(rowBase, vals);
            for i := 0 to 3 do
            begin
              if pabs[p] <> 0 then huffman.WriteBit(psgn[p]);
              Inc(p);
            end;
          end;

          // --- COEFFICIENTS FINISHED: UPDATE CONTEXT ---
          if p < 578 then FillChar(pabs[p], 578 - p, 0);
          if (not j_coding) or (ch = 0) then
          begin
            // channel 0 context
            for i := 578 - 1 downto 0 do
            begin
              ctx_h_abs[i] := (2 * pabs[i] + pabs[i - 1] + pabs[i + 1] +
                               3 * ctx_h_abs[i] + 3) div 7;
              if pabs[i] > 0 then
              begin
                ctx_h_sgn[i] := ((ctx_h_sgn[i] shl 1) or (psgn[i] and $1)) and $F;
                if pabs[i] = 15 then
                  ctx_h_len[i] := (2 * plen[i] + ctx_h_len[i] + 2) div 3
                else
                  ctx_h_len[i] := ctx_h_len[i] shr 1;
              end
              else
              begin
                ctx_h_sgn[i] := (ctx_h_sgn[i] shl 1) and $F;
                ctx_h_len[i] := ctx_h_len[i] shr 1;
              end;
            end;

            if j_coding then
            begin
              // channel 1 context
              if sbl = 0 then
              begin
                ctx_h_abs := @absl_ctx_h[1][1];
                ctx_h_sgn := @sgnl_ctx_h[1][1];
                ctx_h_len := @lenl_ctx_h[1][1];
              end
              else
              begin
                ctx_h_abs := @abss_ctx_h[1][1];
                ctx_h_sgn := @sgns_ctx_h[1][1];
                ctx_h_len := @lens_ctx_h[1][1];
              end;
              if p < 578 then
              begin
                FillChar(ctx_h_abs[p], 578 - p, 0);
                FillChar(ctx_h_sgn[p], 578 - p, 2);
                FillChar(ctx_h_len[p], 578 - p, 0);
              end;
              for i := p - 1 downto 0 do
              begin
                ctx_h_abs[i] := pabs[i];
                if pabs[i] > 0 then
                begin
                  ctx_h_sgn[i] := psgn[i];
                  if pabs[i] = 15 then ctx_h_len[i] := plen[i]
                                  else ctx_h_len[i] := 0;
                end
                else
                begin
                  ctx_h_sgn[i] := 2;
                  ctx_h_len[i] := 0;
                end;
              end;
            end;
          end;

          // ---> RECONSTRUCTION INFORMATION: STUFFING BITS <---
          n := 0;
          c := STUFFING_STEP;
          while c = STUFFING_STEP do
          begin
            // find out # of stuffing bits
            mod_nst.ShiftContext(ctx_nst);
            c := DecodeAri(dec, mod_nst);
            ctx_nst := c;
            n := n + c;
          end;
          while n > 0 do
          begin
            mod_bst.ShiftContext(ctx_bst);
            c := DecodeAri(dec, mod_bst);
            huffman.WriteBit(c);
            ctx_bst := ((ctx_bst shl 1) or c) and $F;
            n := n - 1;
          end;

          // ---> GRANULE FINISHED! <---
          granule.main_data_bit := huffman.GetCount;
          bitp := bitp + granule.main_data_bit;
        end;

      // --- STORE FRAME MAIN DATA SIZES ---
      frame.main_bits := bitp;
      frame.main_size := (bitp + 7) div 8;

      // ---> DECODE BITRATE <---
      if ctx.i_bitrate = -1 then
      begin
        mod_btr.ShiftContext(mp3_bitrate_pred(ctx.i_samplerate, frame.main_size));
        frame.bits := DecodeAri(dec, mod_btr);
      end;
      // calculate size of frame (MPEG-1 via table, MPEG-2/2.5 via formula)
      frame.frame_size := mp3_frame_bytes(ctx.i_mpeg, ctx.i_samplerate, frame.bits, frame.padding);

      // ---> RECONSTRUCTION INFORMATION: AUX DATA AND PADDING <---
      if ctx.i_bit_res <> 0 then
      begin
        // preliminary next frame bit reservoir size
        bitres := frame.frame_size - frame.fixed_size + frame.bit_reservoir -
                  frame.main_size;
        if frame <> ctx.lastframe then
        begin
          if bitres < 511 then n := 0 else n := bitres - 511;
          c := AUX_DATA_STEP;
          while c = AUX_DATA_STEP do
          begin
            // byte size of aux data
            mod_aux.ShiftContext(ctx_aux);
            c := DecodeAri(dec, mod_aux);
            ctx_aux := c;
            n := n + c;
          end;
          frame.aux_size := n;
        end
        else
          frame.aux_size := bitres;
        // finalize size of bit reservoir
        bitres := bitres - frame.aux_size;
      end
      else
      begin
        bitres := 0;
        frame.aux_size := frame.frame_size - frame.fixed_size +
                          frame.bit_reservoir - frame.main_size;
      end;

      // # of padding and aux data bits
      n := ((frame.main_size + frame.aux_size) * 8) - bitp;
      if (n < 0) or (n > (PNA_BUF_SIZE - 1) * 8) then
      begin
        ctx.ErrorMessage := Format('bad padding/aux size (%d bits, in frame #%d)',
          [n, frame.n]);
        ctx.ErrorLevel := 2;
        Exit;
      end;

      // check if data can be predicted 100%
      if DecodeAri(dec, mod_pap) = 1 then
      begin
        // prediction matches !
        pna_c := pmp_predict_lame_anc(ctx, n, nil);
        while n >= 8 do
        begin
          huffman.WriteBits(pna_c^, 8);
          Inc(pna_c);
          n := n - 8;
        end;
        if n > 0 then huffman.WriteBits(pna_c^ shr (8 - n), n);
      end
      else
      begin
        // prediction doesn't match (d'oh!)
        pna_c := @pad_and_aux[0];
        pna_c^ := 0;
        ctx_pad := $FF;
        for i := 1 to n do
        begin
          mod_pad.ShiftContext(ctx_pad);
          c := DecodeAri(dec, mod_pad);
          huffman.WriteBit(c);
          ctx_pad := ((ctx_pad shl 1) or c) and $FF;
          pna_c^ := Byte((pna_c^ shl 1) or c);
          if (i mod 8) = 0 then
          begin
            Inc(pna_c);
            pna_c^ := 0;
          end;
        end;
        if pmp_predict_lame_anc(ctx, n, @pad_and_aux[0]) = nil then
        begin
          ctx.ErrorMessage := 'ancilary prediction error, please report';
          ctx.ErrorLevel := 2;
          Exit;
        end;
      end;

      // ---> FRAME FINISHED! <----
      frame := frame.next;
      bitp := 0;
    end;

    // ---> AFTER ENCODING: GRAB POINTER AND CLEAN UP <---
    ctx.main_data := huffman.GetPtr;
    ctx.main_data_size := huffman.GetPos;

    // --- CALCULATE MP3 FILE SIZE ---
    ctx.mp3filesize := ctx.data_before_size + ctx.data_after_size + ctx.main_data_size +
                   (ctx.g_nframes * ctx.lastframe.fixed_size);

    Result := True;

  finally
    huffman.Free;
    mod_svb.Free;
    mod_bvf.Free;
    mod_nst.Free;
    mod_bst.Free;
    mod_pad.Free;
    mod_pap.Free;
    mod_aux.Free;
    mod_btr.Free;
    mod_res.Free;
    for ch := 0 to 1 do
    begin
      for sl := 0 to 4 do
        for g := 0 to 9 do
          mod_scf[ch][sl][g].Free;
      for flags := 0 to 7 do
      begin
        for i := 0 to High(ABV_UNIQUE) do
          mod_abv[ch][flags][ABV_UNIQUE[i]].Free;
        mod_asv[ch][flags][0].Free;
        mod_asv[ch][flags][1].Free;
        mod_sgn[ch][flags].Free;
      end;
      for i := 0 to 13 do
        mod_len[ch][i].Free;
    end;
  end;
end;

end.
