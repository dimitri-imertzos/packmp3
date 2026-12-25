unit AriCoder;

{ ======================================================================
  Pure Delphi port of aricoder.h / aricoder.cpp from packMP3.

  Arithmetic coder + two PPM-style statistical models:
    TAriCoder - the range/arithmetic coder itself (bit I/O over TIOStream)
    TModelS   - universal multi-symbol model with escape symbols, PPM
                exclusion, and a Fenwick-tree (BIT) fast path
    TModelB   - binary (0/1) model

  Faithful translation of the C++ structure. Key adaptations:
    * table / table_s C structs -> Delphi classes (TTable / TTableS).
      Because Delphi classes are references, the trie links (links[],
      lesser) translate directly to object references.
    * malloc/calloc buffers -> dynamic arrays (zero-initialised, matching
      calloc). "counts == NULL" becomes "Length(counts) = 0".
    * The C trick `contexts = storage + 1` with contexts[-1] as the null
      table is reproduced with a Ctx() accessor that indexes storage[i+1],
      so order -1 (null table) maps to storage[0].
    * unsigned int arithmetic -> Cardinal (UInt32) to preserve the coder's
      exact overflow / shift behaviour.

  ERROR_EXIT in the original called exit(0). Here it sets Error and raises
  an exception, which is safer and catchable.

  Target: Delphi 10.x / 11 / 12.
  ====================================================================== }

interface

uses
  {$IFDEF FPC}
  SysUtils,
  {$ELSE}
  System.SysUtils,
  {$ENDIF}
  BitOps;

const
  CODER_USE_BITS = 31;                       // must never be above 31
  CODER_LIMIT100 = Cardinal(1) shl CODER_USE_BITS;
  CODER_LIMIT025 = (CODER_LIMIT100 div 4) * 1;
  CODER_LIMIT050 = (CODER_LIMIT100 div 4) * 2;
  CODER_LIMIT075 = (CODER_LIMIT100 div 4) * 3;
  CODER_MAXSCALE = CODER_LIMIT025 - 1;
  ESCAPE_SYMBOL  = CODER_LIMIT025;

type
  { symbol struct used in arithmetic coding }
  TSymbol = record
    low_count: Cardinal;
    high_count: Cardinal;
    scale: Cardinal;
  end;
  PSymbol = ^TSymbol;

  { table struct for the binary model_b }
  TTable = class
    counts: array of Word;        // empty = "NULL"
    links: array of TTable;       // empty = "NULL"
    lesser: TTable;
    scale: Cardinal;
  end;

  { table_s struct for the universal model_s }
  TTableS = class
    counts: array of Word;
    links: array of TTableS;
    lesser: TTableS;
    max_count: Word;
    max_symbol: Word;
    // Fenwick tree (BIT) mirror of counts[], 1-indexed, size max_symbol+1
    bit: array of Cardinal;
    bit_total: Cardinal;
    active_symbols: array of Integer;
    distinct_used: Integer;
  end;

  EAriCoder = class(Exception);

  { --------------------------------------------------------------------
    arithmetic coder over a TIOStream
    -------------------------------------------------------------------- }
  TAriCoder = class
  private
    // i/o
    FStream: TIOStream;
    FMode: Integer;              // MODE_READ (decode) / MODE_WRITE (encode)
    FBByte: Byte;
    FCBit: Byte;
    // coding state
    FCode: Cardinal;
    FLow: Cardinal;
    FHigh: Cardinal;
    FStep: Cardinal;
    FNrBits: Cardinal;
    FByteBuf: TBytes;            // reusable 1-byte scratch for stream I/O

    procedure WriteBit(Bit: Byte);
    function ReadBit: Byte;
  public
    constructor Create(AStream: TIOStream; AIOMode: Integer);
    destructor Destroy; override;
    procedure Encode(const s: TSymbol);
    function DecodeCount(const s: TSymbol): Cardinal;
    procedure Decode(const s: TSymbol);
  end;

  { --------------------------------------------------------------------
    universal statistical model (model_s)
    -------------------------------------------------------------------- }
  TModelS = class
  private
    FTotals: array of Cardinal;      // size max_symbol + 2
    FScoreboard: array of Byte;      // size max_symbol
    FSb0Count: Integer;
    FStorage: array of TTableS;      // real backing array; contexts = storage+1
    FMaxSymbol: Integer;
    FMaxContext: Integer;
    FCurrentOrder: Integer;
    FMaxOrder: Integer;
    FMaxCount: Integer;

    // contexts[i] == FStorage[i+1]; contexts[-1] == FStorage[0]
    function Ctx(i: Integer): TTableS; inline;
    procedure SetCtx(i: Integer; T: TTableS); inline;

    procedure TotalizeTable(context: TTableS);
    procedure RescaleTable(context: TTableS; scale_factor: Integer);
    procedure RecursiveFlush(context: TTableS; scale_factor: Integer);
    procedure RecursiveCleanup(context: TTableS);

    procedure EnsureContextReady(context: TTableS);
    procedure BitAdd(context: TTableS; i, delta: Integer);
    function BitPrefix(context: TTableS; i: Integer): Cardinal;
    function BitFindKth(context: TTableS; target: Cardinal;
      out out_prefix: Cardinal): Integer;
    procedure BitRebuild(context: TTableS);
    function FastpathScale(context: TTableS): Cardinal;
    procedure LazyPopulateScoreboard(context: TTableS);
  public
    Error: Boolean;

    constructor Create(max_s, max_c, max_o, c_lim: Integer);
    destructor Destroy; override;

    procedure UpdateModel(symbol: Integer);
    procedure ShiftContext(c: Integer);
    procedure FlushModel(scale_factor: Integer);
    procedure ExcludeSymbols(rule: AnsiChar; c: Integer);

    function ConvertIntToSymbol(c: Integer; var s: TSymbol): Integer;
    procedure GetSymbolScale(var s: TSymbol);
    function ConvertSymbolToInt(count: Integer; var s: TSymbol): Integer;
  end;

  { --------------------------------------------------------------------
    binary statistical model (model_b)
    -------------------------------------------------------------------- }
  TModelB = class
  private
    FStorage: array of TTable;
    FMaxContext: Integer;
    FMaxOrder: Integer;
    FMaxCount: Integer;

    function Ctx(i: Integer): TTable; inline;
    procedure SetCtx(i: Integer; T: TTable); inline;

    procedure CheckCounts(context: TTable);
    procedure RescaleTable(context: TTable; scale_factor: Integer);
    procedure RecursiveFlush(context: TTable; scale_factor: Integer);
    procedure RecursiveCleanup(context: TTable);
  public
    Error: Boolean;

    constructor Create(max_c, max_o, c_lim: Integer);
    destructor Destroy; override;

    procedure UpdateModel(symbol: Integer);
    procedure ShiftContext(c: Integer);
    procedure FlushModel(scale_factor: Integer);

    function ConvertIntToSymbol(c: Integer; var s: TSymbol): Integer;
    procedure GetSymbolScale(var s: TSymbol);
    function ConvertSymbolToInt(count: Integer; var s: TSymbol): Integer;
  end;

{ ---- generic encode/decode helpers (were free inline funcs) ---- }
procedure ShiftModel(model: TModelS; ctx1, ctx2: Integer); overload;
procedure ShiftModel(model: TModelS; ctx1, ctx2, ctx3: Integer); overload;
procedure ShiftModel(model: TModelB; ctx1, ctx2: Integer); overload;
procedure ShiftModel(model: TModelB; ctx1, ctx2, ctx3: Integer); overload;

procedure EncodeAri(encoder: TAriCoder; model: TModelS; c: Integer); overload;
function DecodeAri(decoder: TAriCoder; model: TModelS): Integer; overload;
procedure EncodeAri(encoder: TAriCoder; model: TModelB; c: Integer); overload;
function DecodeAri(decoder: TAriCoder; model: TModelB): Integer; overload;

implementation

procedure ErrorExit(var AErrorFlag: Boolean);
begin
  AErrorFlag := True;
  raise EAriCoder.Create('aricoder: allocation / fatal error');
end;

{ ============================ TAriCoder ============================== }

constructor TAriCoder.Create(AStream: TIOStream; AIOMode: Integer);
var
  i: Integer;
begin
  inherited Create;
  FCode := 0;
  FLow := 0;
  FHigh := CODER_LIMIT100 - 1;
  FStep := 0;
  FBByte := 0;
  FCBit := 0;
  FNrBits := 0;
  FStream := AStream;
  FMode := AIOMode;
  SetLength(FByteBuf, 1);

  if FMode = MODE_READ then
    // fill code buffer before decoding
    for i := 0 to CODER_USE_BITS - 1 do
      FCode := (FCode shl 1) or ReadBit;
end;

destructor TAriCoder.Destroy;
begin
  if FMode = MODE_WRITE then
  begin
    // finalise the range; two possible cases (see original comments)
    if FLow < CODER_LIMIT025 then
    begin
      WriteBit(0);
      WriteBit(1);
      while FNrBits > 0 do
      begin
        WriteBit(1);
        Dec(FNrBits);
      end;
    end
    else
      WriteBit(1);
    // pad code with zeroes to byte boundary
    while FCBit > 0 do
      WriteBit(0);
  end;
  inherited Destroy;
end;

procedure TAriCoder.Encode(const s: TSymbol);
begin
  // update steps, low count, high count
  FStep := ((FHigh - FLow) + 1) div s.scale;
  FHigh := FLow + (FStep * s.high_count) - 1;
  FLow := FLow + (FStep * s.low_count);

  // e3 scaling (shift out settled top bit)
  while (FLow >= CODER_LIMIT050) or (FHigh < CODER_LIMIT050) do
  begin
    if FHigh < CODER_LIMIT050 then
    begin
      WriteBit(0);
      while FNrBits > 0 do
      begin
        WriteBit(1);
        Dec(FNrBits);
      end;
    end
    else
    begin
      WriteBit(1);
      FLow := FLow and (CODER_LIMIT050 - 1);
      FHigh := FHigh and (CODER_LIMIT050 - 1);
      while FNrBits > 0 do
      begin
        WriteBit(0);
        Dec(FNrBits);
      end;
    end;
    FLow := FLow shl 1;
    FHigh := FHigh shl 1;
    Inc(FHigh);
  end;

  // e3 underflow scaling
  while (FLow >= CODER_LIMIT025) and (FHigh < CODER_LIMIT075) do
  begin
    Inc(FNrBits);
    FLow := FLow and (CODER_LIMIT025 - 1);
    FHigh := FHigh xor (CODER_LIMIT025 + CODER_LIMIT050);
    FLow := FLow shl 1;
    FHigh := FHigh shl 1;
    Inc(FHigh);
  end;
end;

function TAriCoder.DecodeCount(const s: TSymbol): Cardinal;
begin
  FStep := ((FHigh - FLow) + 1) div s.scale;
  Result := (FCode - FLow) div FStep;
end;

procedure TAriCoder.Decode(const s: TSymbol);
begin
  // steps already updated by DecodeCount
  FHigh := FLow + (FStep * s.high_count) - 1;
  FLow := FLow + (FStep * s.low_count);

  while (FLow >= CODER_LIMIT050) or (FHigh < CODER_LIMIT050) do
  begin
    if FLow >= CODER_LIMIT050 then
    begin
      FLow := FLow and (CODER_LIMIT050 - 1);
      FHigh := FHigh and (CODER_LIMIT050 - 1);
      FCode := FCode and (CODER_LIMIT050 - 1);
    end;
    FLow := FLow shl 1;
    FHigh := FHigh shl 1;
    Inc(FHigh);
    FCode := FCode shl 1;
    FCode := FCode or ReadBit;
    FNrBits := 0;
  end;

  while (FLow >= CODER_LIMIT025) and (FHigh < CODER_LIMIT075) do
  begin
    Inc(FNrBits);
    FLow := FLow and (CODER_LIMIT025 - 1);
    FHigh := FHigh xor (CODER_LIMIT025 + CODER_LIMIT050);
    FCode := FCode - CODER_LIMIT025;
    FLow := FLow shl 1;
    FHigh := FHigh shl 1;
    Inc(FHigh);
    FCode := FCode shl 1;
    FCode := FCode or ReadBit;
  end;
end;

procedure TAriCoder.WriteBit(Bit: Byte);
begin
  FBByte := (FBByte shl 1) or Bit;
  Inc(FCBit);
  if FCBit = 8 then
  begin
    FByteBuf[0] := FBByte;
    FStream.Write(FByteBuf, 1, 1);
    FCBit := 0;
  end;
end;

function TAriCoder.ReadBit: Byte;
begin
  if FCBit = 0 then
  begin
    if FStream.Read(FByteBuf, 1, 1) = 0 then
      FBByte := 0
    else
      FBByte := FByteBuf[0];
    FCBit := 8;
  end;
  Dec(FCBit);
  Result := Byte(BITN(FBByte, FCBit));
end;

{ ============================= TModelS =============================== }

function TModelS.Ctx(i: Integer): TTableS;
begin
  Result := FStorage[i + 1];
end;

procedure TModelS.SetCtx(i: Integer; T: TTableS);
begin
  FStorage[i + 1] := T;
end;

constructor TModelS.Create(max_s, max_c, max_o, c_lim: Integer);
var
  null_table, start_table, t: TTableS;
  i: Integer;
begin
  inherited Create;
  Error := False;

  FMaxSymbol := max_s;
  FMaxContext := max_c;
  FMaxOrder := max_o;
  FMaxCount := c_lim;

  SetLength(FTotals, FMaxSymbol + 2);
  SetLength(FScoreboard, FMaxSymbol);
  FSb0Count := FMaxSymbol;
  FCurrentOrder := FMaxOrder;

  // storage holds orders -1 .. max_order+1  => size max_order+3
  SetLength(FStorage, FMaxOrder + 3);

  // null table (order -1)
  null_table := TTableS.Create;
  SetLength(null_table.counts, FMaxSymbol);
  for i := 0 to FMaxSymbol - 1 do
    null_table.counts[i] := 1;
  null_table.max_count := 1;
  null_table.max_symbol := FMaxSymbol;
  SetLength(null_table.bit, FMaxSymbol + 1);
  SetLength(null_table.active_symbols, FMaxSymbol);
  BitRebuild(null_table);

  // start table (order 0)
  start_table := TTableS.Create;
  SetLength(start_table.links, FMaxContext);
  start_table.max_count := 0;
  start_table.max_symbol := 0;

  // link start<->null
  start_table.lesser := null_table;
  SetLength(null_table.links, FMaxContext);
  for i := 0 to FMaxContext - 1 do
    null_table.links[i] := start_table;

  SetCtx(-1, null_table);
  SetCtx(0, start_table);

  // build initial 'normal' tables, orders 1..max_order
  for i := 1 to FMaxOrder do
  begin
    t := TTableS.Create;
    t.max_count := 0;
    t.max_symbol := 0;
    t.lesser := Ctx(i - 1);
    if i < FMaxOrder then
      SetLength(t.links, FMaxContext)
    else
      t.links := nil;
    SetCtx(i, t);
    // link parent -> this
    if Length(Ctx(i - 1).links) = 0 then
      SetLength(Ctx(i - 1).links, FMaxContext);
    Ctx(i - 1).links[0] := t;
  end;
end;

destructor TModelS.Destroy;
begin
  if Length(FStorage) > 0 then
  begin
    // recursively free the 'normal' tables from start table
    if Ctx(0) <> nil then
      RecursiveCleanup(Ctx(0));
    // free the null table (it was not reached by RecursiveCleanup)
    if Ctx(-1) <> nil then
      Ctx(-1).Free;
  end;
  inherited Destroy;
end;

procedure TModelS.UpdateModel(symbol: Integer);
var
  context: TTableS;
  local_order: Integer;
  was_zero: Boolean;
  cval: Word;
begin
  if symbol >= 0 then
  begin
    if FCurrentOrder < 0 then
      local_order := 0
    else
      local_order := FCurrentOrder;

    while local_order <= FMaxOrder do
    begin
      context := Ctx(local_order);
      was_zero := context.counts[symbol] = 0;
      Inc(context.counts[symbol]);
      cval := context.counts[symbol];
      BitAdd(context, symbol, 1);
      Inc(context.bit_total);
      if was_zero then
      begin
        context.active_symbols[context.distinct_used] := symbol;
        Inc(context.distinct_used);
      end;
      if cval > context.max_count then
        context.max_count := cval;
      if symbol >= context.max_symbol then
        context.max_symbol := symbol + 1;
      if cval >= FMaxCount then
        RescaleTable(context, 1);
      Inc(local_order);
    end;
  end;

  // reset scoreboard and current order
  FCurrentOrder := FMaxOrder;
  if FMaxSymbol > 0 then
    FillChar(FScoreboard[0], FMaxSymbol, 0);
  FSb0Count := FMaxSymbol;
end;

procedure TModelS.ShiftContext(c: Integer);
var
  context: TTableS;
  i: Integer;
begin
  if (FMaxOrder < 1) or (c < 0) then Exit;

  for i := FMaxOrder downto 1 do
  begin
    context := Ctx(i - 1).links[c];
    if context = nil then
    begin
      context := TTableS.Create;
      context.counts := nil;
      context.max_count := 0;
      context.max_symbol := 0;
      context.lesser := Ctx(i - 2).links[c];
      if i = FMaxOrder then
        context.links := nil
      else
      begin
        SetLength(context.links, FMaxContext);
        Ctx(i + 1).lesser := context;
      end;
      Ctx(i - 1).links[c] := context;
    end;
    SetCtx(i, context);
  end;
end;

procedure TModelS.FlushModel(scale_factor: Integer);
begin
  RecursiveFlush(Ctx(0), scale_factor);
end;

procedure TModelS.ExcludeSymbols(rule: AnsiChar; c: Integer);
begin
  case rule of
    'a':
      begin
        Inc(c);
        while c < FMaxSymbol do
        begin
          if FScoreboard[c] = 0 then
          begin
            FScoreboard[c] := 1;
            Dec(FSb0Count);
          end;
          Inc(c);
        end;
      end;
    'b':
      begin
        Dec(c);
        while c >= 0 do
        begin
          if FScoreboard[c] = 0 then
          begin
            FScoreboard[c] := 1;
            Dec(FSb0Count);
          end;
          Dec(c);
        end;
      end;
    'e':
      if FScoreboard[c] = 0 then
      begin
        FScoreboard[c] := 1;
        Dec(FSb0Count);
      end;
  end;
end;

function TModelS.ConvertIntToSymbol(c: Integer; var s: TSymbol): Integer;
var
  context: TTableS;
  prefix_c, prefix_c1: Cardinal;
begin
  context := Ctx(FCurrentOrder);
  EnsureContextReady(context);

  // fast path: no exclusion active yet
  if FSb0Count = FMaxSymbol then
  begin
    s.scale := FastpathScale(context);
    if (c >= 0) and (context.counts[c] > 0) then
    begin
      prefix_c := BitPrefix(context, c);
      prefix_c1 := prefix_c + context.counts[c];
      s.low_count := context.bit_total - prefix_c1;
      s.high_count := context.bit_total - prefix_c;
      Exit(0);
    end;
    s.low_count := context.bit_total;
    s.high_count := s.scale;
    LazyPopulateScoreboard(context);
    Dec(FCurrentOrder);
    Exit(1);
  end;

  // slow path (exclusion active)
  TotalizeTable(context);
  s.scale := FTotals[0];
  if c >= 0 then
    if context.counts[c] > 0 then
    begin
      s.low_count := FTotals[c + 2];
      s.high_count := FTotals[c + 1];
      Exit(0);
    end;
  s.low_count := FTotals[1];
  s.high_count := FTotals[0];
  Dec(FCurrentOrder);
  Result := 1;
end;

procedure TModelS.GetSymbolScale(var s: TSymbol);
var
  context: TTableS;
begin
  context := Ctx(FCurrentOrder);
  EnsureContextReady(context);
  if FSb0Count = FMaxSymbol then
  begin
    s.scale := FastpathScale(context);
    Exit;
  end;
  TotalizeTable(context);
  s.scale := FTotals[0];
end;

function TModelS.ConvertSymbolToInt(count: Integer; var s: TSymbol): Integer;
var
  c: Integer;
  context: TTableS;
  grand_total, ucount, target, prefix_sym, prefix_sym1: Cardinal;
  sym: Integer;
begin
  // fast path
  if FSb0Count = FMaxSymbol then
  begin
    context := Ctx(FCurrentOrder);
    grand_total := context.bit_total;
    ucount := Cardinal(count);
    if ucount >= grand_total then
    begin
      s.low_count := grand_total;
      s.high_count := s.scale;
      LazyPopulateScoreboard(context);
      Dec(FCurrentOrder);
      Exit(ESCAPE_SYMBOL);
    end;
    target := grand_total - 1 - ucount;
    sym := BitFindKth(context, target, prefix_sym);
    prefix_sym1 := prefix_sym + context.counts[sym];
    s.low_count := grand_total - prefix_sym1;
    s.high_count := grand_total - prefix_sym;
    Exit(sym);
  end;

  // slow path
  c := 1;
  while count < Integer(FTotals[c]) do
    Inc(c);
  s.low_count := FTotals[c];
  s.high_count := FTotals[c - 1];
  if c = 1 then
  begin
    Dec(FCurrentOrder);
    Exit(ESCAPE_SYMBOL);
  end;
  Result := c - 2;
end;

{ ---- Fenwick / fast-path helpers ---- }

procedure TModelS.EnsureContextReady(context: TTableS);
begin
  if Length(context.counts) <> 0 then Exit;
  SetLength(context.counts, FMaxSymbol);
  SetLength(context.bit, FMaxSymbol + 1);
  SetLength(context.active_symbols, FMaxSymbol);
  // dynamic arrays are zero-filled; distinct_used/bit_total already 0
end;

procedure TModelS.BitAdd(context: TTableS; i, delta: Integer);
var
  x: Integer;
begin
  x := i + 1;
  while x <= FMaxSymbol do
  begin
    context.bit[x] := context.bit[x] + Cardinal(delta);
    x := x + (x and (-x));
  end;
end;

function TModelS.BitPrefix(context: TTableS; i: Integer): Cardinal;
var
  x: Integer;
begin
  Result := 0;
  x := i;
  while x > 0 do
  begin
    Result := Result + context.bit[x];
    x := x - (x and (-x));
  end;
end;

function TModelS.BitFindKth(context: TTableS; target: Cardinal;
  out out_prefix: Cardinal): Integer;
var
  remaining: Cardinal;
  pos, logn, pw, next: Integer;
begin
  remaining := target;
  pos := 0;
  logn := 1;
  while (logn shl 1) <= FMaxSymbol do
    logn := logn shl 1;
  pw := logn;
  while pw > 0 do
  begin
    next := pos + pw;
    if (next <= FMaxSymbol) and (context.bit[next] <= remaining) then
    begin
      pos := next;
      remaining := remaining - context.bit[next];
    end;
    pw := pw shr 1;
  end;
  out_prefix := target - remaining;
  Result := pos;
end;

procedure TModelS.BitRebuild(context: TTableS);
var
  i: Integer;
begin
  if Length(context.bit) > 0 then
    FillChar(context.bit[0], (FMaxSymbol + 1) * SizeOf(Cardinal), 0);
  context.bit_total := 0;
  context.distinct_used := 0;
  for i := 0 to FMaxSymbol - 1 do
    if context.counts[i] > 0 then
    begin
      BitAdd(context, i, context.counts[i]);
      context.bit_total := context.bit_total + context.counts[i];
      context.active_symbols[context.distinct_used] := i;
      Inc(context.distinct_used);
    end;
end;

function TModelS.FastpathScale(context: TTableS): Cardinal;
var
  D, sb0_after: Integer;
  esc_prob: Cardinal;
begin
  D := context.distinct_used;
  sb0_after := FMaxSymbol - D;
  if FMaxSymbol = sb0_after then
    esc_prob := 1
  else if sb0_after = 0 then
    esc_prob := 0
  else
  begin
    esc_prob := Cardinal(sb0_after) * Cardinal(D);
    esc_prob := esc_prob div Cardinal(FMaxSymbol * context.max_count);
    Inc(esc_prob);
  end;
  Result := context.bit_total + esc_prob;
end;

procedure TModelS.LazyPopulateScoreboard(context: TTableS);
var
  i, sym: Integer;
begin
  for i := 0 to context.distinct_used - 1 do
  begin
    sym := context.active_symbols[i];
    if FScoreboard[sym] = 0 then
    begin
      FScoreboard[sym] := 1;
      Dec(FSb0Count);
    end;
  end;
end;

procedure TModelS.TotalizeTable(context: TTableS);
var
  local_symb: Integer;
  curr_total, curr_count, esc_prob: Cardinal;
  i: Integer;
begin
  if Length(context.counts) <> 0 then
  begin
    local_symb := FSb0Count;
    i := context.max_symbol - 1;
    FTotals[i + 2] := 0;
    curr_total := 0;

    if local_symb = FMaxSymbol then
    begin
      while i >= 0 do
      begin
        curr_count := context.counts[i];
        if curr_count > 0 then
        begin
          curr_total := curr_total + curr_count;
          FScoreboard[i] := 1;
          Dec(FSb0Count);
        end;
        FTotals[i + 1] := curr_total;
        Dec(i);
      end;
    end
    else
    begin
      while i >= 0 do
      begin
        if FScoreboard[i] = 0 then
        begin
          curr_count := context.counts[i];
          if curr_count > 0 then
          begin
            curr_total := curr_total + curr_count;
            FScoreboard[i] := 1;
            Dec(FSb0Count);
          end;
        end;
        FTotals[i + 1] := curr_total;
        Dec(i);
      end;
    end;

    if local_symb = FSb0Count then
      esc_prob := 1
    else if FSb0Count = 0 then
      esc_prob := 0
    else
    begin
      esc_prob := Cardinal(FSb0Count) * Cardinal(local_symb - FSb0Count);
      esc_prob := esc_prob div Cardinal(local_symb * context.max_count);
      Inc(esc_prob);
    end;
    FTotals[0] := FTotals[1] + esc_prob;
  end
  else
  begin
    SetLength(context.counts, FMaxSymbol);
    FTotals[0] := 1;
    FTotals[1] := 0;
  end;
end;

procedure TModelS.RescaleTable(context: TTableS; scale_factor: Integer);
var
  lst_symbol, i: Integer;
begin
  if Length(context.counts) = 0 then Exit;
  lst_symbol := context.max_symbol;
  for i := 0 to lst_symbol - 1 do
    if context.counts[i] > 0 then
      context.counts[i] := context.counts[i] shr scale_factor;
  context.max_count := context.max_count shr scale_factor;
  for i := lst_symbol - 1 downto 0 do
    if context.counts[i] > 0 then
      Break;
  context.max_symbol := i + 1;
  BitRebuild(context);
end;

procedure TModelS.RecursiveFlush(context: TTableS; scale_factor: Integer);
var
  i: Integer;
begin
  if Length(context.links) <> 0 then
    for i := 0 to FMaxContext - 1 do
      if context.links[i] <> nil then
        RecursiveFlush(context.links[i], scale_factor);
  RescaleTable(context, scale_factor);
end;

procedure TModelS.RecursiveCleanup(context: TTableS);
var
  i: Integer;
begin
  if Length(context.links) <> 0 then
    for i := 0 to FMaxContext - 1 do
      if context.links[i] <> nil then
        RecursiveCleanup(context.links[i]);
  context.Free;
end;

{ ============================= TModelB =============================== }

function TModelB.Ctx(i: Integer): TTable;
begin
  Result := FStorage[i + 1];
end;

procedure TModelB.SetCtx(i: Integer; T: TTable);
begin
  FStorage[i + 1] := T;
end;

constructor TModelB.Create(max_c, max_o, c_lim: Integer);
var
  null_table, start_table, t: TTable;
  i: Integer;
begin
  inherited Create;
  Error := False;
  FMaxContext := max_c;
  FMaxOrder := max_o;
  FMaxCount := c_lim;

  SetLength(FStorage, FMaxOrder + 3);

  null_table := TTable.Create;
  SetLength(null_table.counts, 2);
  null_table.counts[0] := 1;
  null_table.counts[1] := 1;
  null_table.scale := 2;

  start_table := TTable.Create;
  SetLength(start_table.links, FMaxContext);
  start_table.scale := 0;

  start_table.lesser := null_table;
  SetLength(null_table.links, FMaxContext);
  for i := 0 to FMaxContext - 1 do
    null_table.links[i] := start_table;

  SetCtx(-1, null_table);
  SetCtx(0, start_table);

  for i := 1 to FMaxOrder do
  begin
    t := TTable.Create;
    t.scale := 0;
    t.lesser := Ctx(i - 1);
    if i < FMaxOrder then
      SetLength(t.links, FMaxContext)
    else
      t.links := nil;
    SetCtx(i, t);
    if Length(Ctx(i - 1).links) = 0 then
      SetLength(Ctx(i - 1).links, FMaxContext);
    Ctx(i - 1).links[0] := t;
  end;
end;

destructor TModelB.Destroy;
begin
  if Length(FStorage) > 0 then
  begin
    if Ctx(0) <> nil then
      RecursiveCleanup(Ctx(0));
    if Ctx(-1) <> nil then
      Ctx(-1).Free;
  end;
  inherited Destroy;
end;

procedure TModelB.UpdateModel(symbol: Integer);
var
  context: TTable;
begin
  context := Ctx(FMaxOrder);
  if (symbol >= 0) and (FMaxOrder >= 0) then
  begin
    Inc(context.counts[symbol]);
    Inc(context.scale);
    if context.counts[symbol] >= FMaxCount then
      RescaleTable(context, 1);
  end;
end;

procedure TModelB.ShiftContext(c: Integer);
var
  context: TTable;
  i: Integer;
begin
  if (FMaxOrder < 1) or (c < 0) then Exit;
  for i := FMaxOrder downto 1 do
  begin
    context := Ctx(i - 1).links[c];
    if context = nil then
    begin
      context := TTable.Create;
      context.counts := nil;
      context.scale := 0;
      context.lesser := Ctx(i - 2).links[c];
      if i = FMaxOrder then
        context.links := nil
      else
      begin
        SetLength(context.links, FMaxContext);
        Ctx(i + 1).lesser := context;
      end;
      Ctx(i - 1).links[c] := context;
    end;
    SetCtx(i, context);
  end;
end;

procedure TModelB.FlushModel(scale_factor: Integer);
begin
  RecursiveFlush(Ctx(0), scale_factor);
end;

function TModelB.ConvertIntToSymbol(c: Integer; var s: TSymbol): Integer;
var
  context: TTable;
begin
  context := Ctx(FMaxOrder);
  CheckCounts(context);
  s.scale := context.scale;
  if c = 0 then
  begin
    s.low_count := 0;
    s.high_count := context.counts[0];
  end
  else
  begin
    s.low_count := context.counts[0];
    s.high_count := context.scale;
  end;
  Result := 1;
end;

procedure TModelB.GetSymbolScale(var s: TSymbol);
var
  context: TTable;
begin
  context := Ctx(FMaxOrder);
  CheckCounts(context);
  s.scale := context.scale;
end;

function TModelB.ConvertSymbolToInt(count: Integer; var s: TSymbol): Integer;
var
  context: TTable;
  counts0: Word;
begin
  context := Ctx(FMaxOrder);
  counts0 := context.counts[0];
  if count < counts0 then
  begin
    s.low_count := 0;
    s.high_count := counts0;
    Result := 0;
  end
  else
  begin
    s.low_count := counts0;
    s.high_count := s.scale;
    Result := 1;
  end;
end;

procedure TModelB.CheckCounts(context: TTable);
begin
  if Length(context.counts) = 0 then
  begin
    SetLength(context.counts, 2);
    context.counts[0] := 1;
    context.counts[1] := 1;
    context.scale := 2;
  end;
end;

procedure TModelB.RescaleTable(context: TTable; scale_factor: Integer);
begin
  if Length(context.counts) = 0 then Exit;
  context.counts[0] := context.counts[0] shr scale_factor;
  context.counts[1] := context.counts[1] shr scale_factor;
  if context.counts[0] = 0 then context.counts[0] := 1;
  if context.counts[1] = 0 then context.counts[1] := 1;
  context.scale := context.counts[0] + context.counts[1];
end;

procedure TModelB.RecursiveFlush(context: TTable; scale_factor: Integer);
var
  i: Integer;
begin
  if Length(context.links) <> 0 then
    for i := 0 to FMaxContext - 1 do
      if context.links[i] <> nil then
        RecursiveFlush(context.links[i], scale_factor);
  RescaleTable(context, scale_factor);
end;

procedure TModelB.RecursiveCleanup(context: TTable);
var
  i: Integer;
begin
  if Length(context.links) <> 0 then
    for i := 0 to FMaxContext - 1 do
      if context.links[i] <> nil then
        RecursiveCleanup(context.links[i]);
  context.Free;
end;

{ ===================== generic helpers ============================== }

procedure ShiftModel(model: TModelS; ctx1, ctx2: Integer);
begin
  model.ShiftContext(ctx1);
  model.ShiftContext(ctx2);
end;

procedure ShiftModel(model: TModelS; ctx1, ctx2, ctx3: Integer);
begin
  model.ShiftContext(ctx1);
  model.ShiftContext(ctx2);
  model.ShiftContext(ctx3);
end;

procedure ShiftModel(model: TModelB; ctx1, ctx2: Integer);
begin
  model.ShiftContext(ctx1);
  model.ShiftContext(ctx2);
end;

procedure ShiftModel(model: TModelB; ctx1, ctx2, ctx3: Integer);
begin
  model.ShiftContext(ctx1);
  model.ShiftContext(ctx2);
  model.ShiftContext(ctx3);
end;

procedure EncodeAri(encoder: TAriCoder; model: TModelS; c: Integer);
var
  s: TSymbol;
  esc: Integer;
begin
  repeat
    esc := model.ConvertIntToSymbol(c, s);
    encoder.Encode(s);
  until esc = 0;
  model.UpdateModel(c);
end;

function DecodeAri(decoder: TAriCoder; model: TModelS): Integer;
var
  s: TSymbol;
  count: Cardinal;
  c: Integer;
begin
  repeat
    model.GetSymbolScale(s);
    count := decoder.DecodeCount(s);
    c := model.ConvertSymbolToInt(count, s);
    decoder.Decode(s);
  until c <> Integer(ESCAPE_SYMBOL);
  model.UpdateModel(c);
  Result := c;
end;

procedure EncodeAri(encoder: TAriCoder; model: TModelB; c: Integer);
var
  s: TSymbol;
begin
  model.ConvertIntToSymbol(c, s);
  encoder.Encode(s);
  model.UpdateModel(c);
end;

function DecodeAri(decoder: TAriCoder; model: TModelB): Integer;
var
  s: TSymbol;
  count: Cardinal;
  c: Integer;
begin
  model.GetSymbolScale(s);
  count := decoder.DecodeCount(s);
  c := model.ConvertSymbolToInt(count, s);
  decoder.Decode(s);
  model.UpdateModel(c);
  Result := c;
end;

end.
