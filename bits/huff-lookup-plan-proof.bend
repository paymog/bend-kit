import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-assign-proof.bend as Assign
import ./huff-assignment-frame-proof.bend as Frame
import ./huff-assignment-live-proof.bend as Live
import ./huff-block-slots-proof.bend as Block
import ./huff-build-proof.bend as Build
import ./huff-canonical-entry-proof.bend as E
import ./huff-cursors-proof.bend as C
import ./huff-long-index-proof.bend as Long
import ./huff-long-lookup-proof.bend as Secondary
import ./huff-long-path-proof.bend as Path
import ./huff-look-proof.bend as Look
import ./huff-plan-membership-proof.bend as M
import ./huff-plan-reserve-proof.bend as Plan
import ./huff-prefix-state-proof.bend as Trace
import ./huff-program-proof.bend as Program
import ./huff-protected-root-fold-proof.bend as Valid
import ./huff-protected-root-plan-proof.bend as Protected
import ./huff-reservation-catalog-proof.bend as Catalog
import ./huff-reserve-account-proof.bend as Account
import ./huff-reserve-frame-proof.bend as RF
import ./huff-reserve-proof.bend as R
import ./huff-secondary-slot-proof.bend as Slot
import ./huff-selected-entry-proof.bend as Select
import ./huff-short-index-proof.bend as Short
import ./huff-short-lookup-proof.bend as Primary
import ./huff-table-limits-proof.bend as Limits
import ./huff-table-replay-proof.bend as Tables

def root(+t: Assign.Tables) -> A.Tree:
  Frame.table(False{}, t)

def sub(+t: Assign.Tables) -> A.Tree:
  Frame.table(True{}, t)

def read(+msb: Bool, +max: U32, +w: U32, t: Assign.Tables) -> U32:
  Assign.Tables{tree, subs} = t
  Look.entry(msb, max, w, tree, subs)

def read_tuple(+msb: Bool, +max: U32, +w: U32, +t: Assign.Tables) -> {read(msb, max, w, t) == Look.entry(msb, max, w, root(t), sub(t)) : U32}:
  match t:
    case Assign.Tables{tree, subs}: {==}

def short_result(+msb: Bool, +max: U32, +r: U32, +w: U32, +ts: Assign.Tables, +sym: U32, +len: U32,
    root_eq: {U32.min(max, 9) == r : U32}, fit: N.lt(U32.to_nat(len), 31n),
    exact: {A.get(root(ts), B.field(msb, r, w)) == Assign.pack(sym, len) : U32}) ->
    {read(msb, max, w, ts) == Assign.pack(sym, len) : U32}:
  +t = root(ts)
  +v = Assign.pack(sym, len)
  found : {Look.root(msb, max, w, t) == v : U32} = Equal.trans(U32, Look.root(msb, max, w, t), A.get(t, B.field(msb, r, w)), v,
    Equal.cong(U32, U32, k => A.get(t, B.field(msb, k, w)), U32.min(max, 9), r, root_eq), exact)
  Equal.trans(U32, read(msb, max, w, ts), Look.entry(msb, max, w, t, sub(ts)), v, read_tuple(msb, max, w, ts),
    Select.short(msb, max, w, t, sub(ts), sym, len, found, fit))

def short(+xs: List<&2, B.Code>, +n: A.Tree, +msb: Bool, +r: U32, +sym: U32, +len: U32, +code: U32, +i: Nat, +w: U32, +limit: Nat, +start: Assign.Tables,
    +root_eq: {U32.min(B.lens.max(xs, 0), 9) == r : U32},
    word: {L.pow2(32n) == limit : Nat}, is_short: {U32.is_gt(len, r) == False{} : Bool},
    +rd: N.lt(U32.to_nat(r), 32n), +max32: N.le(U32.to_nat(B.lens.max(xs, 0)), 32n), twice: N.lt(Nat.double(L.pow2(U32.to_nat(r))), limit),
    valid: Valid.Valid<xs, n, limit>, field: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32},
    sh: A.shape(U32.to_nat(r), root(start)), at: M.At(~B.Encoding, C.ordered(xs, n), i, B.Encoding{sym, len, code}),
    cert: E.Entry<xs, len, code, M.count_before(C.ordered(xs, n), i, len)>) ->
    {read(msb, B.lens.max(xs, 0), w, Program.run(C.ordered(xs, n), msb, r, B.lens.max(xs, 0), start)) == Assign.pack(sym, len) : U32}:
  E.Canonical{nz, below, width, bucket, ordinal, fits} = cert
  +max = B.lens.max(xs, 0)
  +ts = Program.run(C.ordered(xs, n), msb, r, max, start)
  +p = B.field(msb, r, w)
  exact : {A.get(Frame.table(False{}, ts), p) == Assign.pack(sym, len) : U32} =
    Primary.run(C.ordered(xs, n), i, Nil{}, xs, n, sym, len, code, msb, r, w, limit, start, word, is_short, max32, rd, twice, field, valid, {==}, sh, at)
  short_result(msb, max, r, w, ts, sym, len, root_eq, N.lt_trans(U32.to_nat(len), 17n, 31n, width, {==}), exact)

def long_result(+msb: Bool, +max: U32, +w: U32, +ts: Assign.Tables, +sym: U32, +len: U32, +e: U32, +used: U32, +width: Nat, +d: Nat, +limit: Nat,
    root_hit: {Look.root(msb, max, w, root(ts)) == e : U32}, sub_hit: {A.get(sub(ts), Slot.slot(msb, 9, max, w, e)) == Assign.pack(sym, len) : U32},
    alloc: Block.Live<e, used, width, d, limit>) -> {read(msb, max, w, ts) == Assign.pack(sym, len) : U32}:
  Block.Live{rank, base, ptr, rank_at, actual, depth_fit, block} = alloc
  %Equal.sym(U32, read(msb, max, w, ts), Look.entry(msb, max, w, root(ts), sub(ts)), read_tuple(msb, max, w, ts)) : {_ == Assign.pack(sym, len) : U32}
  Select.long(msb, max, w, root(ts), sub(ts), sym, len, e, base, root_hit, ptr, sub_hit)

def long(+xs: List<&2, B.Code>, +n: A.Tree, +msb: Bool, +sym: U32, +len: U32, +code: U32, +i: Nat, +w: U32, +limit: Nat, +cap: Nat, +fuel_cap: Nat,
    +valid: Valid.Valid<xs, n, limit>, +dims: Catalog.Geometry<9, B.lens.max(xs, 0), limit, cap, fuel_cap>,
    root_eq: {U32.min(B.lens.max(xs, 0), 9) == 9 : U32}, +active: {U32.is_gt(len, 9) == True{} : Bool},
    +field: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32},
    positions: M.At(~B.Encoding, C.ordered(xs, n), i, B.Encoding{sym, len, code}) & M.At(~B.Encoding, C.ordered(xs, n), i, B.Encoding{sym, len, code}),
    +cert: E.Entry<xs, len, code, M.count_before(C.ordered(xs, n), i, len)>) ->
    {read(msb, B.lens.max(xs, 0), w, Program.run(C.ordered(xs, n), msb, 9, B.lens.max(xs, 0), Live.initial(Path.reserve(xs, n, msb, 9)))) == Assign.pack(sym, len) : U32}:
  Catalog.Budgets{+word, ptr, fuel, hd, wide, root_le, width_eq, positive, exact, slots, address, pointer, twice, horizon} = dims
  (lookup, allocation) = positions
  E.Canonical{nz, le, len_fit, bucket, ordinal, fits} = cert
  +max = B.lens.max(xs, 0)
  +es = C.ordered(xs, n)
  +r = Path.reserve(xs, n, msb, 9)
  +start = Live.initial(r)
  +ts = Program.run(es, msb, 9, max, start)
  +key = B.prefix(msb, 9, len, code)
  +rank = M.count_before(es, i, len)
  +e = Path.word_at(xs, n, msb, 9, len, code)
  +longer = Plan.length_long(9, len, active)
  +hq = Live.key_fit(xs, msb, 9, len, code, rank, active, cert)
  +prefix = Long.root_slot(msb, w, 9, len, code, N.le_of_lt(9n, U32.to_nat(len), longer), N.le_of_lt(U32.to_nat(len), 32n, N.lt_trans(U32.to_nat(len), 17n, 32n, len_fit, {==})), field)
  root_hit : {Look.root(msb, max, w, root(ts)) == e : U32} = (
    %Equal.sym(U32, U32.min(max, 9), 9, root_eq) : {A.get(root(ts), B.field(msb, _, w)) == e : U32}
    %Equal.sym(U32, B.field(msb, 9, w), key, prefix) : {A.get(root(ts), _) == e : U32}
    Protected.stable(xs, n, msb, 9, len, code, rank, limit, start, valid, word, {==}, Limits.double_fit(9n, limit, word, {==}), longer, cert,
      Catalog.shape(es, msb, 9, max, limit, cap, fuel_cap, dims, Plan.all(es, Nil{}, xs, n, limit, msb, 9, valid, {==})), hq))
  long_result(msb, max, w, ts, sym, len, e, Account.used(r), Live.width(9, max), Catalog.depth(r), limit, root_hit,
    Secondary.run(es, i, Nil{}, xs, n, sym, len, code, msb, 9, w, limit, cap, fuel_cap, Trace.Begin{}, dims, active, field, valid, {==}, lookup),
    Live.entry(xs, n, msb, 9, sym, len, code, i, limit, cap, fuel_cap, dims, width_eq, valid, active, hq, allocation))

def large_pick(long_code: Bool, +xs: List<&2, B.Code>, +n: A.Tree, +msb: Bool, +sym: U32, +len: U32, +code: U32, +i: Nat, +w: U32,
    +limit: Nat, +cap: Nat, +fuel_cap: Nat, +valid: Valid.Valid<xs, n, limit>, +dims: Catalog.Geometry<9, B.lens.max(xs, 0), limit, cap, fuel_cap>,
    root_eq: {U32.min(B.lens.max(xs, 0), 9) == 9 : U32}, classified: {U32.is_gt(len, 9) == long_code : Bool},
    field: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}, at: M.At(~B.Encoding, C.ordered(xs, n), i, B.Encoding{sym, len, code}),
    cert: E.Entry<xs, len, code, M.count_before(C.ordered(xs, n), i, len)>) ->
    {read(msb, B.lens.max(xs, 0), w, Program.run(C.ordered(xs, n), msb, 9, B.lens.max(xs, 0), Live.initial(Path.reserve(xs, n, msb, 9)))) == Assign.pack(sym, len) : U32}:
  match long_code:
    case True{}:
      long(xs, n, msb, sym, len, code, i, w, limit, cap, fuel_cap, valid, dims, root_eq, classified, field,
        M.copy(~B.Encoding, C.ordered(xs, n), i, B.Encoding{sym, len, code}, at), cert)
    case False{}:
      Catalog.Budgets{+word, ptr, fuel, hd, wide, root_le, width_eq, positive, exact, slots, address, pointer, twice, horizon} = dims
      +es = C.ordered(xs, n)
      +max = B.lens.max(xs, 0)
      short(xs, n, msb, 9, sym, len, code, i, w, limit, Live.initial(Path.reserve(xs, n, msb, 9)), root_eq, word, classified,
        {==}, N.le_of_lt(U32.to_nat(max), 32n, wide), Limits.double_fit(9n, limit, word, {==}), valid, field,
        Catalog.shape(es, msb, 9, max, limit, cap, fuel_cap, dims, Plan.all(es, Nil{}, xs, n, limit, msb, 9, valid, {==})), at, cert)

def short_from_le(test: Bool, +len: U32, +r: U32, e: {U32.is_gt(len, r) == test : Bool}, le: N.le(U32.to_nat(len), U32.to_nat(r))) -> {test == False{} : Bool}:
  match test:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},
      N.lt_irrefl(U32.to_nat(r))(N.lt_of_lt_of_le(U32.to_nat(r), U32.to_nat(len), U32.to_nat(r), Plan.length_long(r, len, e), le)))

def small_find(+xs: List<&2, B.Code>, +n: A.Tree, +msb: Bool, +sym: U32, +len: U32, +code: U32, +i: Nat, +w: U32, +limit: Nat,
    +word: {L.pow2(32n) == limit : Nat}, +valid: Valid.Valid<xs, n, limit>,
    +root_fit: N.le(U32.to_nat(B.lens.max(xs, 0)), 9n), +field: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32},
    at: M.At(~B.Encoding, C.ordered(xs, n), i, B.Encoding{sym, len, code}), +cert: E.Entry<xs, len, code, M.count_before(C.ordered(xs, n), i, len)>) ->
    {read(msb, B.lens.max(xs, 0), w, Build.tables(True{}, msb, B.lens.max(xs, 0), xs, n)) == Assign.pack(sym, len) : U32}:
  E.Canonical{nz, below, wd, bucket, ord, fits} = cert
  +max = B.lens.max(xs, 0)
  +m = U32.to_nat(max)
  +wide = N.lt_of_le_of_lt(m, 9n, 32n, root_fit, {==})
  +root_eq = Tables.min_small(max, 9, root_fit)
  %Equal.sym(Assign.Tables, Build.tables(True{}, msb, max, xs, n),
    Program.run(C.ordered(xs, n), msb, U32.min(max, 9), max, Tables.planned(True{}, xs, n, msb, U32.min(max, 9), max)), Tables.small(xs, n, msb, max, root_fit)) :
    {read(msb, max, w, _) == Assign.pack(sym, len) : U32}
  %Equal.sym(U32, U32.min(max, 9), max, root_eq) :
    {read(msb, max, w, Program.run(C.ordered(xs, n), msb, _, max, Tables.planned(True{}, xs, n, msb, _, max))) == Assign.pack(sym, len) : U32}
  short(xs, n, msb, max, sym, len, code, i, w, limit, Tables.planned(True{}, xs, n, msb, max, max), root_eq, word, short_from_le(U32.is_gt(len, max), len, max, {==}, below),
    wide, N.le_of_lt(m, 32n, wide), Limits.double_fit(m, limit, word, N.le_trans(m, 9n, 16n, root_fit, {==})), valid, field, A.zeros_shape(m), at, cert)

def observed(+msb: Bool, +max: U32, +w: U32, +sym: U32, +len: U32, +native: Assign.Tables, +modeled: Assign.Tables,
    bridge: {native == modeled : Assign.Tables}, hit: {read(msb, max, w, modeled) == Assign.pack(sym, len) : U32}) ->
    {read(msb, max, w, native) == Assign.pack(sym, len) : U32}:
  %Equal.sym(Assign.Tables, native, modeled, bridge) : {read(msb, max, w, _) == Assign.pack(sym, len) : U32}
  hit

def fixed_root(+es: List<&2, B.Encoding>, +xs: List<&2, B.Code>, +n: A.Tree, +msb: Bool, +max: U32, +r: U32, +k: U32,
    equal: {r == k : U32}) ->
    {Program.run(es, msb, r, max, Tables.planned(False{}, xs, n, msb, r, max)) ==
     Program.run(es, msb, k, max, Tables.planned(False{}, xs, n, msb, k, max)) : Assign.Tables}:
  Equal.cong(U32, Assign.Tables, p => Program.run(es, msb, p, max, Tables.planned(False{}, xs, n, msb, p, max)), r, k, equal)

def large_find(+xs: List<&2, B.Code>, +n: A.Tree, +msb: Bool, +sym: U32, +len: U32, +code: U32, +i: Nat, +w: U32,
    +limit: Nat, +cap: Nat, +fuel_cap: Nat, +valid: Valid.Valid<xs, n, limit>, dims: Catalog.Geometry<9, B.lens.max(xs, 0), limit, cap, fuel_cap>,
    +root_eq: {U32.min(B.lens.max(xs, 0), 9) == 9 : U32}, field: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32},
    at: M.At(~B.Encoding, C.ordered(xs, n), i, B.Encoding{sym, len, code}), cert: E.Entry<xs, len, code, M.count_before(C.ordered(xs, n), i, len)>) ->
    {read(msb, B.lens.max(xs, 0), w, Build.tables(False{}, msb, B.lens.max(xs, 0), xs, n)) == Assign.pack(sym, len) : U32}:
  +max = B.lens.max(xs, 0)
  +es = C.ordered(xs, n)
  +r = U32.min(max, 9)
  +native = Build.tables(False{}, msb, max, xs, n)
  +before = Program.run(es, msb, r, max, Tables.planned(False{}, xs, n, msb, r, max))
  +after = Program.run(es, msb, 9, max, Tables.planned(False{}, xs, n, msb, 9, max))
  observed(msb, max, w, sym, len, native, after,
    Equal.trans(Assign.Tables, native, before, after, Tables.large(xs, n, msb, max, limit, valid), fixed_root(es, xs, n, msb, max, r, 9, root_eq)),
    large_pick(U32.is_gt(len, 9), xs, n, msb, sym, len, code, i, w, limit, cap, fuel_cap, valid, dims, root_eq, {==}, field, at, cert))

def find(small: Bool, +xs: List<&2, B.Code>, +n: A.Tree, +msb: Bool, +sym: U32, +len: U32, +code: U32, +i: Nat, +w: U32, +limit: Nat, +cap: Nat, +fuel_cap: Nat,
    +ptr: {L.pow2(U32.to_nat(27)) == cap : Nat}, +fuel: {L.pow2(16n) == fuel_cap : Nat}, +valid: Valid.Valid<xs, n, limit>,
    test: {U32.is_le(B.lens.max(xs, 0), 9) == small : Bool}, +field: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32},
    at: M.At(~B.Encoding, C.ordered(xs, n), i, B.Encoding{sym, len, code}), cert: E.Entry<xs, len, code, M.count_before(C.ordered(xs, n), i, len)>) ->
    {read(msb, B.lens.max(xs, 0), w, Build.tables(small, msb, B.lens.max(xs, 0), xs, n)) == Assign.pack(sym, len) : U32}:
  match small:
    case True{}:
      Valid.Accepted{word, fit, lengths, ready} = valid
      +max = B.lens.max(xs, 0)
      small_find(xs, n, msb, sym, len, code, i, w, limit, word, valid, (%L.u32_is_le_nat(max, 9) : {_ == True{} : Bool}; test), field, at, cert)
    case False{}:
      Valid.Accepted{word, fit, lengths, ready} = valid
      +max = B.lens.max(xs, 0)
      +m = U32.to_nat(max)
      +big : N.lt(9n, m) = N.lt_of_not_le(m, 9n, (%L.u32_is_le_nat(max, 9) : {_ == False{} : Bool}; test))
      large_find(xs, n, msb, sym, len, code, i, w, limit, cap, fuel_cap, valid,
        Catalog.geometry(9, max, limit, cap, fuel_cap, word, ptr, fuel, N.le_of_lt(9n, m, big), E.max_fits(xs, lengths)),
        Tables.min_large(max, 9, big), field, at, cert)
