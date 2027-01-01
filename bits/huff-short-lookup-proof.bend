import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-assign-proof.bend as Assign
import ./huff-assignment-frame-proof.bend as Frame
import ./huff-canonical-entry-proof.bend as Entry
import ./huff-cursors-proof.bend as C
import ./huff-plan-membership-proof.bend as M
import ./huff-plan-reserve-proof.bend as P
import ./huff-program-proof.bend as Program
import ./huff-protected-root-fold-proof.bend as Valid
import ./huff-root-slot-proof.bend as Root
import ./huff-reserve-lookup-proof.bend as Lookup
import ./huff-short-index-proof.bend as Short
import ./huff-short-path-proof.bend as Path

def positioned(+xs: List<&2, B.Code>, +cursor: A.Tree, +before: List<&2, B.Encoding>, +e: B.Encoding, +tail: List<&2, B.Encoding>,
    order: {List.reverse.go(&2, B.Encoding, before, Con{e, tail}) == C.ordered(xs, cursor) : List<&2, B.Encoding>}) ->
    M.At(~B.Encoding, C.ordered(xs, cursor), List.length(&2, B.Encoding, before), e):
  %order : M.At(~B.Encoding, _, List.length(&2, B.Encoding, before), e)
  M.head_after(~B.Encoding, before, e, tail)

def settle(+msb: Bool, +root: U32, +max: U32, +sym: U32, +len: U32, +code: U32, +tail: List<&2, B.Encoding>, +ts: Assign.Tables, +q: U32, +limit: Nat,
    sh: A.shape(U32.to_nat(root), Frame.table(False{}, ts)), +wide: N.lt(U32.to_nat(root), 32n), +in_root: N.lt(U32.to_nat(q), L.pow2(U32.to_nat(root))),
    word: {L.pow2(32n) == limit : Nat},
    hit: Frame.Hit(True{}, Frame.patch(False{}, msb, root, max, B.Encoding{sym, len, code}, Frame.table(False{}, ts)), U32.to_nat(root), q, limit),
    misses: Frame.Path(False{}, msb, root, max, tail, Frame.save(False{}, msb, root, max, B.Encoding{sym, len, code}, ts), U32.to_nat(root), q)) ->
    {A.get(Frame.table(False{}, Program.run(tail, msb, root, max, Frame.save(False{}, msb, root, max, B.Encoding{sym, len, code}, ts))), q) == Assign.pack(sym, len) : U32}:
  +e : B.Encoding = B.Encoding{sym, len, code}
  +t = Frame.table(False{}, ts)
  +d = U32.to_nat(root)
  +next = Frame.save(False{}, msb, root, max, e, ts)
  +val = Assign.pack(sym, len)
  +found = A.get(Frame.table(False{}, Program.run(tail, msb, root, max, next)), q)
  +prior = A.get(Frame.table(False{}, next), q)
  Lookup.carry(d, t, {found == val : U32}, A.shape_copy(d, t, sh),
    a => b => Equal.trans(U32, found, prior, val,
      Frame.keep(False{}, msb, root, max, tail, next, d, q, Frame.save_shape(False{}, False{}, msb, root, max, e, ts, d, a), wide, in_root, misses),
      Frame.install(False{}, False{}, msb, root, max, e, ts, d, q, limit, b, wide, in_root, word, hit)))

def head(+before: List<&2, B.Encoding>, +tail: List<&2, B.Encoding>, +xs: List<&2, B.Code>, +cursor: A.Tree,
    +sym: U32, +len: U32, +code: U32, +msb: Bool, +root: U32, +w: U32, +limit: Nat, +ts: Assign.Tables,
    +word: {L.pow2(32n) == limit : Nat}, +short: {U32.is_gt(len, root) == False{} : Bool},
    +max_fit: N.le(U32.to_nat(B.lens.max(xs, 0)), 32n), +wide: N.lt(U32.to_nat(root), 32n), +twice: N.lt(Nat.double(L.pow2(U32.to_nat(root))), limit),
    +read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}, +accept: Valid.Valid<xs, cursor, limit>,
    +eq: {List.reverse.go(&2, B.Encoding, before, Con{B.Encoding{sym, len, code}, tail}) == C.ordered(xs, cursor) : List<&2, B.Encoding>},
    sh: A.shape(U32.to_nat(root), Frame.table(False{}, ts)),
    +cert: Entry.Entry<xs, len, code, M.count_before(C.ordered(xs, cursor), List.length(&2, B.Encoding, before), len)>) ->
    {A.get(Frame.table(False{}, Program.run(Con{B.Encoding{sym, len, code}, tail}, msb, root, B.lens.max(xs, 0), ts)), B.field(msb, root, w)) == Assign.pack(sym, len) : U32}:
  Entry.Canonical{nz, bound, width, rank, value, code_fit} = cert
  +i = List.length(&2, B.Encoding, before)
  +d = U32.to_nat(root)
  +max = B.lens.max(xs, 0)
  +q = B.field(msb, root, w)
  +e : B.Encoding = B.Encoding{sym, len, code}
  +fits = P.length_short(root, len, short)
  +next = Frame.save(False{}, msb, root, max, e, ts)
  +val = Assign.pack(sym, len)
  +found = A.get(Frame.table(False{}, Program.run(tail, msb, root, max, next)), q)
  +in_root = Short.field_fits(msb, w, root, N.le_of_lt(d, 32n, wide))
  misses : Frame.Path(False{}, msb, root, max, tail, next, d, q) =
    Path.path(tail, Con{e, before}, xs, cursor, i, sym, len, code, msb, root, w, limit, next, N.lt_succ_self(i), positioned(xs, cursor, before, e, tail, eq),
      cert, max_fit, wide, twice, word, read, accept, eq)
  hit : Frame.Hit(True{}, Frame.patch(False{}, msb, root, max, e, Frame.table(False{}, ts)), d, q, limit) =
    Root.hit(msb, root, len, code, sym, w, limit, word, fits, wide,
      N.lt_of_le_of_lt(U32.to_nat(len), d, 32n, fits, wide), Valid.gap_fit(root, len, fits, wide), code_fit, twice, read)
  settled : {found == val : U32} = settle(msb, root, max, sym, len, code, tail, ts, q, limit, sh, wide, in_root, word, hit, misses)
  Equal.trans(U32, A.get(Frame.table(False{}, Program.run(Con{e, tail}, msb, root, max, ts)), q), found, val,
    Equal.cong(Bool, U32, branch => A.get(Frame.table(False{}, Program.run(tail, msb, root, max, Frame.save(branch, msb, root, max, e, ts))), q),
      U32.is_gt(len, root), False{}, short), settled)

def head_equated(+stored: B.Encoding, +rest: List<&2, B.Encoding>, +before: List<&2, B.Encoding>, +xs: List<&2, B.Code>, +cursor: A.Tree,
    +sym: U32, +len: U32, +code: U32, +msb: Bool, +root: U32, +w: U32, +limit: Nat, +ts: Assign.Tables,
    +word: {L.pow2(32n) == limit : Nat}, +short: {U32.is_gt(len, root) == False{} : Bool},
    +max_fit: N.le(U32.to_nat(B.lens.max(xs, 0)), 32n), +wide: N.lt(U32.to_nat(root), 32n), +twice: N.lt(Nat.double(L.pow2(U32.to_nat(root))), limit),
    +read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}, +accept: Valid.Valid<xs, cursor, limit>,
    eq: {List.reverse.go(&2, B.Encoding, before, Con{stored, rest}) == C.ordered(xs, cursor) : List<&2, B.Encoding>},
    sh: A.shape(U32.to_nat(root), Frame.table(False{}, ts)), +same: {stored == B.Encoding{sym, len, code} : B.Encoding}) ->
    {A.get(Frame.table(False{}, Program.run(Con{stored, rest}, msb, root, B.lens.max(xs, 0), ts)), B.field(msb, root, w)) == Assign.pack(sym, len) : U32}:
  +expected : B.Encoding = B.Encoding{sym, len, code}
  +claim : {List.reverse.go(&2, B.Encoding, before, Con{expected, rest}) == C.ordered(xs, cursor) : List<&2, B.Encoding>} =
    (%same : {List.reverse.go(&2, B.Encoding, before, Con{_, rest}) == C.ordered(xs, cursor) : List<&2, B.Encoding>}; eq)
  %Equal.sym(B.Encoding, stored, expected, same) :
    {A.get(Frame.table(False{}, Program.run(Con{_, rest}, msb, root, B.lens.max(xs, 0), ts)), B.field(msb, root, w)) == Assign.pack(sym, len) : U32}
  head(before, rest, xs, cursor, sym, len, code, msb, root, w, limit, ts, word, short, max_fit, wide, twice, read, accept, claim, sh,
    Valid.in_plan(xs, cursor, limit, before, rest, sym, len, code, accept, claim))

def run(tail: List<&2, B.Encoding>, index: Nat, +before: List<&2, B.Encoding>, +xs: List<&2, B.Code>, +cursor: A.Tree,
    +sym: U32, +len: U32, +code: U32, +msb: Bool, +root: U32, +w: U32, +limit: Nat, +ts: Assign.Tables,
    +word: {L.pow2(32n) == limit : Nat}, +short: {U32.is_gt(len, root) == False{} : Bool},
    +max_fit: N.le(U32.to_nat(B.lens.max(xs, 0)), 32n), +wide: N.lt(U32.to_nat(root), 32n), +twice: N.lt(Nat.double(L.pow2(U32.to_nat(root))), limit),
    +read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}, +accept: Valid.Valid<xs, cursor, limit>,
    +eq: {List.reverse.go(&2, B.Encoding, before, tail) == C.ordered(xs, cursor) : List<&2, B.Encoding>},
    sh: A.shape(U32.to_nat(root), Frame.table(False{}, ts)), at: M.At(~B.Encoding, tail, index, B.Encoding{sym, len, code})) ->
    {A.get(Frame.table(False{}, Program.run(tail, msb, root, B.lens.max(xs, 0), ts)), B.field(msb, root, w)) == Assign.pack(sym, len) : U32}:
  match tail index:
    case Nil{} _:
      Empty.absurd({A.get(Frame.table(False{}, ts), B.field(msb, root, w)) == Assign.pack(sym, len) : U32}, at)
    case Con{+stored, +rest} 0n:
      head_equated(stored, rest, before, xs, cursor, sym, len, code, msb, root, w, limit, ts,
        word, short, max_fit, wide, twice, read, accept, eq, sh, at)
    case Con{B.Encoding{+s, +l, +c}, +rest} 1n+p:
      +e : B.Encoding = B.Encoding{s, l, c}
      +long = U32.is_gt(l, root)
      +max = B.lens.max(xs, 0)
      run(rest, p, Con{e, before}, xs, cursor, sym, len, code, msb, root, w, limit, Frame.save(long, msb, root, max, e, ts),
        word, short, max_fit, wide, twice, read, accept, eq, Frame.save_shape(False{}, long, msb, root, max, e, ts, U32.to_nat(root), sh), at)
