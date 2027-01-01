import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-assignment-frame-proof.bend as Frame
import ./huff-assignment-live-proof.bend as Live
import ./huff-block-slots-proof.bend as Block
import ./huff-canonical-entry-proof.bend as E
import ./huff-cursors-proof.bend as C
import ./huff-long-index-proof.bend as Long
import ./huff-plan-membership-proof.bend as M
import ./huff-plan-reserve-proof.bend as Plan
import ./huff-prefix-state-proof.bend as Trace
import ./huff-protected-root-fold-proof.bend as Valid
import ./huff-reservation-catalog-proof.bend as Catalog
import ./huff-reserve-account-proof.bend as Account
import ./huff-reserve-frame-proof.bend as RF
import ./huff-reserve-proof.bend as R
import ./huff-secondary-miss-proof.bend as Miss
import ./huff-secondary-slot-proof.bend as Slot
import ./huff-short-index-proof.bend as Short
import ./huff-short-lookup-proof.bend as Position
import ./huff-short-path-proof.bend as Later
import ./huff-wire-separation-proof.bend as Wire

def reserve(+xs: List<&2, B.Code>, +cursor: A.Tree, +msb: Bool, +root: U32) -> R.Layout:
  Catalog.booked(C.ordered(xs, cursor), msb, root, B.lens.max(xs, 0))

def word_at(+xs: List<&2, B.Code>, +cursor: A.Tree, +msb: Bool, +root: U32, len: U32, code: U32) -> U32:
  A.get(RF.tree(reserve(xs, cursor, msb, root)), B.prefix(msb, root, len, code))

type Target<-xs: List<&2, B.Code>, -cursor: A.Tree, -msb: Bool, -root: U32, -i: Nat, -len: U32, -code: U32, -w: U32, -q: U32, -limit: Nat> is Data:
  Target{field: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}, cert: E.Entry<xs, len, code, M.count_before(C.ordered(xs, cursor), i, len)>,
    root_field: {B.field(msb, root, w) == B.prefix(msb, root, len, code) : U32},
    key_fit: N.lt(U32.to_nat(B.prefix(msb, root, len, code)), L.pow2(U32.to_nat(root))),
    offset: N.lt(U32.to_nat(Long.local_offset(msb, w, root, B.lens.max(xs, 0))), Live.width(root, B.lens.max(xs, 0))),
    addr: {Nat.add(U32.to_nat(Slot.base(word_at(xs, cursor, msb, root, len, code))), U32.to_nat(Long.local_offset(msb, w, root, B.lens.max(xs, 0)))) == U32.to_nat(q) : Nat},
    block: Block.Live<word_at(xs, cursor, msb, root, len, code), Account.used(reserve(xs, cursor, msb, root)), Live.width(root, B.lens.max(xs, 0)),
      Catalog.depth(reserve(xs, cursor, msb, root)), limit>}

def miss(long: Bool, +xs: List<&2, B.Code>, +cursor: A.Tree, +msb: Bool, +root: U32, +i: Nat, +j: Nat, +len: U32, +code: U32, +sym: U32,
    +l: U32, +c: U32, +s: U32, +w: U32, +q: U32, +limit: Nat, +cap: Nat, +fuel_cap: Nat, +log: Trace.Trace<xs>,
    +accept: Valid.Valid<xs, cursor, limit>, +dim: Catalog.Geometry<root, B.lens.max(xs, 0), limit, cap, fuel_cap>,
    +test: {U32.is_gt(l, root) == long : Bool}, earlier: N.lt(i, j),
    at: M.At(~B.Encoding, C.ordered(xs, cursor), i, B.Encoding{sym, len, code}),
    now: M.At(~B.Encoding, C.ordered(xs, cursor), j, B.Encoding{s, l, c}),
    +next: E.Entry<xs, l, c, M.count_before(C.ordered(xs, cursor), j, l)>, target: Target<xs, cursor, msb, root, i, len, code, w, q, limit>) ->
    Frame.Miss(Frame.written(True{}, long), Frame.patch(long, msb, root, B.lens.max(xs, 0), B.Encoding{s, l, c},
      Frame.table(False{}, Trace.state(xs, log, msb, root, Live.initial(reserve(xs, cursor, msb, root))))), Catalog.depth(reserve(xs, cursor, msb, root)), q):
  match long:
    case False{}: Unit{}
    case True{}:
      Catalog.Budgets{+word, ptr, fuel, hd, +wide, root_le, width_eq, positive, exact, slots, space, pointer, twice, horizon} = dim
      E.Canonical{nonzero, +le, len_fit, rank_fit, ordinal, code_fit} = next
      Target{read, cert, root_field, key_fit, offset, addr, block} = target
      +es = C.ordered(xs, cursor)
      +max = B.lens.max(xs, 0)
      +r = reserve(xs, cursor, msb, root)
      +x = B.prefix(msb, root, len, code)
      +y = B.prefix(msb, root, l, c)
      +ts = Trace.state(xs, log, msb, root, Live.initial(r))
      +d = Catalog.depth(r)
      +rank = M.count_before(es, j, l)
      +root_lt = Plan.length_long(root, l, test)
      +root_bound = Live.key_fit(xs, msb, root, l, c, rank, test, next)
      +allocated = Live.entry(xs, cursor, msb, root, s, l, c, j, limit, cap, fuel_cap, dim, width_eq, accept, test, root_bound, now)
      +fixed = Live.current(xs, cursor, msb, root, l, c, j, limit, cap, fuel_cap, log, accept, dim, word, hd, Live.twice_root(xs, cursor, root, limit, word, root_le, accept), test, next)
      Miss.avoid_live(msb, root, max, l, c, s, w, x, RF.tree(r), Frame.table(False{}, ts), q, Account.used(r), d, limit, word, root_field, block, allocated,
        N.le_of_lt(U32.to_nat(root), U32.to_nat(l), root_lt), le, wide,
        ne => Catalog.apart(es, msb, root, max, x, y, limit, cap, fuel_cap, dim, key_fit, root_bound, ne, Plan.all(es, Nil{}, xs, cursor, limit, msb, root, accept, {==})),
        field => Wire.separate(xs, es, i, j, sym, len, l, code, c, msb, w, N.le_of_lt(U32.to_nat(max), 32n, wide), earlier, at, cert, next, read, field),
        offset, addr, fixed)

def path(tail: List<&2, B.Encoding>, +xs: List<&2, B.Code>, +cursor: A.Tree, +msb: Bool, +root: U32, +i: Nat, +len: U32, +code: U32, +sym: U32,
    +w: U32, +q: U32, +limit: Nat, +cap: Nat, +fuel_cap: Nat, +log: Trace.Trace<xs>, +before: List<&2, B.Encoding>,
    +accept: Valid.Valid<xs, cursor, limit>, +dim: Catalog.Geometry<root, B.lens.max(xs, 0), limit, cap, fuel_cap>,
    +order: {List.reverse.go(&2, B.Encoding, before, tail) == C.ordered(xs, cursor) : List<&2, B.Encoding>}, +earlier: N.lt(i, List.length(&2, B.Encoding, before)),
    +target: Target<xs, cursor, msb, root, i, len, code, w, q, limit>, at: M.At(~B.Encoding, C.ordered(xs, cursor), i, B.Encoding{sym, len, code})) ->
    Frame.Path(True{}, msb, root, B.lens.max(xs, 0), tail, Trace.state(xs, log, msb, root, Live.initial(reserve(xs, cursor, msb, root))),
      Catalog.depth(reserve(xs, cursor, msb, root)), q):
  match tail:
    case Nil{}: Unit{}
    case Con{B.Encoding{+s, +l, +c}, +rest}:
      +entry : B.Encoding = B.Encoding{s, l, c}
      +es = C.ordered(xs, cursor)
      +j = List.length(&2, B.Encoding, before)
      +r = reserve(xs, cursor, msb, root)
      +max = B.lens.max(xs, 0)
      +ts = Trace.state(xs, log, msb, root, Live.initial(r))
      +cert = Valid.in_plan(xs, cursor, limit, before, rest, s, l, c, accept, order)
      +next : Trace.Trace<xs> = Trace.Advance{log, s, l, c, M.count_before(es, j, l), cert}
      Later.with_position(~B.Encoding, es, i, B.Encoding{sym, len, code}, Frame.Path(True{}, msb, root, max, Con{entry, rest}, ts, Catalog.depth(r), q),
        M.copy(~B.Encoding, es, i, B.Encoding{sym, len, code}, at),
        here => later => (miss(U32.is_gt(l, root), xs, cursor, msb, root, i, j, len, code, sym, l, c, s, w, q, limit, cap, fuel_cap, log, accept, dim,
          {==}, earlier, here, Position.positioned(xs, cursor, before, entry, rest, order), cert, target),
          path(rest, xs, cursor, msb, root, i, len, code, sym, w, q, limit, cap, fuel_cap, next, Con{entry, before}, accept, dim, order, Later.grow(i, j, earlier), target, later)))
