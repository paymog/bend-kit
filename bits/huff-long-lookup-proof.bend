import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-assign-proof.bend as Assign
import ./huff-assignment-frame-proof.bend as Frame
import ./huff-assignment-live-proof.bend as Live
import ./huff-block-slots-proof.bend as Block
import ./huff-canonical-entry-proof.bend as E
import ./huff-cursors-proof.bend as C
import ./huff-long-index-proof.bend as Long
import ./huff-long-path-proof.bend as Path
import ./huff-plan-membership-proof.bend as M
import ./huff-plan-reserve-proof.bend as Plan
import ./huff-prefix-state-proof.bend as Trace
import ./huff-program-proof.bend as Program
import ./huff-protected-root-fold-proof.bend as Valid
import ./huff-reservation-catalog-proof.bend as Catalog
import ./huff-reserve-account-proof.bend as Account
import ./huff-reserve-lookup-proof.bend as Lookup
import ./huff-secondary-slot-proof.bend as Slot
import ./huff-short-index-proof.bend as Short
import ./huff-short-lookup-proof.bend as Position

def hit(+xs: List<&2, B.Code>, +msb: Bool, +root: U32, +sym: U32, +len: U32, +code: U32, +w: U32, +d: Nat, +limit: Nat, +e: U32, +tree: A.Tree,
    +word: {L.pow2(32n) == limit : Nat}, +a: N.le(U32.to_nat(root), U32.to_nat(len)), +b: N.le(U32.to_nat(len), U32.to_nat(B.lens.max(xs, 0))), +wide: N.lt(U32.to_nat(B.lens.max(xs, 0)), 32n),
    live: {A.get(tree, B.prefix(msb, root, len, code)) == e : U32}, read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32},
    block: Slot.Block<e, Live.width(root, B.lens.max(xs, 0)), d, limit>,
    room: N.lt(Nat.add(U32.to_nat(Slot.base(e)), U32.to_nat(Long.local_offset(msb, w, root, B.lens.max(xs, 0)))), limit)) ->
    Frame.Hit(True{}, Frame.patch(True{}, msb, root, B.lens.max(xs, 0), B.Encoding{sym, len, code}, tree), d, Slot.slot(msb, root, B.lens.max(xs, 0), w, e), limit):
  +max = B.lens.max(xs, 0)
  +n = Assign.repetitions(max, len)
  +step = Assign.step_size(msb, U32.sub(len, root))
  +q = Slot.slot(msb, root, max, w, e)
  %Equal.sym(U32, A.get(tree, B.prefix(msb, root, len, code)), e, live) :
    Frame.Hit(True{}, Frame.Write{n, Assign.sub_position(msb, root, max, len, code, _), step, Assign.pack(sym, len)}, d, q, limit)
  Slot.install_at(msb, root, len, max, code, w, e, d, limit, word, a, b, wide, read,
    Slot.bounds(msb, root, len, max, code, e, d, limit, word, a, b, wide, block), room)

def settle(+msb: Bool, +root: U32, +max: U32, +sym: U32, +len: U32, +code: U32, +tail: List<&2, B.Encoding>, +ts: Assign.Tables, +d: Nat, +q: U32, +limit: Nat,
    sh: A.shape(d, Frame.table(True{}, ts)), +wide: N.lt(d, 32n), +fit: N.lt(U32.to_nat(q), L.pow2(d)), word: {L.pow2(32n) == limit : Nat},
    h: Frame.Hit(True{}, Frame.patch(True{}, msb, root, max, B.Encoding{sym, len, code}, Frame.table(False{}, ts)), d, q, limit),
    misses: Frame.Path(True{}, msb, root, max, tail, Frame.save(True{}, msb, root, max, B.Encoding{sym, len, code}, ts), d, q)) ->
    {A.get(Frame.table(True{}, Program.run(tail, msb, root, max, Frame.save(True{}, msb, root, max, B.Encoding{sym, len, code}, ts))), q) == Assign.pack(sym, len) : U32}:
  +entry : B.Encoding = B.Encoding{sym, len, code}
  +t = Frame.table(True{}, ts)
  +next = Frame.save(True{}, msb, root, max, entry, ts)
  +val = Assign.pack(sym, len)
  +found = A.get(Frame.table(True{}, Program.run(tail, msb, root, max, next)), q)
  +prior = A.get(Frame.table(True{}, next), q)
  Lookup.carry(d, t, {found == val : U32}, A.shape_copy(d, t, sh),
    a => b => Equal.trans(U32, found, prior, val,
      Frame.keep(True{}, msb, root, max, tail, next, d, q, Frame.save_shape(True{}, True{}, msb, root, max, entry, ts, d, a), wide, fit, misses),
      Frame.install(True{}, True{}, msb, root, max, entry, ts, d, q, limit, b, wide, fit, word, h)))

def head_at(+xs: List<&2, B.Code>, +cursor: A.Tree, +msb: Bool, +root: U32, +sym: U32, +len: U32, +code: U32, +w: U32, +limit: Nat, +cap: Nat, +fuel_cap: Nat,
    +log: Trace.Trace<xs>, +before: List<&2, B.Encoding>, +tail: List<&2, B.Encoding>,
    +accept: Valid.Valid<xs, cursor, limit>, +dim: Catalog.Geometry<root, B.lens.max(xs, 0), limit, cap, fuel_cap>,
    +long: {U32.is_gt(len, root) == True{} : Bool}, +order: {List.reverse.go(&2, B.Encoding, before, Con{B.Encoding{sym, len, code}, tail}) == C.ordered(xs, cursor) : List<&2, B.Encoding>},
    +read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32},
    +cert: E.Entry<xs, len, code, M.count_before(C.ordered(xs, cursor), List.length(&2, B.Encoding, before), len)>,
    +alloc: Block.Live<Path.word_at(xs, cursor, msb, root, len, code), Account.used(Path.reserve(xs, cursor, msb, root)), Live.width(root, B.lens.max(xs, 0)), Catalog.depth(Path.reserve(xs, cursor, msb, root)), limit>,
    at_slot: {U32.to_nat(Slot.slot(msb, root, B.lens.max(xs, 0), w, Path.word_at(xs, cursor, msb, root, len, code))) == Nat.add(U32.to_nat(Slot.base(Path.word_at(xs, cursor, msb, root, len, code))), U32.to_nat(Long.local_offset(msb, w, root, B.lens.max(xs, 0)))) : Nat} &
      N.lt(U32.to_nat(Slot.slot(msb, root, B.lens.max(xs, 0), w, Path.word_at(xs, cursor, msb, root, len, code))), L.pow2(Catalog.depth(Path.reserve(xs, cursor, msb, root)))) &
      N.lt(Nat.add(U32.to_nat(Slot.base(Path.word_at(xs, cursor, msb, root, len, code))), U32.to_nat(Long.local_offset(msb, w, root, B.lens.max(xs, 0)))), limit)) ->
    {A.get(Frame.table(True{}, Program.run(Con{B.Encoding{sym, len, code}, tail}, msb, root, B.lens.max(xs, 0), Trace.state(xs, log, msb, root, Live.initial(Path.reserve(xs, cursor, msb, root))))),
      Slot.slot(msb, root, B.lens.max(xs, 0), w, Path.word_at(xs, cursor, msb, root, len, code))) == Assign.pack(sym, len) : U32}:
  Catalog.Budgets{+word, ptr, fuel, hd, +wide, root_le, width_eq, pos, ex, slots, address, pointer, twice, horizon} = dim
  E.Canonical{nonzero, +b, width, bucket, ord, value} = cert
  Block.Live{rank, index, packed, rank_at, actual, depth_fit, range} = alloc
  (eq, qfit, room) = at_slot
  +es = C.ordered(xs, cursor)
  +max = B.lens.max(xs, 0)
  +r = Path.reserve(xs, cursor, msb, root)
  +e = Path.word_at(xs, cursor, msb, root, len, code)
  +d = Catalog.depth(r)
  +q = Slot.slot(msb, root, max, w, e)
  +initial = Live.initial(r)
  +ts = Trace.state(xs, log, msb, root, initial)
  +i = List.length(&2, B.Encoding, before)
  +key = B.prefix(msb, root, len, code)
  +entry : B.Encoding = B.Encoding{sym, len, code}
  +rnk = M.count_before(es, i, len)
  +a = N.le_of_lt(U32.to_nat(root), U32.to_nat(len), Plan.length_long(root, len, long))
  +after : Trace.Trace<xs> = Trace.Advance{log, sym, len, code, rnk, cert}
  +field = Long.root_slot(msb, w, root, len, code, a, N.le_trans(U32.to_nat(len), U32.to_nat(max), 32n, b, N.le_of_lt(U32.to_nat(max), 32n, wide)), read)
  +fixed = Live.current(xs, cursor, msb, root, len, code, i, limit, cap, fuel_cap, log, accept, dim, word, hd, Live.twice_root(xs, cursor, root, limit, word, root_le, accept), long, cert)
  +bounds = Slot.offset_fits(msb, root, max, w, N.le_trans(U32.to_nat(root), U32.to_nat(len), U32.to_nat(max), a, b))
  +target : Path.Target<xs, cursor, msb, root, i, len, code, w, q, limit> = Path.Target{read, cert, field, Live.key_fit(xs, msb, root, len, code, rnk, long, cert), bounds,
    Equal.sym(Nat, U32.to_nat(q), Nat.add(U32.to_nat(Slot.base(e)), U32.to_nat(Long.local_offset(msb, w, root, max))), eq), alloc}
  +save = Frame.save(True{}, msb, root, max, entry, ts)
  past : Frame.Path(True{}, msb, root, max, tail, save, d, q) = (
    %long : Frame.Path(True{}, msb, root, max, tail, Frame.save(_, msb, root, max, entry, ts), d, q)
    Path.path(tail, xs, cursor, msb, root, i, len, code, sym, w, q, limit, cap, fuel_cap, after, Con{entry, before}, accept, dim, order,
      N.lt_succ_self(i), target, Position.positioned(xs, cursor, before, entry, tail, order)))
  %Equal.sym(Bool, U32.is_gt(len, root), True{}, long) :
    {A.get(Frame.table(True{}, Program.run(tail, msb, root, max, Frame.save(_, msb, root, max, entry, ts))), q) == Assign.pack(sym, len) : U32}
  settle(msb, root, max, sym, len, code, tail, ts, d, q, limit, Trace.shape(xs, log, True{}, msb, root, initial, d, A.zeros_shape(d)), depth_fit, qfit, word,
    hit(xs, msb, root, sym, len, code, w, d, limit, e, Frame.table(False{}, ts), word, a, b, wide, fixed, read, range, room), past)

def block_range(+e: U32, +used: U32, +width: Nat, +d: Nat, +limit: Nat, alloc: Block.Live<e, used, width, d, limit>) -> Slot.Block<e, width, d, limit>:
  Block.Live{rank, i, packed, rank_at, actual, depth_fit, range} = alloc
  range

def head_allocated(+xs: List<&2, B.Code>, +cursor: A.Tree, +msb: Bool, +root: U32, +sym: U32, +len: U32, +code: U32, +w: U32, +limit: Nat, +cap: Nat, +fuel_cap: Nat,
    +log: Trace.Trace<xs>, +before: List<&2, B.Encoding>, +tail: List<&2, B.Encoding>,
    +accept: Valid.Valid<xs, cursor, limit>, +dim: Catalog.Geometry<root, B.lens.max(xs, 0), limit, cap, fuel_cap>,
    +long: {U32.is_gt(len, root) == True{} : Bool}, +order: {List.reverse.go(&2, B.Encoding, before, Con{B.Encoding{sym, len, code}, tail}) == C.ordered(xs, cursor) : List<&2, B.Encoding>},
    +read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32},
    +cert: E.Entry<xs, len, code, M.count_before(C.ordered(xs, cursor), List.length(&2, B.Encoding, before), len)>) ->
    {A.get(Frame.table(True{}, Program.run(Con{B.Encoding{sym, len, code}, tail}, msb, root, B.lens.max(xs, 0), Trace.state(xs, log, msb, root, Live.initial(Path.reserve(xs, cursor, msb, root))))),
      Slot.slot(msb, root, B.lens.max(xs, 0), w, Path.word_at(xs, cursor, msb, root, len, code))) == Assign.pack(sym, len) : U32}:
  Catalog.Budgets{word, ptr, fuel, hd, wide, root_le, width_eq, pos, ex, slots, address, pointer, twice, horizon} = dim
  +es = C.ordered(xs, cursor)
  +max = B.lens.max(xs, 0)
  +r = Path.reserve(xs, cursor, msb, root)
  +e = Path.word_at(xs, cursor, msb, root, len, code)
  +d = Catalog.depth(r)
  +i = List.length(&2, B.Encoding, before)
  +width = Live.width(root, max)
  +entry : B.Encoding = B.Encoding{sym, len, code}
  +rank = M.count_before(es, i, len)
  +alloc = Live.entry(xs, cursor, msb, root, sym, len, code, i, limit, cap, fuel_cap, dim, width_eq, accept, long,
    Live.key_fit(xs, msb, root, len, code, rank, long, cert), Position.positioned(xs, cursor, before, entry, tail, order))
  head_at(xs, cursor, msb, root, sym, len, code, w, limit, cap, fuel_cap, log, before, tail, accept, dim, long, order, read, cert, alloc,
    Slot.at(msb, root, max, w, e, width, d, limit, word, Slot.offset_fits(msb, root, max, w, root_le), block_range(e, Account.used(r), width, d, limit, alloc)))

def head_equated(+stored: B.Encoding, +rest: List<&2, B.Encoding>, +before: List<&2, B.Encoding>, +xs: List<&2, B.Code>, +cursor: A.Tree,
    +sym: U32, +len: U32, +code: U32, +msb: Bool, +root: U32, +w: U32, +limit: Nat, +cap: Nat, +fuel_cap: Nat, +log: Trace.Trace<xs>,
    +dim: Catalog.Geometry<root, B.lens.max(xs, 0), limit, cap, fuel_cap>, +long: {U32.is_gt(len, root) == True{} : Bool},
    +read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}, +accept: Valid.Valid<xs, cursor, limit>,
    order: {List.reverse.go(&2, B.Encoding, before, Con{stored, rest}) == C.ordered(xs, cursor) : List<&2, B.Encoding>}, +same: {stored == B.Encoding{sym, len, code} : B.Encoding}) ->
    {A.get(Frame.table(True{}, Program.run(Con{stored, rest}, msb, root, B.lens.max(xs, 0), Trace.state(xs, log, msb, root, Live.initial(Path.reserve(xs, cursor, msb, root))))),
      Slot.slot(msb, root, B.lens.max(xs, 0), w, Path.word_at(xs, cursor, msb, root, len, code))) == Assign.pack(sym, len) : U32}:
  +expected : B.Encoding = B.Encoding{sym, len, code}
  +ts = Trace.state(xs, log, msb, root, Live.initial(Path.reserve(xs, cursor, msb, root)))
  +max = B.lens.max(xs, 0)
  +q = Slot.slot(msb, root, max, w, Path.word_at(xs, cursor, msb, root, len, code))
  +trail : {List.reverse.go(&2, B.Encoding, before, Con{expected, rest}) == C.ordered(xs, cursor) : List<&2, B.Encoding>} =
    (%same : {List.reverse.go(&2, B.Encoding, before, Con{_, rest}) == C.ordered(xs, cursor) : List<&2, B.Encoding>}; order)
  %Equal.sym(B.Encoding, stored, expected, same) :
    {A.get(Frame.table(True{}, Program.run(Con{_, rest}, msb, root, max, ts)), q) == Assign.pack(sym, len) : U32}
  head_allocated(xs, cursor, msb, root, sym, len, code, w, limit, cap, fuel_cap, log, before, rest, accept, dim, long, trail, read,
    Valid.in_plan(xs, cursor, limit, before, rest, sym, len, code, accept, trail))

def run(tail: List<&2, B.Encoding>, index: Nat, +before: List<&2, B.Encoding>, +xs: List<&2, B.Code>, +cursor: A.Tree,
    +sym: U32, +len: U32, +code: U32, +msb: Bool, +root: U32, +w: U32, +limit: Nat, +cap: Nat, +fuel_cap: Nat, +log: Trace.Trace<xs>,
    +dim: Catalog.Geometry<root, B.lens.max(xs, 0), limit, cap, fuel_cap>, +long: {U32.is_gt(len, root) == True{} : Bool},
    +read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}, +accept: Valid.Valid<xs, cursor, limit>,
    +order: {List.reverse.go(&2, B.Encoding, before, tail) == C.ordered(xs, cursor) : List<&2, B.Encoding>},
    at: M.At(~B.Encoding, tail, index, B.Encoding{sym, len, code})) ->
    {A.get(Frame.table(True{}, Program.run(tail, msb, root, B.lens.max(xs, 0), Trace.state(xs, log, msb, root, Live.initial(Path.reserve(xs, cursor, msb, root))))),
      Slot.slot(msb, root, B.lens.max(xs, 0), w, Path.word_at(xs, cursor, msb, root, len, code))) == Assign.pack(sym, len) : U32}:
  match tail index:
    case Nil{} _:
      +ts = Trace.state(xs, log, msb, root, Live.initial(Path.reserve(xs, cursor, msb, root)))
      +q = Slot.slot(msb, root, B.lens.max(xs, 0), w, Path.word_at(xs, cursor, msb, root, len, code))
      Empty.absurd({A.get(Frame.table(True{}, ts), q) == Assign.pack(sym, len) : U32}, at)
    case Con{+stored, +rest} 0n:
      head_equated(stored, rest, before, xs, cursor, sym, len, code, msb, root, w, limit, cap, fuel_cap, log, dim, long, read, accept, order, at)
    case Con{B.Encoding{+s, +l, +c}, +rest} 1n+p:
      +rank = M.count_before(C.ordered(xs, cursor), List.length(&2, B.Encoding, before), l)
      +cert = Valid.in_plan(xs, cursor, limit, before, rest, s, l, c, accept, order)
      +step : Trace.Trace<xs> = Trace.Advance{log, s, l, c, rank, cert}
      run(rest, p, Con{B.Encoding{s, l, c}, before}, xs, cursor, sym, len, code, msb, root, w, limit, cap, fuel_cap, step, dim, long, read, accept, order, at)
