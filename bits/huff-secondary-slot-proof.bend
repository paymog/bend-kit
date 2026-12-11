import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./field-proof.bend as F
import ./huff-assign-proof.bend as A
import ./huff-assignment-bounds-proof.bend as Bounds
import ./huff-count-nat-proof.bend as W
import ./huff-fill-proof.bend as Fill
import ./huff-index-digits-proof.bend as D
import ./huff-long-index-proof.bend as Long
import ./huff-physical-stride-proof.bend as Physical
import ./huff-protected-root-fold-proof.bend as Gap
import ./huff-root-preservation-proof.bend as Root
import ./huff-secondary-bounds-proof.bend as Local
import ./huff-short-index-proof.bend as Short
import ./huff-stride-proof.bend as S

def offset_fits(msb: Bool, +root: U32, +max: U32, +w: U32, le: N.le(U32.to_nat(root), U32.to_nat(max))) ->
    N.lt(U32.to_nat(Long.local_offset(msb, w, root, max)), L.pow2(U32.to_nat(U32.sub(max, root)))):
  match msb:
    case True{}: F.mask_lt(B.field(True{}, max, w), U32.sub(max, root))
    case False{}: D.high_fits(B.field(False{}, max, w), root, max, le, F.mask_lt(w, max))

def base(+e: U32) -> U32:
  U32.shrn(e, 5n)

def slot(+msb: Bool, +root: U32, +max: U32, +w: U32, +e: U32) -> U32:
  U32.add(base(e), Long.local_offset(msb, w, root, max))

def plan_hit(msb: Bool, +root: U32, +len: U32, +max: U32, +code: U32, +w: U32,
    +a: N.le(U32.to_nat(root), U32.to_nat(len)), +b: N.le(U32.to_nat(len), U32.to_nat(max)), +wide: N.lt(U32.to_nat(max), 32n),
    read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}) ->
    S.Hit<A.repetitions(max, len), U32.to_nat(Long.local_start(msb, root, len, max, code)), U32.to_nat(A.step_size(msb, U32.sub(len, root))),
      U32.to_nat(Long.local_offset(msb, w, root, max))>:
  match msb:
    case True{}: Long.msb_hit(w, root, len, max, code, a, b, N.le_of_lt(U32.to_nat(max), 32n, wide), Gap.gap_fit(max, len, b, wide), read)
    case False{}: Long.lsb_hit(w, root, len, max, code, a, b, N.le_of_lt(U32.to_nat(max), 32n, wide),
      Gap.gap_fit(len, root, a, N.lt_of_le_of_lt(U32.to_nat(len), U32.to_nat(max), 32n, b, wide)), Gap.gap_fit(max, len, b, wide), read)

type Block<-e: U32, -width: Nat, -d: Nat, -limit: Nat> is Data:
  InTable{cap: N.le(Nat.add(U32.to_nat(base(e)), width), L.pow2(d)),
    ceiling: N.lt(Nat.add(Nat.add(U32.to_nat(base(e)), width), width), limit)}

def bounds_of(+n: Nat, +start: U32, +stride: U32, +e: U32, +depth: Nat, +d: Nat, +limit: Nat, word: {L.pow2(32n) == limit : Nat},
    block: Block<e, L.pow2(d), depth, limit>, local: Local.Local(n, U32.to_nat(start), U32.to_nat(stride), d)) ->
    Bounds.Bounds(depth, n, U32.add(base(e), start), stride, limit):
  InTable{cap, ceiling} = block
  (edge, step) = local
  Physical.bounds(n, base(e), start, stride, depth, L.pow2(d), limit, word, edge, step, cap, ceiling)

def bounds(+msb: Bool, +root: U32, +len: U32, +max: U32, +code: U32, +e: U32, +d: Nat, +limit: Nat, word: {L.pow2(32n) == limit : Nat},
    +a: N.le(U32.to_nat(root), U32.to_nat(len)), +b: N.le(U32.to_nat(len), U32.to_nat(max)), wide: N.lt(U32.to_nat(max), 32n),
    block: Block<e, L.pow2(U32.to_nat(U32.sub(max, root))), d, limit>) ->
    Bounds.Bounds(d, A.repetitions(max, len), A.sub_position(msb, root, max, len, code, e), A.step_size(msb, U32.sub(len, root)), limit):
  bounds_of(A.repetitions(max, len), Long.local_start(msb, root, len, max, code), A.step_size(msb, U32.sub(len, root)), e, d,
    U32.to_nat(U32.sub(max, root)), limit, word, block, Local.local(msb, root, len, max, code, a, b, wide))

def at(+msb: Bool, +root: U32, +max: U32, +w: U32, +e: U32, +width: Nat, +d: Nat, +limit: Nat, +word: {L.pow2(32n) == limit : Nat},
    small: N.lt(U32.to_nat(Long.local_offset(msb, w, root, max)), width), block: Block<e, width, d, limit>) ->
    {U32.to_nat(slot(msb, root, max, w, e)) == Nat.add(U32.to_nat(base(e)), U32.to_nat(Long.local_offset(msb, w, root, max))) : Nat} &
    N.lt(U32.to_nat(slot(msb, root, max, w, e)), L.pow2(d)) & N.lt(Nat.add(U32.to_nat(base(e)), U32.to_nat(Long.local_offset(msb, w, root, max))), limit):
  InTable{cap, ceiling} = block
  +p = U32.to_nat(base(e))
  +i = U32.to_nat(Long.local_offset(msb, w, root, max))
  +sum = Nat.add(p, i)
  +end = Nat.add(p, width)
  +before = N.add_lt_add_left(i, width, p, small)
  +room = N.lt_trans(sum, end, limit, before, N.lt_of_le_of_lt(end, Nat.add(end, width), limit, N.le_add_right(end, width), ceiling))
  +exact = W.add(base(e), Long.local_offset(msb, w, root, max), limit, word, room)
  (exact, (%Equal.sym(Nat, U32.to_nat(slot(msb, root, max, w, e)), sum, exact) : N.lt(_, L.pow2(d));
    N.lt_of_lt_of_le(sum, end, L.pow2(d), before, cap)), room)

def address_limit(+base: Nat, +offset: Nat, +width: Nat, +limit: Nat,
    offset_ok: N.lt(offset, width), ceiling: N.lt(Nat.add(Nat.add(base, width), width), limit)) -> N.lt(Nat.add(base, offset), limit):
  +end = Nat.add(base, width)
  N.lt_trans(Nat.add(base, offset), end, limit, N.add_lt_add_left(offset, width, base, offset_ok),
    N.lt_of_le_of_lt(end, Nat.add(end, width), limit, N.le_add_right(end, width), ceiling))

def miss_of(+e: U32, +n: Nat, +start: U32, +step: U32, +d: Nat, +q: U32, +width: Nat, +limit: Nat, +word: {L.pow2(32n) == limit : Nat},
    +edge: N.lt(S.last(n, U32.to_nat(start), U32.to_nat(step)), width), block: Block<e, width, d, limit>,
    separate: Physical.At<n, U32.to_nat(base(e)), U32.to_nat(start), U32.to_nat(step), U32.to_nat(q), width> -> Empty,
    facts: Bounds.Bounds(d, n, U32.add(base(e), start), step, limit)) ->
    Fill.fits(d, n, U32.add(base(e), start), step) & {Fill.visited(n, U32.add(base(e), start), step, q) == False{} : Bool}:
  InTable{cap, ceiling} = block
  (safe, room) = facts
  +i = U32.add(base(e), start)
  +b = U32.to_nat(base(e))
  +s = U32.to_nat(start)
  +t = U32.to_nat(step)
  +index = U32.to_nat(q)
  +start_in = N.lt_of_le_of_lt(s, S.last(n, s, t), width, Physical.min_last(n, s, t), edge)
  +st = W.add(base(e), start, limit, word, address_limit(b, s, width, limit, start_in, ceiling))
  (safe, Root.no_visit(Fill.visited(n, i, step, q), n, i, step, q, limit, word, room, {==},
    hit => separate(Physical.unlift(n, b, s, t, index, width, edge,
      (%st : S.Hit<n, _, t, index>; hit)))))

def miss(+msb: Bool, +root: U32, +len: U32, +max: U32, +code: U32, +e: U32, +d: Nat, +q: U32, +limit: Nat, +word: {L.pow2(32n) == limit : Nat},
    +a: N.le(U32.to_nat(root), U32.to_nat(len)), +b: N.le(U32.to_nat(len), U32.to_nat(max)), wide: N.lt(U32.to_nat(max), 32n),
    +block: Block<e, L.pow2(U32.to_nat(U32.sub(max, root))), d, limit>, edge: Local.Local(A.repetitions(max, len), U32.to_nat(Long.local_start(msb, root, len, max, code)),
      U32.to_nat(A.step_size(msb, U32.sub(len, root))), U32.to_nat(U32.sub(max, root))),
    no: Physical.At<A.repetitions(max, len), U32.to_nat(base(e)), U32.to_nat(Long.local_start(msb, root, len, max, code)), U32.to_nat(A.step_size(msb, U32.sub(len, root))),
      U32.to_nat(q), L.pow2(U32.to_nat(U32.sub(max, root)))> -> Empty) ->
    Fill.fits(d, A.repetitions(max, len), A.sub_position(msb, root, max, len, code, e), A.step_size(msb, U32.sub(len, root))) &
    {Fill.visited(A.repetitions(max, len), A.sub_position(msb, root, max, len, code, e), A.step_size(msb, U32.sub(len, root)), q) == False{} : Bool}:
  (last, step) = edge
  miss_of(e, A.repetitions(max, len), Long.local_start(msb, root, len, max, code), A.step_size(msb, U32.sub(len, root)), d, q, L.pow2(U32.to_nat(U32.sub(max, root))),
    limit, word, last, block, no, bounds(msb, root, len, max, code, e, d, limit, word, a, b, wide, block))

def install_at(+msb: Bool, +root: U32, +len: U32, +max: U32, +code: U32, +w: U32, +e: U32, +d: Nat, +limit: Nat, +word: {L.pow2(32n) == limit : Nat},
    +a: N.le(U32.to_nat(root), U32.to_nat(len)), +b: N.le(U32.to_nat(len), U32.to_nat(max)), +wide: N.lt(U32.to_nat(max), 32n),
    read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32},
    facts: Bounds.Bounds(d, A.repetitions(max, len), A.sub_position(msb, root, max, len, code, e), A.step_size(msb, U32.sub(len, root)), limit),
    at: N.lt(Nat.add(U32.to_nat(base(e)), U32.to_nat(Long.local_offset(msb, w, root, max))), limit)) ->
    Fill.fits(d, A.repetitions(max, len), A.sub_position(msb, root, max, len, code, e), A.step_size(msb, U32.sub(len, root))) &
    (N.lt(S.endpoint(A.repetitions(max, len), U32.to_nat(A.sub_position(msb, root, max, len, code, e)), U32.to_nat(A.step_size(msb, U32.sub(len, root)))), limit) &
      S.Hit<A.repetitions(max, len), U32.to_nat(A.sub_position(msb, root, max, len, code, e)), U32.to_nat(A.step_size(msb, U32.sub(len, root))), U32.to_nat(slot(msb, root, max, w, e))>):
  (safe, room) = facts
  (safe, (room, Long.physical(msb, w, root, len, max, code, e, limit, word, at, plan_hit(msb, root, len, max, code, w, a, b, wide, read))))
