import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-assign-proof.bend as Assign
import ./huff-assignment-frame-proof.bend as Frame
import ./huff-canonical-entry-proof.bend as E
import ./huff-protected-root-fold-proof.bend as Root
import ./huff-reserve-lookup-proof.bend as Lookup

type Trace<-xs: List<&2, B.Code>> is Data:
  Begin{}
  Advance{trace: Trace<xs>, s: U32, l: U32, c: U32, rank: Nat, cert: E.Entry<xs, l, c, rank>}

def state(+xs: List<&2, B.Code>, log: Trace<xs>, +msb: Bool, +root: U32, +initial: Assign.Tables) -> Assign.Tables:
  match log:
    case Begin{}: initial
    case Advance{prev, s, +l, c, rank, cert}:
      Frame.save(U32.is_gt(l, root), msb, root, B.lens.max(xs, 0), B.Encoding{s, l, c}, state(xs, prev, msb, root, initial))

def shape(+xs: List<&2, B.Code>, log: Trace<xs>, +which: Bool, +msb: Bool, +root: U32, +initial: Assign.Tables, +d: Nat,
    start: A.shape(d, Frame.table(which, initial))) -> A.shape(d, Frame.table(which, state(xs, log, msb, root, initial))):
  match log:
    case Begin{}: start
    case Advance{+prev, +s, +l, +c, rank, cert}:
      Frame.save_shape(which, U32.is_gt(l, root), msb, root, B.lens.max(xs, 0), B.Encoding{s, l, c}, state(xs, prev, msb, root, initial), d,
        shape(xs, prev, which, msb, root, initial, d, start))

def stable(+xs: List<&2, B.Code>, log: Trace<xs>, +msb: Bool, +root: U32, +initial: Assign.Tables,
    +len: U32, +code: U32, +rank: Nat, +limit: Nat, +word: {L.pow2(32n) == limit : Nat},
    +long: N.lt(U32.to_nat(root), U32.to_nat(len)), +wide: N.lt(U32.to_nat(root), 32n), +twice: N.lt(Nat.double(L.pow2(U32.to_nat(root))), limit),
    start: A.shape(U32.to_nat(root), Frame.table(False{}, initial)), +fit: N.lt(U32.to_nat(B.prefix(msb, root, len, code)), L.pow2(U32.to_nat(root))),
    +target: E.Entry<xs, len, code, rank>) ->
    {A.get(Frame.table(False{}, state(xs, log, msb, root, initial)), B.prefix(msb, root, len, code)) == A.get(Frame.table(False{}, initial), B.prefix(msb, root, len, code)) : U32}:
  match log:
    case Begin{}: {==}
    case Advance{+earlier, +s, +l, +c, +r, cert}:
      +d = U32.to_nat(root)
      +q = B.prefix(msb, root, len, code)
      +prev = state(xs, earlier, msb, root, initial)
      +x = Frame.table(False{}, initial)
      +y = Frame.table(False{}, prev)
      +max = B.lens.max(xs, 0)
      +e : B.Encoding = B.Encoding{s, l, c}
      +step = U32.is_gt(l, root)
      +next = Frame.save(step, msb, root, max, e, prev)
      Lookup.carry(d, x, {A.get(Frame.table(False{}, next), q) == A.get(x, q) : U32}, A.shape_copy(d, x, start),
        a => b => Equal.trans(U32, A.get(Frame.table(False{}, next), q), A.get(y, q), A.get(x, q),
          Frame.save_frame(False{}, step, msb, root, max, e, prev, d, q, shape(xs, earlier, False{}, msb, root, initial, d, a), wide, fit,
            Root.miss_one(step, xs, msb, root, l, len, s, c, code, r, rank, limit, word, {==}, long, wide, twice, cert, target, y)),
          stable(xs, earlier, msb, root, initial, len, code, rank, limit, word, long, wide, twice, b, fit, target)))
