import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-assign-proof.bend as Assign
import ./huff-assignment-frame-proof.bend as Frame
import ./huff-canonical-entry-proof.bend as Entry
import ./huff-cursors-proof.bend as C
import ./huff-plan-membership-proof.bend as Member
import ./huff-program-proof.bend as Program
import ./huff-protected-root-fold-proof.bend as Root

def expected(tail: List<&2, B.Encoding>, +xs: List<&2, B.Code>, +cursor: A.Tree, +limit: Nat, +msb: Bool, +root: U32, +len: U32, +code: U32, +r: Nat, +before: List<&2, B.Encoding>,
    +ts: Assign.Tables, +accepted: Root.Valid<xs, cursor, limit>, +word: {L.pow2(32n) == limit : Nat},
    +longer: N.lt(U32.to_nat(root), U32.to_nat(len)), +root_fits: N.lt(U32.to_nat(root), 32n), +twice: N.lt(Nat.double(L.pow2(U32.to_nat(root))), limit),
    +target: Entry.Entry<xs, len, code, r>, +trail: {List.reverse.go(&2, B.Encoding, before, tail) == C.ordered(xs, cursor) : List<&2, B.Encoding>}) ->
    Frame.Path(False{}, msb, root, B.lens.max(xs, 0), tail, ts, U32.to_nat(root), B.prefix(msb, root, len, code)):
  match tail:
    case Nil{}: Unit{}
    case Con{B.Encoding{+s, +l, +a}, +rest}:
      +entry : B.Encoding = B.Encoding{s, l, a}
      +p = List.length(&2, B.Encoding, before)
      +rank = Member.count_before(C.ordered(xs, cursor), p, l)
      +long = U32.is_gt(l, root)
      +max = B.lens.max(xs, 0)
      cert : Entry.Entry<xs, l, a, rank> = Root.in_plan(xs, cursor, limit, before, rest, s, l, a, accepted, trail)
      miss : Frame.Miss(Frame.written(False{}, long), Frame.patch(long, msb, root, max, entry, Frame.table(False{}, ts)), U32.to_nat(root), B.prefix(msb, root, len, code)) =
        Root.miss_one(long, xs, msb, root, l, len, s, a, code, rank, r, limit, word, {==}, longer, root_fits, twice, cert, target, Frame.table(False{}, ts))
      (miss, expected(rest, xs, cursor, limit, msb, root, len, code, r, Con{entry, before}, Frame.save(long, msb, root, max, entry, ts), accepted, word,
        longer, root_fits, twice, target, trail))

def stable(+xs: List<&2, B.Code>, +cursor: A.Tree, +msb: Bool, +root: U32, +len: U32, +code: U32, +r: Nat, +limit: Nat, +ts: Assign.Tables,
    accepted: Root.Valid<xs, cursor, limit>, word: {L.pow2(32n) == limit : Nat}, +root_fits: N.lt(U32.to_nat(root), 32n), twice: N.lt(Nat.double(L.pow2(U32.to_nat(root))), limit),
    longer: N.lt(U32.to_nat(root), U32.to_nat(len)), target: Entry.Entry<xs, len, code, r>, sh: A.shape(U32.to_nat(root), Frame.table(False{}, ts)),
    qfit: N.lt(U32.to_nat(B.prefix(msb, root, len, code)), L.pow2(U32.to_nat(root)))) ->
    {A.get(Frame.table(False{}, Program.run(C.ordered(xs, cursor), msb, root, B.lens.max(xs, 0), ts)), B.prefix(msb, root, len, code)) ==
      A.get(Frame.table(False{}, ts), B.prefix(msb, root, len, code)) : U32}:
  +es = C.ordered(xs, cursor)
  +max = B.lens.max(xs, 0)
  +q = B.prefix(msb, root, len, code)
  Frame.keep(False{}, msb, root, max, es, ts, U32.to_nat(root), q, sh, root_fits, qfit,
    expected(es, xs, cursor, limit, msb, root, len, code, r, Nil{}, ts, accepted, word, longer, root_fits, twice, target, {==}))
