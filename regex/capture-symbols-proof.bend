import Base
import ./regex.bend as R
import ./capture-same-proof.bend as Same
import ./capture-saves-proof.bend as Save
import ../bytes/append-proof.bend as Packed
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def blank(slots: Nat) -> List<&2, Maybe<&2, U32>>:
  List.replicate(Maybe<&2, U32>, slots, None{})

def blank.saves(slots: Nat, +i: U32) -> {Save.positions(blank(slots), i) == Nil{} : List<&2, U32>}:
  match slots:
    case 0n:
      {==}
    case 1n+n:
      blank.saves(n, (i + 1 : U32))

def initial.saves(+slots: Nat, +src: U32) -> {R.sym.saves(R.sym.caps(slots, src), 0) == Nil{} : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R.sym.saves(R.sym.caps(slots, src), 0), Save.positions(blank(slots), 0), Nil{},
    Save.positions.agree(blank(slots), src, 0), blank.saves(slots, 0))

def initial.op(+slots: Nat, +src: U32, +pc: U32, +tail: List<&2, R.Th>) ->
    {R.sym.outs(R.Th{pc, R.sym.caps(slots, src)} <> tail) == R.Op{src, pc, Nil{}} <> R.sym.outs(tail) : List<&2, R.Op>}:
  +id = R.sym.src(R.sym.caps(slots, src))
  +writes = R.sym.saves(R.sym.caps(slots, src), 0)
  +ops = R.sym.outs(tail)
  Equal.trans(List<&2, R.Op>, R.Op{id, pc, writes} <> ops, R.Op{src, pc, writes} <> ops, R.Op{src, pc, Nil{}} <> ops,
    Equal.cong(U32, List<&2, R.Op>, x => R.Op{x, pc, writes} <> ops, id, src, Save.origin(blank(slots), src)),
    Equal.cong(List<&2, U32>, List<&2, R.Op>, xs => R.Op{src, pc, xs} <> ops, writes, Nil{}, initial.saves(slots, src)))

# Before the closure writes a slot, each symbolic payload replays the original
# thread at exactly the index assigned by sym.ths, never the seed sentinel.
def threads(xs: List<&2, R.Th>, +slots: Nat, +i: U32, +old: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32,
    +last: U32, +lastEq: {last == R.seed.id() : U32}, +suffix: Same.Suffix(old, xs, U32.to_nat(i)),
    +span: N.le(Nat.add(U32.to_nat(i), Same.count(xs)), U32.to_nat(last))) ->
    {R.replay(R.sym.outs(R.sym.ths(xs, slots, i)), old, init, pos) == xs : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{+pc, +caps}, +tail}:
      +th = {R.Th{pc, caps} : R.Th}
      +j = (i + 1 : U32)
      +n = U32.to_nat(i)
      +limit = U32.to_nat(last)
      +room = Same.span.head(n, Same.count(tail), limit, span)
      +step = Packed.add_one_nat(i, N.lt_of_le_of_lt(1n+n, limit, L.pow2(32n), N.succ_le_of_lt(n, limit, room), L.u32_to_nat_lt(last)))
      no : {U32.is_eq(i, R.seed.id()) == False{} : Bool} = (
        %lastEq : {U32.is_eq(i, _) == False{} : Bool}
        Word.ne.lt(i, last, Word.u32.lt(i, last, room)))
      +symbolic = R.sym.ths(tail, slots, j)
      +ops = R.sym.outs(symbolic)
      %Equal.sym(List<&2, R.Op>, R.sym.outs(R.Th{pc, R.sym.caps(slots, i)} <> symbolic), R.Op{i, pc, Nil{}} <> ops,
          initial.op(slots, i, pc, symbolic)) : {R.replay(_, old, init, pos) == th <> tail : List<&2, R.Th>}
      Same.prepend(i, pc, pc, i, caps, ops, tail, old, init, pos, {==}, {==},
        Same.capture.at(i, pc, caps, old, init, no, Same.suffix.head(old, th, tail, n, suffix)),
        threads(tail, slots, j, old, init, pos, last, lastEq,
          (%Equal.sym(Nat, U32.to_nat(j), 1n+n, step) : Same.Suffix(old, tail, _); Same.suffix.next(old, th, tail, n, suffix)),
          (%Equal.sym(Nat, U32.to_nat(j), 1n+n, step) : N.le(Nat.add(_, Same.count(tail)), limit); Same.span.next(n, Same.count(tail), limit, span))))

def seed(+slots: Nat, +old: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32) ->
    {R.replay(R.sym.outs([R.Th{0, R.sym.caps(slots, R.seed.id())}]), old, init, pos) == [R.Th{0, init}] : List<&2, R.Th>}:
  %Equal.sym(List<&2, R.Op>, R.sym.outs([R.Th{0, R.sym.caps(slots, R.seed.id())}]), [R.Op{R.seed.id(), 0, Nil{}}],
      initial.op(slots, R.seed.id(), 0, Nil{})) : {R.replay(_, old, init, pos) == [R.Th{0, init}] : List<&2, R.Th>}
  {==}
