import Base
import ./regex.bend as R
import ./byte-literal-proof.bend as Lit
import ./byte-literal-route-proof.bend as Route
import ./byte-anchor-select-proof.bend as Select
import ./byte-anchor-membership-proof.bend as M
import ./byte-anchor-boundary-proof.bend as Boundary
import ./byte-mask-proof.bend as Mask
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T
import ../encoding/utf8-arithmetic-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Listed(+ls: Route.Lits(), +n: Nat, +l: Lit.Literal()) -> Data:
  match ls n:
    case Nil{} _:
      Empty
    case Con{x, _} 0n:
      {x == l : Lit.Literal()}
    case Con{_, xs} 1n+p:
      Listed(xs, p, l)

def listed(+ls: Route.Lits(), n: Nat, +l: Lit.Literal(), h: Listed(ls, n, l)) ->
    M.At(Route.anchors(ls), n, R.lit.anc(l, True{})):
  match ls n:
    case Nil{} _:
      h
    case Con{+x, _} 0n:
      Equal.cong(Lit.Literal(), R.Anc, a => R.lit.anc(a, True{}), x, l, h)
    case Con{_, tail} 1n+p:
      listed(tail, p, l, h)

def max.left(+a: U32, +b: U32) -> N.le(U32.to_nat(a), U32.to_nat(U32.max(a, b))):
  A.le.nat(a, U32.max(a, b), L.u32_le_max_l(a, b))

def max.right(+a: U32, +b: U32) -> N.le(U32.to_nat(b), U32.to_nat(U32.max(a, b))):
  A.le.nat(b, U32.max(a, b), L.u32_le_max_r(a, b))

def big.acc(xs: List<&2, R.Anc>, +acc: U32) -> N.le(U32.to_nat(acc), U32.to_nat(R.ancs.big(xs, acc))):
  match xs:
    case Nil{}:
      N.le_refl(U32.to_nat(acc))
    case Con{R.Anc{+off, _, _, _}, +tail}:
      +m = U32.max(acc, off)
      N.le_trans(U32.to_nat(acc), U32.to_nat(m), U32.to_nat(R.ancs.big(tail, m)), max.left(acc, off), big.acc(tail, m))

def big.member(+xs: List<&2, R.Anc>, n: Nat, +a: R.Anc, +acc: U32, h: M.At(xs, n, a)) ->
    N.le(U32.to_nat(Select.anchor.offset(a)), U32.to_nat(R.ancs.big(xs, acc))):
  match xs n:
    case Nil{} _:
      Empty.absurd(N.le(U32.to_nat(Select.anchor.offset(a)), U32.to_nat(acc)), h)
    case Con{R.Anc{+off, +set, +l, +suffix}, +tail} 0n:
      +m = U32.max(acc, off)
      %h : N.le(U32.to_nat(Select.anchor.offset(_)), U32.to_nat(R.ancs.big(tail, m)))
      N.le_trans(U32.to_nat(off), U32.to_nat(m), U32.to_nat(R.ancs.big(tail, m)), max.right(acc, off), big.acc(tail, m))
    case Con{R.Anc{+off, _, _, _}, tail} 1n+p:
      big.member(tail, p, a, U32.max(acc, off), h)

type Witness<-t: T.Tree<U32>, -len: U32, -base: U32, -ls: Route.Lits()> is Data:
  Witness{at: U32, off: U32, pos: Select.position(base, off, at), inside: N.lt(U32.to_nat(at), U32.to_nat(len)),
    within: N.le(U32.to_nat(off), U32.to_nat(R.ancs.big(Route.anchors(ls), 0))),
    member_at: Nat, member: Mask.At(R.ancs.sets(Route.anchors(ls), Nil{}), member_at, Packed.peek(t, at)),
    spells: {Lit.any(Route.anchors(ls), t, len, at, False{}) == True{} : Bool}}

def witness.member(+t: T.Tree<U32>, +len: U32, +base: U32, +ls: Route.Lits(), +at: U32, +off: U32,
    pos: Select.position(base, off, at), inside: N.lt(U32.to_nat(at), U32.to_nat(len)),
    within: N.le(U32.to_nat(off), U32.to_nat(R.ancs.big(Route.anchors(ls), 0))),
    spells: {Lit.any(Route.anchors(ls), t, len, at, False{}) == True{} : Bool},
    m: M.Member(R.ancs.sets(Route.anchors(ls), Nil{}), Packed.peek(t, at))) -> Witness<t, len, base, ls>:
  (j, member) = m
  Witness{at, off, pos, inside, within, j, member, spells}

def witness.anchor(+t: T.Tree<U32>, +len: U32, +base: U32, +ls: Route.Lits(), +n: Nat, +a: R.Anc,
    +at: M.At(Route.anchors(ls), n, a), got: Select.Confirmed<t, len, base, a>) -> Witness<t, len, base, ls>:
  Select.Confirmed{+k, pos, inside, mem, spell} = got
  +xs = Route.anchors(ls)
  witness.member(t, len, base, ls, k, Select.anchor.offset(a), pos, inside, big.member(xs, n, a, 0, at),
    M.lift.any(xs, n, a, t, len, k, at, spell), M.lift.member(xs, n, a, Nil{}, Packed.peek(t, k), at, mem))

# A nonempty literal actually present in the input supplies both premises of
# the packed scan, at the byte selected by the shipped anchor selector.
def witness(+t: T.Tree<U32>, +len: U32, +base: U32, +ls: Route.Lits(), +n: Nat,
    +h: Select.Points(), +tail: Lit.Literal(), in: Listed(ls, n, h <> tail), spell: {Lit.spells(h <> tail, t, len, base) == True{} : Bool}) ->
    Witness<t, len, base, ls>:
  +l : Lit.Literal() = h <> tail
  witness.anchor(t, len, base, ls, n, R.lit.anc(l, True{}), listed(ls, n, l, in), Select.generated(h, tail, t, len, base, spell))
