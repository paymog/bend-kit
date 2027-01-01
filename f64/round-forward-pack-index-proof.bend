import Base
import ./f64.bend as F
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-printer-packed-proof.bend as Packed
import ./round-forward-output-window-proof.bend as Output
import ./round-increment-proof.bend as Inc
import ./round-forward-selected-proof.bend as Selected
import ./round-forward-pack-route-proof.bend as Route
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def biased(+e: U32,+offset: U32,+x: Nat,lo: N.le(U32.to_nat(offset),U32.to_nat(e)),rank: {U32.to_nat(e) == x : Nat}) ->
    {x == Nat.add(U32.to_nat(offset),U32.to_nat(U32.sub(e,offset))) : Nat}:
  +n = U32.to_nat(e)
  +b = Nat.add(U32.to_nat(offset),U32.to_nat(U32.sub(e,offset)))
  Equal.trans(Nat,x,n,b,Equal.sym(Nat,n,x,rank),Equal.sym(Nat,b,n,Route.encoding(e,offset,lo)))

def parity(+base: Nat,+half: Nat,+a: U32,+lo: U32,+m: Nat,radix: {Nat.double(half) == base : Nat},
    rank: {Inc.decode(base,F.W2{a,lo}) == m : Nat}) -> {Packed.parity(lo) == Bool.not(Cell.odd(m)) : Bool}:
  +r = Inc.decode(base,F.W2{a,lo})
  Equal.trans(Bool,Packed.parity(lo),Bool.not(Cell.odd(r)),Bool.not(Cell.odd(m)),Output.parity(base,half,a,lo,radix),
    Equal.cong(Nat,Bool,x => Bool.not(Cell.odd(x)),r,m,rank))

def cell_at(+old: Bool,+even: Bool,+m: Nat,+rank: Nat,+n: Nat,+d: Nat,+span: Nat,
    parity: {old == even : Bool},index: {m == rank : Nat},space: {d == span : Nat},cell: Cell.Cell(old,m,Nat.double(n),d)) ->
    Cell.Cell(even,rank,Nat.double(n),span):
  %parity : Cell.Cell(_,rank,Nat.double(n),span)
  %index : Cell.Cell(old,_,Nat.double(n),span)
  %space : Cell.Cell(old,m,Nat.double(n),_)
  cell

def floor_for_sub(+e: U32,+m: Nat,+hidden: Nat,small: N.lt(m,hidden),low: Selected.Low<e,hidden,m>) -> {e == 4097 : U32}:
  match low:
    case Selected.Floor{exp}: exp
    case Selected.Normal{rank}: Empty.absurd({e == 4097 : U32},N.lt_irrefl(m)(N.lt_of_lt_of_le(m,hidden,m,small,rank)))

def not_floor(+e: U32,+m: Nat,+hidden: Nat,above: N.lt(U32.to_nat(4097),U32.to_nat(e)),low: Selected.Low<e,hidden,m>) -> N.le(hidden,m):
  match low:
    case Selected.Floor{exp}:
      +n = U32.to_nat(4097)
      Empty.absurd(N.le(hidden,m),N.lt_irrefl(n)((%exp : N.lt(n,U32.to_nat(_)); above)))
    case Selected.Normal{rank}: rank
