import Base
import ./f64.bend as F
import ./round-forward-left-proof.bend as Left
import ./round-forward-rank-proof.bend as Rank
import ./round-forward-selected-proof.bend as Select
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-round-cell-proof.bend as Replay
import ./decimal-quotient-word-proof.bend as W
import ./decimal-cache-product-interval-proof.bend as Cast
import ./decimal-fast-floor-proof.bend as Strict
import ./round-remainder-proof.bend as Rem
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Lower<-e: U32,-n: Nat,-d: Nat> is Data:
  Floor{exponent: {e == 4097 : U32}}
  Normal{rank: N.le(Nat.mul(L.pow2(116n),d),n)}

def from_word(+base: Nat,+e: U32,+w: F.W4,+d: Nat,+r: Nat,left: Left.Lower<e,W.rank(w,base)>) -> Lower<e,Replay.source(base,w,d,r),d>:
  match left:
    case Left.Floor{exp}: Floor{exp}
    case Left.Normal{lo}:
      +a = Nat.mul(L.pow2(116n),d)
      +b = Nat.mul(W.rank(w,base),d)
      +c = Replay.source(base,w,d,r)
      Normal{N.le_trans(a,b,c,N.mul_le_mul_right(L.pow2(116n),W.rank(w,base),d,lo),N.le_add_right(b,r))}

def word_upper(+base: Nat,+cap: Nat,+w: F.W4,+d: Nat,+r: Nat,high: N.lt(W.rank(w,base),cap),fit: N.lt(r,d)) ->
    N.lt(Replay.source(base,w,d,r),Nat.mul(cap,d)):
  Rem.rem_lt(d,W.rank(w,base),r,cap,high,fit)

def nonfloor(+e: U32,+n: Nat,+d: Nat,above: N.lt(U32.to_nat(4097),U32.to_nat(e)),low: Lower<e,n,d>) -> N.le(Nat.mul(L.pow2(116n),d),n):
  match low:
    case Floor{exp}:
      +f = U32.to_nat(4097)
      Empty.absurd(N.le(Nat.mul(L.pow2(116n),d),n),N.lt_irrefl(f)((%exp : N.lt(f,U32.to_nat(_)); above)))
    case Normal{rank}: rank

def lower_center(+m: Nat,+n: Nat,+d: Nat,+step: Nat,+cap: Nat,
    edge: {Nat.mul(m,step) == cap : Nat},low: N.le(Nat.mul(cap,d),n)) -> N.le(Cell.center(m,Nat.mul(step,d)),Nat.double(n)):
  +left = Nat.mul(Nat.mul(m,step),d)
  +c = Cell.center(m,Nat.mul(step,d))
  +bound = Cast.le_left_at(left,Nat.mul(cap,d),n,Equal.cong(Nat,Nat,t => Nat.mul(t,d),Nat.mul(m,step),cap,edge),low)
  Cast.le_left_at(c,Nat.double(left),Nat.double(n),Rank.center(m,step,d),N.double_le_double(left,n,bound))

def upper_center(+m: Nat,+n: Nat,+d: Nat,+step: Nat,+cap: Nat,
    edge: {Nat.mul(m,step) == cap : Nat},high: N.lt(n,Nat.mul(cap,d))) -> N.lt(Nat.double(n),Cell.center(m,Nat.mul(step,d))):
  +right = Nat.mul(Nat.mul(m,step),d)
  +c = Cell.center(m,Nat.mul(step,d))
  +bound = Strict.lt_right_at(n,Nat.mul(cap,d),right,Equal.cong(Nat,Nat,t => Nat.mul(t,d),cap,Nat.mul(m,step),Equal.sym(Nat,Nat.mul(m,step),cap,edge)),high)
  Strict.lt_right_at(Nat.double(n),Nat.double(right),c,Equal.sym(Nat,c,Nat.double(right),Rank.center(m,step,d)),N.double_lt_double(n,right,bound))

def selected_low(+e: U32,+m: Nat,+hidden: Nat,+n: Nat,+d: Nat,+step: Nat,
    band: Lower<e,n,d>,edge: {Nat.mul(hidden,step) == L.pow2(116n) : Nat},pos: N.lt(0n,Nat.mul(step,d)),
    cell: Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(n),Nat.mul(step,d))) -> Select.Low<e,hidden,m>:
  match band:
    case Floor{exp}: Select.Floor{exp}
    case Normal{rank}:
      Select.Normal{Rank.lower(Bool.not(Cell.odd(m)),m,hidden,Nat.double(n),Nat.mul(step,d),pos,lower_center(hidden,n,d,step,L.pow2(116n),edge,rank),cell)}

def selected_upper(+m: Nat,+full: Nat,+last: Nat,+n: Nat,+d: Nat,+step: Nat,+cap: Nat,
    high: N.lt(n,Nat.mul(cap,d)),edge: {Nat.mul(full,step) == cap : Nat},next: {1n+last == full : Nat},pos: N.lt(0n,Nat.mul(step,d)),
    cell: Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(n),Nat.mul(step,d))) -> N.le(m,full):
  Rank.upper(Bool.not(Cell.odd(m)),m,last,full,Nat.double(n),Nat.mul(step,d),pos,next,upper_center(full,n,d,step,cap,edge,high),cell)
