import Base
import ./sqrt-binade-proof.bend as Edge
import ./sqrt-midpoint-proof.bend as Mid
import ./sqrt-restoring-math-proof.bend as Root
import ./decimal-cache-product-interval-proof.bend as Order
import bend-mathlib@0.8.0.0/nat.bend as N

def lower_at(below: Bool,+g: Bool,+n: Nat,+q: Nat,+r: Nat,+m: Nat,+lo: Nat,
    test: {Nat.is_lt(m,lo) == below : Bool},split: {q == Mid.guarded(g,m) : Nat},
    floor: N.le(Root.square(Nat.double(lo)),n),ledger: {Nat.add(Root.square(q),r) == n : Nat},fit: N.lt(r,Root.trial(q))) -> N.le(lo,m):
  match below:
    case False{}: N.le_of_not_lt(m,lo,test)
    case True{}:
      +a : Nat = 1n+q
      +b : Nat = 1n+Mid.guarded(g,m)
      +c = Nat.double(lo)
      +same = Equal.cong(Nat,Nat,t => 1n+t,q,Mid.guarded(g,m),split)
      +small = Order.le_left_at(a,b,c,same,Edge.upper_root(g,m,lo,test))
      +hi = Mid.bracket_high(n,q,r,ledger,fit)
      +too_large = N.le_trans(Root.square(a),Root.square(c),n,Mid.square_le(a,c,small),floor)
      Empty.absurd(N.le(lo,m),N.lt_irrefl(n)(N.lt_of_lt_of_le(n,Root.square(a),n,hi,too_large)))

def upper_at(below: Bool,+g: Bool,+n: Nat,+q: Nat,+r: Nat,+m: Nat,+hi: Nat,
    test: {Nat.is_lt(m,hi) == below : Bool},split: {q == Mid.guarded(g,m) : Nat},
    ceiling: N.lt(n,Root.square(Nat.double(hi))),ledger: {Nat.add(Root.square(q),r) == n : Nat}) -> N.lt(m,hi):
  match below:
    case True{}: test
    case False{}:
      +a = Nat.double(hi)
      +b = Mid.guarded(g,m)
      +large = Order.le_right_at(a,b,q,Equal.sym(Nat,q,b,split),Edge.lower_root(g,m,hi,N.le_of_not_lt(m,hi,test)))
      +lo = N.le_trans(Root.square(a),Root.square(q),n,Mid.square_le(a,q,large),Mid.bracket_low(n,q,r,ledger))
      Empty.absurd(N.lt(m,hi),N.lt_irrefl(n)(N.lt_of_lt_of_le(n,Root.square(a),n,ceiling,lo)))
