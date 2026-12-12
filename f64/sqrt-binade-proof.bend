import Base
import ./sqrt-restoring-math-proof.bend as Root
import ./sqrt-midpoint-proof.bend as Mid
import ./decimal-cache-product-interval-proof.bend as Order
import bend-mathlib@0.8.0.0/nat.bend as N

# Use quarter-ULP coordinates at the lower binade edge, where the preceding step is half as wide.
def lower(+k: Nat) -> Nat: Root.square(Nat.sub(Root.quad(k),1n))

# A carry doubles the spacing to the next value above the new binade boundary.
def upper(+k: Nat) -> Nat: Root.square(Nat.double(1n+k))

def lower_edge(+p: Nat,+n: Nat,fit: N.le(Root.square(Nat.double(1n+p)),n)) -> N.lt(lower(1n+p),Root.quad(n)):
  +c : Nat = 1n+p
  +d = Nat.double(c)
  +a : Nat = 3n+Root.quad(p)
  +b = Root.quad(c)
  +upper = Order.le_left_at(Root.square(b),Root.quad(Root.square(d)),Root.quad(n),Root.square_double(d),Root.quad_le(Root.square(d),n,fit))
  N.lt_of_lt_of_le(lower(c),Root.square(b),Root.quad(n),Mid.square_lt(a,b,N.lt_succ_self(a)),upper)

def upper_edge(+k: Nat,+n: Nat,fit: N.lt(n,Root.square(Nat.double(k)))) -> N.lt(n,upper(k)):
  +a = Nat.double(k)
  +b = Nat.double(1n+k)
  +wide = N.lt_trans(a,1n+a,b,N.lt_succ_self(a),N.lt_succ_self(1n+a))
  N.lt_trans(n,Root.square(a),upper(k),fit,Mid.square_lt(a,b,wide))

def lower_root(g: Bool,+m: Nat,+lo: Nat,fit: N.le(lo,m)) -> N.le(Nat.double(lo),Mid.guarded(g,m)):
  match g:
    case False{}: N.double_le_double(lo,m,fit)
    case True{}:
      +a = Nat.double(lo)
      +b = Nat.double(m)
      N.le_trans(a,b,1n+b,N.double_le_double(lo,m,fit),N.le_succ(b))

def upper_root(g: Bool,+m: Nat,+hi: Nat,fit: N.lt(m,hi)) -> N.le(1n+Mid.guarded(g,m),Nat.double(hi)):
  match g:
    case False{}:
      +a : Nat = 1n+Nat.double(m)
      +b = Nat.double(1n+m)
      N.le_trans(a,b,Nat.double(hi),N.le_succ(a),N.double_le_double(1n+m,hi,N.succ_le_of_lt(m,hi,fit)))
    case True{}: N.double_le_double(1n+m,hi,N.succ_le_of_lt(m,hi,fit))

def lower_at(+n: Nat,+q: Nat,+r: Nat,+p: Nat,le: N.le(Nat.double(1n+p),q),ledger: {Nat.add(Root.square(q),r) == n : Nat}) ->
    N.lt(lower(1n+p),Root.quad(n)):
  +a = Nat.double(1n+p)
  lower_edge(p,n,N.le_trans(Root.square(a),Root.square(q),n,Mid.square_le(a,q,le),Mid.bracket_low(n,q,r,ledger)))

def upper_at(+n: Nat,+q: Nat,+r: Nat,+hi: Nat,le: N.le(1n+q,Nat.double(hi)),ledger: {Nat.add(Root.square(q),r) == n : Nat},fit: N.lt(r,Root.trial(q))) ->
    N.lt(n,upper(hi)):
  +a = Nat.double(hi)
  upper_edge(hi,n,N.lt_of_lt_of_le(n,Root.square(1n+q),Root.square(a),Mid.bracket_high(n,q,r,ledger,fit),Mid.square_le(1n+q,a,le)))
