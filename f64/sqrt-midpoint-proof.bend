import Base
import ./sqrt-restoring-math-proof.bend as Root
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-print-interval-proof.bend as End
import ./decimal-cache-product-interval-proof.bend as Order
import ./decimal-fast-floor-proof.bend as Strict
import bend-mathlib@0.8.0.0/nat.bend as N

def guarded(g: Bool,+m: Nat) -> Nat:
  match g:
    case False{}: Nat.double(m)
    case True{}: 1n+Nat.double(m)

def bump(on: Bool,+m: Nat) -> Nat:
  match on:
    case False{}: m
    case True{}: 1n+m

def round_guard(live: Bool,+m: Nat) -> Nat:
  match live:
    case False{}: bump(Cell.odd(m),m)
    case True{}: 1n+m

def choose(g: Bool,+r: Nat,+m: Nat) -> Nat:
  match g:
    case False{}: m
    case True{}: round_guard(Nat.is_lt(0n,r),m)

def mid(+m: Nat) -> Nat: Root.square(1n+Nat.double(m))

def lower(+m: Nat) -> Nat: Root.square(Nat.sub(Nat.double(m),1n))

def even(+m: Nat) -> Bool: Bool.not(Cell.odd(m))

type Uniform<-n: Nat,-m: Nat> is Data:
  Uniform{left: {End.below(even(m),lower(m),n) == True{} : Bool},
    right: {End.below(even(m),n,mid(m)) == True{} : Bool}}

def strict(ok: Bool,+a: Nat,+b: Nat,p: N.lt(a,b)) -> {End.below(ok,a,b) == True{} : Bool}:
  match ok:
    case False{}: p
    case True{}: N.le_of_lt(a,b,p)

def tie(ok: Bool,+a: Nat,+b: Nat,e: {ok == True{} : Bool},eq: {a == b : Nat}) -> {End.below(ok,a,b) == True{} : Bool}:
  %Equal.sym(Bool,ok,True{},e) : {End.below(_,a,b) == True{} : Bool}
  %Equal.sym(Nat,a,b,eq) : {End.below(True{},_,b) == True{} : Bool}
  N.le_refl(b)

def square_le(+a: Nat,+b: Nat,+p: N.le(a,b)) -> N.le(Root.square(a),Root.square(b)):
  N.le_trans(Root.square(a),Nat.mul(b,a),Root.square(b),N.mul_le_mul_right(a,b,a,p),N.mul_le_mul_left(a,b,b,p))

def square_lt(+a: Nat,+b: Nat,+p: N.lt(a,b)) -> N.lt(Root.square(a),Root.square(b)):
  +pos = N.lt_of_le_of_lt(0n,a,b,N.zero_le(a),p)
  N.lt_of_le_of_lt(Root.square(a),Nat.mul(b,a),Root.square(b),
    N.mul_le_mul_right(a,b,a,N.le_of_lt(a,b,p)),Order.times_right_lt(a,b,b,pos,p))

def lt_left(+a: Nat,+b: Nat,+c: Nat,e: {a == b : Nat},p: N.lt(b,c)) -> N.lt(a,c):
  %Equal.sym(Nat,a,b,e) : N.lt(_,c)
  p

def bracket_low(+n: Nat,+q: Nat,+r: Nat,e: {Nat.add(Root.square(q),r) == n : Nat}) -> N.le(Root.square(q),n):
  Order.le_right_at(Root.square(q),Nat.add(Root.square(q),r),n,e,N.le_add_right(Root.square(q),r))

def bracket_high(+n: Nat,+q: Nat,+r: Nat,e: {Nat.add(Root.square(q),r) == n : Nat},fit: N.lt(r,Root.trial(q))) -> N.lt(n,Root.square(1n+q)):
  +x = Root.square(q)
  +y = Nat.add(x,Root.trial(q))
  Strict.lt_right_at(n,y,Root.square(1n+q),Equal.sym(Nat,Root.square(1n+q),y,Root.square_succ(q)),
    lt_left(n,Nat.add(x,r),y,Equal.sym(Nat,Nat.add(x,r),n,e),N.add_lt_add_left(r,Root.trial(q),x,fit)))

def down_low(+p: Nat,+n: Nat,lo: N.le(Root.square(Nat.double(1n+p)),n)) -> {End.below(even(1n+p),lower(1n+p),n) == True{} : Bool}:
  +a : Nat = 1n+Nat.double(p)
  +b = Nat.double(1n+p)
  strict(even(1n+p),lower(1n+p),n,N.lt_of_lt_of_le(lower(1n+p),Root.square(b),n,square_lt(a,b,N.lt_succ_self(a)),lo))

def up_high(+m: Nat,+n: Nat,hi: N.lt(n,Root.square(Nat.double(1n+m)))) -> {End.below(even(1n+m),n,mid(1n+m)) == True{} : Bool}:
  +a = Nat.double(1n+m)
  strict(even(1n+m),n,mid(1n+m),N.lt_trans(n,Root.square(a),mid(1n+m),hi,square_lt(a,1n+a,N.lt_succ_self(a))))

def guard_zero(+p: Nat,+r: Nat,+n: Nat,+e: {Nat.add(Root.square(Nat.double(1n+p)),r) == n : Nat},fit: N.lt(r,Root.trial(Nat.double(1n+p)))) -> Uniform<n,1n+p>:
  +m : Nat = 1n+p
  +q = Nat.double(m)
  Uniform{down_low(p,n,bracket_low(n,q,r,e)),strict(even(m),n,mid(m),bracket_high(n,q,r,e,fit))}

def exact_tie(odd: Bool,+p: Nat,+n: Nat,oe: {Cell.odd(1n+p) == odd : Bool},e: {Nat.add(mid(1n+p),0n) == n : Nat}) ->
    Uniform<n,bump(odd,1n+p)>:
  match odd:
    case False{}:
      +m : Nat = 1n+p
      +q : Nat = 1n+Nat.double(m)
      +side = mid(m)
      +eq : {side == n : Nat} = Equal.trans(Nat,side,Nat.add(side,0n),n,N.add_zero_sym(side),e)
      +ok = Equal.cong(Bool,Bool,Bool.not,Cell.odd(m),False{},oe)
      +a = Nat.double(m)
      +lo = Order.le_right_at(Root.square(a),side,n,eq,N.le_of_lt(Root.square(a),side,square_lt(a,q,N.lt_succ_self(a))))
      Uniform{down_low(p,n,lo),tie(even(m),n,side,ok,Equal.sym(Nat,side,n,eq))}
    case True{}:
      +m : Nat = 1n+p
      +q : Nat = 1n+Nat.double(m)
      +side = mid(m)
      +eq : {side == n : Nat} = Equal.trans(Nat,side,Nat.add(side,0n),n,N.add_zero_sym(side),e)
      +ok = Cell.even_succ(m)
      +yes = Equal.trans(Bool,even(1n+m),Cell.odd(m),True{},ok,oe)
      +hi = lt_left(n,side,Root.square(1n+q),Equal.sym(Nat,side,n,eq),square_lt(q,1n+q,N.lt_succ_self(q)))
      Uniform{tie(even(1n+m),lower(1n+m),n,yes,eq),up_high(m,n,hi)}

def guard_one(+p: Nat,r: Nat,+n: Nat,+e: {Nat.add(mid(1n+p),r) == n : Nat},fit: N.lt(r,Root.trial(1n+Nat.double(1n+p)))) -> Uniform<n,choose(True{},r,1n+p)>:
  match r:
    case 0n: exact_tie(Cell.odd(1n+p),p,n,{==},e)
    case 1n++t:
      +m : Nat = 1n+p
      +q : Nat = 1n+Nat.double(m)
      +side = mid(m)
      +lt = Strict.lt_right_at(side,Nat.add(side,1n+t),n,e,
        lt_left(side,Nat.add(side,0n),Nat.add(side,1n+t),N.add_zero_sym(side),N.add_lt_add_left(0n,1n+t,side,{==})))
      Uniform{strict(even(1n+m),lower(1n+m),n,lt),up_high(m,n,bracket_high(n,q,1n+t,e,fit))}

def ledger_at(+q: Nat,+v: Nat,+r: Nat,+n: Nat,e: {v == q : Nat},p: {Nat.add(Root.square(q),r) == n : Nat}) ->
    {Nat.add(Root.square(v),r) == n : Nat}:
  Equal.trans(Nat,Nat.add(Root.square(v),r),Nat.add(Root.square(q),r),n,
    Equal.cong(Nat,Nat,x => Nat.add(Root.square(x),r),v,q,e),p)

def remainder_at(+q: Nat,+v: Nat,+r: Nat,e: {q == v : Nat},p: N.lt(r,Root.trial(q))) -> N.lt(r,Root.trial(v)):
  %e : N.lt(r,Root.trial(_))
  p

def uniform(g: Bool,+p: Nat,+n: Nat,+q: Nat,+r: Nat,+split: {q == guarded(g,1n+p) : Nat},ledger: {Nat.add(Root.square(q),r) == n : Nat},fit: N.lt(r,Root.trial(q))) -> Uniform<n,choose(g,r,1n+p)>:
  match g:
    case False{}:
      +v = Nat.double(1n+p)
      guard_zero(p,r,n,ledger_at(q,v,r,n,Equal.sym(Nat,q,v,split),ledger),remainder_at(q,v,r,split,fit))
    case True{}:
      +v : Nat = 1n+Nat.double(1n+p)
      guard_one(p,r,n,ledger_at(q,v,r,n,Equal.sym(Nat,q,v,split),ledger),remainder_at(q,v,r,split,fit))
