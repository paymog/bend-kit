import Base
import ./decimal-fast-symmetric-proof.bend as Sym
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-print-interval-proof.bend as End
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-fast-div10-proof.bend as D
import ./decimal-limb-proof.bend as Big
import ./decimal-retained-proof.bend as Order
import bend-mathlib@0.8.0.0/nat.bend as N

def reduce_le(test: Bool,+a: Nat,+b: Nat,+p: Nat,e: {Nat.is_le(a,b) == test : Bool},pos: N.lt(0n,p),
    proof: N.le(Nat.mul(a,p),Nat.mul(b,p))) -> N.le(a,b):
  match test:
    case True{}: e
    case False{}:
      +x = Nat.mul(a,p)
      +y = Nat.mul(b,p)
      Empty.absurd(N.le(a,b),N.lt_irrefl(x)(N.lt_of_le_of_lt(x,y,x,proof,Order.scale_strict(b,a,p,pos,N.lt_of_not_le(a,b,e)))) )

def mul_swap(+a: Nat,+p: Nat,+q: Nat) -> {Nat.mul(Nat.mul(a,p),q) == Nat.mul(Nat.mul(a,q),p) : Nat}:
  Big.product_order(a,p,q)

def transfer(even: Bool,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+p: Nat,+q: Nat,
    +pos: N.lt(0n,p),+q_pos: N.lt(0n,q),+e: {Nat.mul(x,q) == Nat.mul(y,p) : Nat},
    bounds: Sym.Symmetric(even,Nat.mul(a,p),Nat.mul(b,p),x)) -> Sym.Symmetric(even,Nat.mul(a,q),Nat.mul(b,q),y):
  match even:
    case True{}:
      (lo,hi) = bounds
      +l = Nat.mul(a,q)
      +u = Nat.mul(b,q)
      +v = Nat.mul(y,p)
      +z = Nat.mul(x,q)
      +lq = Nat.mul(Nat.mul(a,p),q)
      +hq = Nat.mul(Nat.mul(b,p),q)
      (reduce_le(Nat.is_le(l,y),l,y,p,{==},pos,Cell.le_left_at(Nat.mul(l,p),lq,v,Equal.sym(Nat,lq,Nat.mul(l,p),mul_swap(a,p,q)),
        Cell.le_right_at(lq,z,v,e,N.mul_le_mul_right(Nat.mul(a,p),x,q,lo)))),
       reduce_le(Nat.is_le(y,u),y,u,p,{==},pos,Cell.le_left_at(v,z,Nat.mul(u,p),Equal.sym(Nat,z,v,e),
        Cell.le_right_at(z,hq,Nat.mul(u,p),mul_swap(b,p,q),N.mul_le_mul_right(x,Nat.mul(b,p),q,hi)))))
    case False{}:
      (lo,hi) = bounds
      +l = Nat.mul(a,q)
      +u = Nat.mul(b,q)
      +v = Nat.mul(y,p)
      +z = Nat.mul(x,q)
      +lq = Nat.mul(Nat.mul(a,p),q)
      +hq = Nat.mul(Nat.mul(b,p),q)
      (N.lt_of_mul_lt_mul_right(l,y,p,D.lt_at(Nat.mul(l,p),lq,v,Equal.sym(Nat,lq,Nat.mul(l,p),mul_swap(a,p,q)),
        Floor.lt_right_at(lq,z,v,e,Order.scale_strict(Nat.mul(a,p),x,q,q_pos,lo)))),
       N.lt_of_mul_lt_mul_right(y,u,p,D.lt_at(v,z,Nat.mul(u,p),Equal.sym(Nat,z,v,e),
        Floor.lt_right_at(z,hq,Nat.mul(u,p),mul_swap(b,p,q),Order.scale_strict(x,Nat.mul(b,p),q,q_pos,hi)))))

def margins(even: Bool,+r: Nat,+s: Nat,+mp: Nat,+mm: Nat,+l: Nat,+h: Nat,+num: Nat,+den: Nat,
    lo_eq: {Nat.add(l,Nat.mul(mm,den)) == Nat.mul(r,den) : Nat},hi_eq: {h == Nat.add(Nat.mul(r,den),Nat.mul(mp,den)) : Nat},
    inside: Sym.Symmetric(even,l,h,Nat.mul(num,s))) -> Mid.rational_at(even,Sc.Ratio{r,s,mp,mm},num,den):
  match even:
    case True{}:
      (lo,hi) = inside
      +m = Nat.mul(mm,den)
      +p = Nat.mul(num,s)
      +z = Nat.mul(r,den)
      (Cell.le_left_at(z,Nat.add(l,m),Nat.add(p,m),Equal.sym(Nat,Nat.add(l,m),z,lo_eq),N.add_le_add_right(l,p,m,lo)),
        Cell.le_right_at(p,h,Nat.add(z,Nat.mul(mp,den)),hi_eq,hi))
    case False{}:
      (lo,hi) = inside
      +m = Nat.mul(mm,den)
      +p = Nat.mul(num,s)
      +z = Nat.mul(r,den)
      (D.lt_at(z,Nat.add(l,m),Nat.add(p,m),Equal.sym(Nat,Nat.add(l,m),z,lo_eq),N.add_lt_add_right(l,p,m,lo)),
        Floor.lt_right_at(p,h,Nat.add(z,Nat.mul(mp,den)),hi_eq,hi))

def endpoint(even: Bool,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+f: Nat,pos: N.lt(0n,f),
    left: {a == Nat.mul(x,f) : Nat},right: {b == Nat.mul(y,f) : Nat},h: {End.below(even,a,b) == True{} : Bool}) ->
    {End.below(even,x,y) == True{} : Bool}:
  match even:
    case True{}:
      +p = Nat.mul(x,f)
      +q = Nat.mul(y,f)
      reduce_le(Nat.is_le(x,y),x,y,f,{==},pos,Cell.le_left_at(p,a,q,Equal.sym(Nat,a,p,left),Cell.le_right_at(a,b,q,right,h)))
    case False{}:
      +p = Nat.mul(x,f)
      +q = Nat.mul(y,f)
      N.lt_of_mul_lt_mul_right(x,y,f,D.lt_at(p,a,q,Equal.sym(Nat,a,p,left),Floor.lt_right_at(a,b,q,right,h)))

def sum_scale(+a: Nat,+b: Nat,+x: Nat,+y: Nat,+f: Nat,e: {a == Nat.mul(x,f) : Nat},h: {b == Nat.mul(y,f) : Nat}) ->
    {Nat.add(a,b) == Nat.mul(Nat.add(x,y),f) : Nat}:
  +p = Nat.mul(x,f)
  +q = Nat.mul(y,f)
  %Equal.sym(Nat,a,p,e) : {Nat.add(_,b) == Nat.mul(Nat.add(x,y),f) : Nat}
  %Equal.sym(Nat,b,q,h) : {Nat.add(p,_) == Nat.mul(Nat.add(x,y),f) : Nat}
  Equal.sym(Nat,Nat.mul(Nat.add(x,y),f),Nat.add(p,q),N.add_mul(x,y,f))

def unscale(+even: Bool,+r: Nat,+s: Nat,+mp: Nat,+mm: Nat,+num: Nat,+den: Nat,+f: Nat,+pos: N.lt(0n,f),
    proof: Mid.rational_at(even,Sc.Ratio{Nat.mul(r,f),Nat.mul(s,f),Nat.mul(mp,f),Nat.mul(mm,f)},num,den)) ->
    Mid.rational_at(even,Sc.Ratio{r,s,mp,mm},num,den):
  (low,high) = proof
  +z = Nat.mul(r,den)
  +x = Nat.mul(num,s)
  +p = Nat.mul(mp,den)
  +q = Nat.mul(mm,den)
  +R = Nat.mul(Nat.mul(r,f),den)
  +X = Nat.mul(num,Nat.mul(s,f))
  +P = Nat.mul(Nat.mul(mp,f),den)
  +Q = Nat.mul(Nat.mul(mm,f),den)
  +re = Big.product_order(r,f,den)
  +xe = Equal.sym(Nat,Nat.mul(x,f),X,N.mul_assoc(num,s,f))
  (endpoint(even,R,Nat.add(X,Q),z,Nat.add(x,q),f,pos,re,sum_scale(X,Q,x,q,f,xe,Big.product_order(mm,f,den)),low),
    endpoint(even,X,Nat.add(R,P),x,Nat.add(z,p),f,pos,xe,sum_scale(R,P,z,p,f,re,Big.product_order(mp,f,den)),high))
