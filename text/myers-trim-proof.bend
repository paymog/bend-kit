import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./distance-metric-proof.bend as M
import ./myers-clip-proof.bend as C
import bend-mathlib@0.8.0.0/nat.bend as N

def cat(+a: C.Chars(),+b: C.Chars()) -> C.Chars(): List.append(&2,Char,a,b)
def size(+a: C.Chars()) -> Nat: List.length(&2,Char,a)

def pointwise(+a: C.Chars(),+b: C.Chars(),+es: C.Edits(),+lim: Nat,h: I.Aligned(es),
  ea: {T.before(Char,es) == a : C.Chars()},eb: {T.after(Char,es) == b : C.Chars()},p: N.le(I.price(es),lim)) -> N.le(I.optimal(a,b),lim):
  %ea : N.le(I.optimal(_,b),lim)
  %eb : N.le(I.optimal(T.before(Char,es),_),lim)
  N.le_trans(I.optimal(T.before(Char,es),T.after(Char,es)),I.price(es),lim,I.lower_bound(es,h),p)

def prefix_bound(p: C.Chars(),+a: C.Chars(),+b: C.Chars()) -> N.le(I.optimal(cat(p,a),cat(p,b)),I.optimal(a,b)):
  match p:
    case Nil{}: N.le_refl(I.optimal(a,b))
    case Con{+x,+t}:
      +ax = cat(t,a)
      +bx = cat(t,b)
      N.le_trans(I.optimal(x <> ax,x <> bx),I.optimal(ax,bx),I.optimal(a,b),I.align_bound(x,x,ax,bx,M.char_refl(x)),prefix_bound(t,a,b))

def drop_prefix(+p: C.Chars(),+a: C.Chars()) -> {List.drop(&2,Char,cat(p,a),size(p)) == a : C.Chars()}:
  match p:
    case Nil{}: C.drop_zero(a)
    case Con{_,t}: drop_prefix(t,a)

def endpoint(+p: C.Chars(),+a: C.Chars(),+xs: C.Chars(),+ys: C.Chars(),trim: {xs == List.drop(&2,Char,ys,size(p)) : C.Chars()},e: {ys == cat(p,a) : C.Chars()}) ->
  {xs == a : C.Chars()}:
  +n = size(p)
  +l = List.drop(&2,Char,ys,n)
  +r = List.drop(&2,Char,cat(p,a),n)
  Equal.trans(C.Chars(),xs,l,a,trim,Equal.trans(C.Chars(),l,r,a,Equal.cong(C.Chars(),C.Chars(),z => List.drop(&2,Char,z,n),ys,cat(p,a),e),drop_prefix(p,a)))

def clipped(+p: C.Chars(),+a: C.Chars(),+b: C.Chars(),+lim: Nat,w: I.Witness(cat(p,a),cat(p,b),lim)) -> N.le(I.optimal(a,b),lim):
  match w:
    case Tuple{+es,Tuple{old,Tuple{new,Tuple{cost,aligned}}}}:
      +n = size(p)
      +out = C.clip(es,n,n)
      pointwise(a,b,out,lim,C.aligned(es,n,n,aligned),
        endpoint(p,a,T.before(Char,out),T.before(Char,es),C.before(es,n,n),old),
        endpoint(p,b,T.after(Char,out),T.after(Char,es),C.after(es,n,n),new),
        (%cost : N.le(I.price(out),_); C.diagonal(es,n)))

def prefix(+p: C.Chars(),+a: C.Chars(),+b: C.Chars()) -> {I.optimal(cat(p,a),cat(p,b)) == I.optimal(a,b) : Nat}:
  +a0 = cat(p,a)
  +b0 = cat(p,b)
  N.le_antisymm(I.optimal(a0,b0),I.optimal(a,b),prefix_bound(p,a,b),clipped(p,a,b,I.optimal(a0,b0),I.attained(a0,b0)))
