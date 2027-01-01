import Base
import ./add-proof.bend as A
import ./add-limbs-proof.bend as Add
import ./order-proof.bend as Order
import bend-mathlib@0.8.0.0/nat.bend as N

def cancel.right(+x: Nat,+y: Nat,+k: Nat,e: {Nat.add(x,k) == Nat.add(y,k) : Nat}) -> {x == y : Nat}:
  N.add_left_cancel(k,x,y,
    Equal.trans(Nat,Nat.add(k,x),Nat.add(x,k),Nat.add(k,y),N.add_comm(k,x),
      Equal.trans(Nat,Nat.add(x,k),Nat.add(y,k),Nat.add(k,y),e,N.add_comm(y,k))))

def cancel.le(+x: Nat,+y: Nat,+k: Nat,e: N.le(Nat.add(x,k),Nat.add(y,k))) -> N.le(x,y):
  %N.add_sub_cancel(x,k) : N.le(_,y)
  %N.add_sub_cancel(y,k) : N.le(Nat.sub(Nat.add(x,k),k),_)
  N.sub_le_sub_right(Nat.add(x,k),Nat.add(y,k),e,k)

def le.right(+x: Nat,+y: Nat,+r: Nat,e: {y == r : Nat},h: N.le(x,y)) -> N.le(x,r):
  %e : N.le(x,_)
  h

def restore(+t: Nat,+x: Nat,+y: Nat,+w: Nat,e: {Nat.add(t,Nat.add(y,w)) == x : Nat}) ->
  {Nat.add(Nat.add(t,y),w) == x : Nat}:
  Equal.trans(Nat,Nat.add(Nat.add(t,y),w),Nat.add(t,Nat.add(y,w)),x,N.add_assoc(t,y,w),e)

def fold_carry(+r: Nat,+x: Nat,+q: Nat,+k: Nat,e: {Nat.add(k,q) == 1n : Nat}) ->
  {Nat.add(Nat.add(x,Nat.mul(r,k)),Nat.mul(r,q)) == Nat.add(x,r) : Nat}:
  +rk = Nat.mul(r,k)
  +rq = Nat.mul(r,q)
  %Equal.sym(Nat,Nat.add(Nat.add(x,rk),rq),Nat.add(x,Nat.add(rk,rq)),N.add_assoc(x,rk,rq)) : {_ == Nat.add(x,r) : Nat}
  %N.mul_add(r,k,q) : {Nat.add(x,_) == Nat.add(x,r) : Nat}
  Equal.cong(Nat,Nat,n => Nat.add(x,n),Nat.mul(r,Nat.add(k,q)),r,
    Equal.trans(Nat,Nat.mul(r,Nat.add(k,q)),Nat.mul(r,1n),r,
      Equal.cong(Nat,Nat,n => Nat.mul(r,n),Nat.add(k,q),1n,e),N.mul_one(r)))

def low(+r: Nat,+x: Nat,+y: Nat,+w: Nat,+d: Nat,+q: Nat,+k: Nat,+t: Nat,
  split: {Nat.add(d,Nat.mul(r,q)) == t : Nat},sum: {Nat.add(t,Nat.add(y,w)) == Nat.add(x,r) : Nat},
  bor: {Nat.add(k,q) == 1n : Nat}) ->
  {Nat.add(d,Nat.add(y,w)) == Nat.add(x,Nat.mul(r,k)) : Nat}:
  +rq = Nat.mul(r,q)
  +cut = Nat.add(y,w)
  +a = Nat.add(d,cut)
  +b = Nat.add(x,Nat.mul(r,k))
  +left = Nat.add(a,rq)
  +right = Nat.add(b,rq)
  +mid = Nat.add(Nat.add(d,rq),cut)
  +pivot = Nat.add(x,r)
  +swap = Add.swap_last(d,cut,rq)
  +first = Equal.trans(Nat,mid,Nat.add(t,cut),pivot,
    Equal.cong(Nat,Nat,v => Nat.add(v,cut),Nat.add(d,rq),t,split),sum)
  +second = Equal.sym(Nat,right,pivot,fold_carry(r,x,q,k,bor))
  cancel.right(a,b,rq,Equal.trans(Nat,left,mid,right,swap,Equal.trans(Nat,mid,pivot,right,first,second)))

def combine(+r: Nat,+x: Nat,+y: Nat,+w: Nat,+d: Nat,+k: Nat,+b: Nat,
  e: {Nat.add(d,Nat.add(y,w)) == Nat.add(x,Nat.mul(r,k)) : Nat}) ->
  {Nat.add(Nat.add(Nat.add(y,Nat.mul(r,b)),w),d) == Nat.add(Nat.mul(r,Nat.add(b,k)),x) : Nat}:
  +rb = Nat.mul(r,b)
  +rk = Nat.mul(r,k)
  +l = Nat.add(y,w)
  +dx = Nat.add(d,l)
  %Equal.sym(Nat,Nat.add(Nat.add(Nat.add(y,rb),w),d),Nat.add(Nat.add(l,rb),d),
    Equal.cong(Nat,Nat,v => Nat.add(v,d),Nat.add(Nat.add(y,rb),w),Nat.add(l,rb),Add.swap_last(y,rb,w))) :
    {_ == Nat.add(Nat.mul(r,Nat.add(b,k)),x) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(l,rb),d),Nat.add(Nat.add(l,d),rb),Add.swap_last(l,rb,d)) : {_ == Nat.add(Nat.mul(r,Nat.add(b,k)),x) : Nat}
  %Equal.sym(Nat,Nat.add(l,d),dx,N.add_comm(l,d)) : {Nat.add(_,rb) == Nat.add(Nat.mul(r,Nat.add(b,k)),x) : Nat}
  %Equal.sym(Nat,dx,Nat.add(x,rk),e) : {Nat.add(_,rb) == Nat.add(Nat.mul(r,Nat.add(b,k)),x) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(x,rk),rb),Nat.add(x,Nat.add(rk,rb)),N.add_assoc(x,rk,rb)) : {_ == Nat.add(Nat.mul(r,Nat.add(b,k)),x) : Nat}
  %Equal.sym(Nat,Nat.add(rk,rb),Nat.add(rb,rk),N.add_comm(rk,rb)) : {Nat.add(x,_) == Nat.add(Nat.mul(r,Nat.add(b,k)),x) : Nat}
  %N.mul_add(r,b,k) : {Nat.add(x,_) == Nat.add(Nat.mul(r,Nat.add(b,k)),x) : Nat}
  N.add_comm(x,Nat.mul(r,Nat.add(b,k)))

def tail.case(lt: Bool,+r: Nat,+a: Nat,+b: Nat,+d: Nat,dd: N.lt(d,r),
  test: {Nat.is_lt(a,b) == lt : Bool},h: N.le(Nat.mul(r,b),Nat.add(d,Nat.mul(r,a)))) ->
  N.le(b,a):
  match lt:
    case False{}: N.le_of_not_lt(a,b,test)
    case True{}:
      +ra = Nat.mul(r,a)
      +rb = Nat.mul(r,b)
      +bad : N.lt(Nat.add(d,ra),rb) =
        (%N.zero_add(rb) : N.lt(Nat.add(d,ra),_); Order.lift_lt(r,d,0n,a,b,dd,test))
      Empty.absurd(N.le(b,a),N.lt_irrefl(rb)(N.lt_of_le_of_lt(rb,Nat.add(d,ra),rb,h,bad)))

def cycle(+x: Nat,+a: Nat,+d: Nat) -> {Nat.add(Nat.add(x,a),d) == Nat.add(Nat.add(d,a),x) : Nat}:
  Equal.trans(Nat,Nat.add(Nat.add(x,a),d),Nat.add(Nat.add(x,d),a),Nat.add(Nat.add(d,a),x),Add.swap_last(x,a,d),
    Equal.trans(Nat,Nat.add(Nat.add(x,d),a),Nat.add(Nat.add(d,x),a),Nat.add(Nat.add(d,a),x),
      Equal.cong(Nat,Nat,v => Nat.add(v,a),Nat.add(x,d),Nat.add(d,x),N.add_comm(x,d)),Add.swap_last(d,x,a)))

def tail(+r: Nat,+x: Nat,+y: Nat,+w: Nat,+d: Nat,+k: Nat,+a: Nat,+b: Nat,dd: N.lt(d,r),
  lo: {Nat.add(d,Nat.add(y,w)) == Nat.add(x,Nat.mul(r,k)) : Nat},
  h: N.le(Nat.add(Nat.add(y,Nat.mul(r,b)),w),Nat.add(x,Nat.mul(r,a)))) ->
  N.le(Nat.add(b,k),a):
  +left = Nat.add(Nat.add(y,Nat.mul(r,b)),w)
  +right = Nat.add(x,Nat.mul(r,a))
  +sum = Nat.add(d,Nat.mul(r,a))
  +high = Nat.mul(r,Nat.add(b,k))
  +ordered = N.add_le_add_right(left,right,d,h)
  +reordered = Add.le.rewrite(Nat.add(left,d),Nat.add(high,x),Nat.add(right,d),combine(r,x,y,w,d,k,b,lo),ordered)
  +done = le.right(Nat.add(high,x),Nat.add(right,d),Nat.add(sum,x),cycle(x,Nat.mul(r,a),d),reordered)
  tail.case(Nat.is_lt(a,Nat.add(b,k)),r,a,Nat.add(b,k),d,dd,{==},cancel.le(high,sum,x,done))

def fold(+r: Nat,+x: Nat,+y: Nat,+d: Nat,+w: Nat,+k: Nat,+a: Nat,+b: Nat,+o: Nat,
  lo: {Nat.add(d,Nat.add(y,w)) == Nat.add(x,Nat.mul(r,k)) : Nat},
  hi: {Nat.add(Nat.add(o,b),k) == a : Nat}) ->
  {Nat.add(Nat.add(Nat.add(d,Nat.mul(r,o)),Nat.add(y,Nat.mul(r,b))),w) == Nat.add(x,Nat.mul(r,a)) : Nat}:
  +ro = Nat.mul(r,o)
  +rb = Nat.mul(r,b)
  +rk = Nat.mul(r,k)
  +rg = Nat.mul(r,Nat.add(o,b))
  +l = Nat.add(d,y)
  +g = Nat.add(ro,rb)
  +s = Nat.add(Nat.add(d,ro),Nat.add(y,rb))
  +t = Nat.add(x,Nat.mul(r,a))
  %Equal.sym(Nat,s,Nat.add(l,g),A.mix(d,ro,y,rb)) : {Nat.add(_,w) == t : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(l,g),w),Nat.add(Nat.add(l,w),g),Add.swap_last(l,g,w)) : {_ == t : Nat}
  %Equal.sym(Nat,Nat.add(l,w),Nat.add(d,Nat.add(y,w)),N.add_assoc(d,y,w)) : {Nat.add(_,g) == t : Nat}
  %Equal.sym(Nat,Nat.add(d,Nat.add(y,w)),Nat.add(x,rk),lo) : {Nat.add(_,g) == t : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(x,rk),g),Nat.add(x,Nat.add(rk,g)),N.add_assoc(x,rk,g)) : {_ == t : Nat}
  %Equal.sym(Nat,Nat.add(rk,g),Nat.add(g,rk),N.add_comm(rk,g)) : {Nat.add(x,_) == t : Nat}
  %N.mul_add(r,o,b) : {Nat.add(x,Nat.add(_,rk)) == t : Nat}
  %N.mul_add(r,Nat.add(o,b),k) : {Nat.add(x,_) == t : Nat}
  Equal.cong(Nat,Nat,n => Nat.add(x,Nat.mul(r,n)),Nat.add(Nat.add(o,b),k),a,hi)

def nil_side(+r: Nat) -> {Nat.add(0n,Nat.mul(r,0n)) == 0n : Nat}:
  Equal.trans(Nat,Nat.add(0n,Nat.mul(r,0n)),Nat.mul(r,0n),0n,N.zero_add(Nat.mul(r,0n)),N.mul_zero(r))

def dec.tail(+r: Nat,+x: Nat,+w: Nat,+d: Nat,+k: Nat,+a: Nat,dd: N.lt(d,r),
  lo: {Nat.add(d,Nat.add(0n,w)) == Nat.add(x,Nat.mul(r,k)) : Nat},h: N.le(w,Nat.add(x,Nat.mul(r,a)))) ->
  N.le(k,a):
  +left = Nat.add(0n,Nat.mul(r,0n))
  +right = Nat.add(x,Nat.mul(r,a))
  +zero = Equal.trans(Nat,Nat.add(left,w),Nat.add(0n,w),w,
    Equal.cong(Nat,Nat,v => Nat.add(v,w),left,0n,nil_side(r)),N.zero_add(w))
  +h0 = Add.le.rewrite(w,Nat.add(left,w),right,Equal.sym(Nat,Nat.add(left,w),w,zero),h)
  Add.le.rewrite(Nat.add(0n,k),k,a,N.zero_add(k),tail(r,x,0n,w,d,k,a,0n,dd,lo,h0))

def dec.fold(+r: Nat,+x: Nat,+d: Nat,+w: Nat,+k: Nat,+a: Nat,+o: Nat,
  lo: {Nat.add(d,Nat.add(0n,w)) == Nat.add(x,Nat.mul(r,k)) : Nat},hi: {Nat.add(o,k) == a : Nat}) ->
  {Nat.add(Nat.add(d,Nat.mul(r,o)),w) == Nat.add(x,Nat.mul(r,a)) : Nat}:
  +left = Nat.add(d,Nat.mul(r,o))
  +right = Nat.add(x,Nat.mul(r,a))
  +nil = Nat.add(0n,Nat.mul(r,0n))
  +extended = Nat.add(left,nil)
  +id = Equal.trans(Nat,extended,Nat.add(left,0n),left,
    Equal.cong(Nat,Nat,n => Nat.add(left,n),nil,0n,nil_side(r)),N.add_zero(left))
  +upper = Equal.trans(Nat,Nat.add(Nat.add(o,0n),k),Nat.add(o,k),a,
    Equal.cong(Nat,Nat,n => Nat.add(n,k),Nat.add(o,0n),o,N.add_zero(o)),hi)
  Equal.trans(Nat,Nat.add(left,w),Nat.add(extended,w),right,
    Equal.cong(Nat,Nat,n => Nat.add(n,w),left,extended,Equal.sym(Nat,extended,left,id)),fold(r,x,0n,d,w,k,a,0n,o,lo,upper))
