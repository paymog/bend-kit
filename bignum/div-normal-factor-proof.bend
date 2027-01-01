import Base
import ./add-limbs-proof.bend as A
import ./div-estimate-proof.bend as E
import ./div-window-proof.bend as W
import ./div-prefix-proof.bend as P
import ./div-scale-proof.bend as S
import ./sub-model-proof.bend as Sub
import bend-mathlib@0.8.0.0/nat.bend as N

def right.succ(+x: Nat,+y: Nat) -> {Nat.mul(x,1n+y) == Nat.add(x,Nat.mul(x,y)) : Nat}:
  Equal.trans(Nat,Nat.mul(x,1n+y),Nat.add(Nat.mul(x,y),x),Nat.add(x,Nat.mul(x,y)),N.mul_succ(x,y),N.add_comm(Nat.mul(x,y),x))

def factor.pos(+r: Nat,+v: Nat,room: N.lt(v,r)) -> N.lt(0n,Nat.div(r,1n+v)):
  +b : Nat = 1n+v
  +le = N.succ_le_of_lt(v,r,room)
  +one = E.le.quot(1n,r,b,{==},A.le.rewrite(b,Nat.mul(1n,b),r,Equal.sym(Nat,Nat.mul(1n,b),b,N.one_mul(b)),le))
  N.lt_of_succ_le(0n,Nat.div(r,b),one)

def factor.room(+r: Nat,+v: Nat,hr: N.lt(0n,r),hv: N.lt(0n,v)) -> N.lt(Nat.div(r,1n+v),r):
  +b : Nat = 1n+v
  +n = Nat.mul(r,v)
  +m = Nat.add(r,n)
  +bound = S.lt.right(r,m,Nat.mul(r,b),Equal.sym(Nat,Nat.mul(r,b),m,right.succ(r,v)),A.add.pos(r,n,P.product.pos(r,v,hr,hv)))
  W.div.bound(b,r,r,bound)

def even.le(+h: Nat,+a: Nat,e: N.lt(Nat.mul(2n,h),Nat.mul(2n,1n+a))) -> N.le(Nat.mul(2n,h),Nat.mul(2n,a)):
  +left = Nat.mul(2n,h)
  +step : N.lt(Nat.mul(h,2n),Nat.mul(1n+a,2n)) =
    (%N.mul_comm(2n,h) : N.lt(_,Nat.mul(1n+a,2n)); %N.mul_comm(2n,1n+a) : N.lt(left,_); e)
  N.mul_le_mul_left(h,a,2n,N.le_of_lt_succ(h,a,N.lt_of_mul_lt_mul_right(h,1n+a,2n,step)))

def add.le.mul(+a: Nat,+b: Nat) -> N.le(Nat.add(2n+a,2n+b),Nat.mul(2n+a,2n+b)):
  +f : Nat = 2n+a
  +v : Nat = 2n+b
  +g : Nat = 1n+a
  +gv = Nat.mul(g,v)
  +g2 = Nat.mul(g,2n)
  +gg = Nat.add(g,g)
  +fg = Nat.add(v,gv)
  +up = N.le_add_right(a,a)
  +sum : N.le(f,gg) = (%Equal.sym(Nat,Nat.add(a,1n+a),1n+Nat.add(a,a),N.add_succ(a,a)) : N.le(f,1n+_); up)
  +dup = Equal.trans(Nat,g2,Nat.mul(2n,g),gg,N.mul_comm(g,2n),A.twice(g))
  +low = N.le_trans(f,g2,gv,(%Equal.sym(Nat,g2,gg,dup) : N.le(f,_); sum),N.mul_le_mul_left(2n,v,g,N.le_add_right(2n,b)))
  %N.add_comm(v,f) : N.le(_,fg)
  N.add_le_add_left(f,gv,v,low)

def upper.next(+f: Nat,+v: Nat) -> {Nat.mul(1n+f,1n+v) == 1n+Nat.add(Nat.add(f,v),Nat.mul(f,v)) : Nat}:
  +fv = Nat.mul(f,v)
  +t = Nat.mul(f,1n+v)
  +mid = Nat.add(v,Nat.add(f,fv))
  +next = Nat.add(Nat.add(v,f),fv)
  Equal.cong(Nat,Nat,n => 1n+n,Nat.add(v,t),Nat.add(Nat.add(f,v),fv),
    Equal.trans(Nat,Nat.add(v,t),mid,Nat.add(Nat.add(f,v),fv),Equal.cong(Nat,Nat,n => Nat.add(v,n),t,Nat.add(f,fv),right.succ(f,v)),
      Equal.trans(Nat,mid,next,Nat.add(Nat.add(f,v),fv),Equal.sym(Nat,next,mid,N.add_assoc(v,f,fv)),
        Equal.cong(Nat,Nat,n => Nat.add(n,fv),Nat.add(v,f),Nat.add(f,v),N.add_comm(v,f)))))

def enough(+h: Nat,+f: Nat,+v: Nat,pf: N.lt(0n,f),pv: N.lt(0n,v),strict: N.lt(Nat.mul(2n,h),Nat.mul(1n+f,1n+v))) ->
  N.le(Nat.mul(2n,h),Nat.mul(2n,Nat.mul(f,v))):
  match f v:
    case 0n z: Empty.absurd(N.le(Nat.mul(2n,h),Nat.mul(2n,Nat.mul(0n,z))),N.lt_zero(0n)(pf))
    case 1n+a 0n: Empty.absurd(N.le(Nat.mul(2n,h),Nat.mul(2n,Nat.mul(1n+a,0n))),N.lt_zero(0n)(pv))
    case 1n 1n+ +b:
      +v0 : Nat = 1n+b
      %Equal.sym(Nat,Nat.mul(1n,v0),v0,N.one_mul(v0)) : N.le(Nat.mul(2n,h),Nat.mul(2n,_))
      even.le(h,v0,strict)
    case 2n+ +a 1n:
      +f0 : Nat = 2n+a
      +ff : Nat = 1n+f0
      +e = N.mul_comm(ff,2n)
      +pr = S.lt.right(Nat.mul(2n,h),Nat.mul(ff,2n),Nat.mul(2n,ff),e,strict)
      %Equal.sym(Nat,Nat.mul(f0,1n),f0,N.mul_one(f0)) : N.le(Nat.mul(2n,h),Nat.mul(2n,_))
      even.le(h,f0,pr)
    case 2n+ +a 2n+ +b:
      +f0 : Nat = 2n+a
      +v0 : Nat = 2n+b
      +p = Nat.mul(f0,v0)
      +sum = Nat.add(f0,v0)
      +lhs = Nat.mul(2n,h)
      +hi = Nat.mul(1n+f0,1n+v0)
      +next : Nat = 1n+Nat.add(sum,p)
      +lt = S.lt.right(lhs,hi,next,upper.next(f0,v0),strict)
      N.le_trans(lhs,Nat.add(sum,p),Nat.mul(2n,p),N.le_of_lt_succ(lhs,Nat.add(sum,p),lt),
        Sub.le.right(Nat.add(sum,p),Nat.add(p,p),Nat.mul(2n,p),Equal.sym(Nat,Nat.mul(2n,p),Nat.add(p,p),A.twice(p)),
          N.add_le_add_right(sum,p,p,add.le.mul(a,b))))

def upper(+b: Nat,+x: Nat,+q: Nat,w: W.Quotient<b,x,q>) -> N.lt(x,Nat.mul(1n+q,b)):
  W.Quotient{_,hi} = w
  hi

def factor.half(+r: Nat,+half: Nat,+v: Nat,+even: {r == Nat.mul(2n,half) : Nat},rv: N.lt(v,r),hv: N.lt(0n,v)) ->
  N.le(r,Nat.mul(2n,Nat.mul(Nat.div(r,1n+v),v))):
  +b : Nat = 1n+v
  +f = Nat.div(r,b)
  +hi = Nat.mul(1n+f,b)
  %Equal.sym(Nat,r,Nat.mul(2n,half),even) : N.le(_,Nat.mul(2n,Nat.mul(f,v)))
  enough(half,f,v,factor.pos(r,v,rv),hv,(%even : N.lt(_,hi); upper(b,r,f,W.from.div(b,r,{==}))))
