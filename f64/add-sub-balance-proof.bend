import Base
import ./decimal-sub-proof.bend as Sub
import bend-mathlib@0.8.0.0/nat.bend as N

def Relation(+x: Nat,+y: Nat,+z: Nat,+borrow: Nat,+capacity: Nat) -> Data:
  {Nat.add(x,Nat.mul(borrow,capacity)) == Nat.add(y,z) : Nat}

def swap_last(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(Nat.add(a,b),c) == Nat.add(Nat.add(a,c),b) : Nat}:
  +ab = Nat.add(Nat.add(a,b),c)
  +bc = Nat.add(a,Nat.add(b,c))
  +cb = Nat.add(a,Nat.add(c,b))
  +ac = Nat.add(Nat.add(a,c),b)
  Equal.trans(Nat,ab,bc,ac,N.add_assoc(a,b,c),Equal.trans(Nat,bc,cb,ac,
    Equal.cong(Nat,Nat,t => Nat.add(a,t),Nat.add(b,c),Nat.add(c,b),N.add_comm(b,c)),Equal.sym(Nat,ac,cb,N.add_assoc(a,c,b))))

def shuffle(+a: Nat,+b: Nat,+c: Nat,+d: Nat) -> {Nat.add(Nat.add(a,b),Nat.add(c,d)) == Nat.add(Nat.add(a,c),Nat.add(b,d)) : Nat}:
  +x = Nat.add(Nat.add(a,b),Nat.add(c,d))
  +y = Nat.add(a,Nat.add(b,Nat.add(c,d)))
  +z = Nat.add(a,Nat.add(c,Nat.add(b,d)))
  +w = Nat.add(Nat.add(a,c),Nat.add(b,d))
  Equal.trans(Nat,x,y,w,N.add_assoc(a,b,Nat.add(c,d)),Equal.trans(Nat,y,z,w,
    Equal.cong(Nat,Nat,t => Nat.add(a,t),Nat.add(b,Nat.add(c,d)),Nat.add(c,Nat.add(b,d)),
      Equal.trans(Nat,Nat.add(b,Nat.add(c,d)),Nat.add(c,Nat.add(d,b)),Nat.add(c,Nat.add(b,d)),Sub.rotate(b,c,d),
        Equal.cong(Nat,Nat,t => Nat.add(c,t),Nat.add(d,b),Nat.add(b,d),N.add_comm(d,b)))),
    Equal.sym(Nat,w,z,N.add_assoc(a,c,Nat.add(b,d)))))

def assemble(+a: Nat,+b: Nat,+c: Nat,+u: Nat,+v: Nat,+w: Nat,+incoming: Nat,+next: Nat,
    hi: {Nat.add(a,next) == Nat.add(Nat.add(b,c),incoming) : Nat},lo: {Nat.add(u,incoming) == Nat.add(v,w) : Nat}) ->
    {Nat.add(Nat.add(a,u),next) == Nat.add(Nat.add(b,v),Nat.add(c,w)) : Nat}:
  +x = Nat.add(Nat.add(a,u),next)
  +s = Nat.add(Nat.add(a,next),u)
  +t = Nat.add(Nat.add(Nat.add(b,c),incoming),u)
  +m = Nat.add(Nat.add(b,c),Nat.add(u,incoming))
  +n = Nat.add(Nat.add(b,c),Nat.add(v,w))
  +y = Nat.add(Nat.add(b,v),Nat.add(c,w))
  +cross = Equal.trans(Nat,t,Nat.add(Nat.add(Nat.add(b,c),u),incoming),m,swap_last(Nat.add(b,c),incoming,u),N.add_assoc(Nat.add(b,c),u,incoming))
  Equal.trans(Nat,x,s,y,swap_last(a,u,next),
    Equal.trans(Nat,s,t,y,Equal.cong(Nat,Nat,j => Nat.add(j,u),Nat.add(a,next),Nat.add(Nat.add(b,c),incoming),hi),
      Equal.trans(Nat,t,m,y,cross,Equal.trans(Nat,m,n,y,Equal.cong(Nat,Nat,j => Nat.add(Nat.add(b,c),j),Nat.add(u,incoming),Nat.add(v,w),lo),shuffle(b,c,v,w)))))

def lift(+base: Nat,+cap: Nat,+a: Nat,+b: Nat,+c: Nat,+x: Nat,+y: Nat,+z: Nat,+incoming: Nat,+next: Nat,
    hi: {Nat.add(a,Nat.mul(next,base)) == Nat.add(Nat.add(b,incoming),c) : Nat},lo: Relation(x,y,z,incoming,cap)) ->
    Relation(Nat.add(Nat.mul(a,cap),x),Nat.add(Nat.mul(b,cap),y),Nat.add(Nat.mul(c,cap),z),next,Nat.mul(base,cap)):
  +j = Nat.mul(next,base)
  +k = Nat.mul(next,Nat.mul(base,cap))
  +aa = Nat.mul(a,cap)
  +bb = Nat.mul(b,cap)
  +cc = Nat.mul(c,cap)
  +r = Nat.mul(incoming,cap)
  +q = Nat.mul(j,cap)
  +w = Nat.add(Nat.add(bb,cc),r)
  +p = Nat.mul(Nat.add(Nat.add(b,incoming),c),cap)
  +s = Nat.add(Nat.add(bb,r),cc)
  +dist = Equal.trans(Nat,p,Nat.add(Nat.mul(Nat.add(b,incoming),cap),cc),s,N.add_mul(Nat.add(b,incoming),c,cap),
    Equal.cong(Nat,Nat,t => Nat.add(t,cc),Nat.mul(Nat.add(b,incoming),cap),Nat.add(bb,r),N.add_mul(b,incoming,cap)))
  +split = Equal.trans(Nat,Nat.add(aa,q),Nat.mul(Nat.add(a,j),cap),w,Equal.sym(Nat,Nat.mul(Nat.add(a,j),cap),Nat.add(aa,q),N.add_mul(a,j,cap)),
    Equal.trans(Nat,Nat.mul(Nat.add(a,j),cap),p,w,Equal.cong(Nat,Nat,t => Nat.mul(t,cap),Nat.add(a,j),Nat.add(Nat.add(b,incoming),c),hi),
      Equal.trans(Nat,p,s,w,dist,swap_last(bb,r,cc))))
  %N.mul_assoc(next,base,cap) : {Nat.add(Nat.add(aa,x),_) == Nat.add(Nat.add(bb,y),Nat.add(cc,z)) : Nat}
  assemble(aa,bb,cc,x,y,z,r,q,split,lo)

def zero(+x: Nat,+y: Nat,+z: Nat,+cap: Nat,bal: Relation(x,y,z,0n,cap)) -> {x == Nat.add(y,z) : Nat}:
  Equal.trans(Nat,x,Nat.add(x,0n),Nat.add(y,z),Equal.sym(Nat,Nat.add(x,0n),x,N.add_zero(x)),bal)

def no_wrap(+x: Nat,+y: Nat,+z: Nat,+cap: Nat,b: Nat,bit: N.le(b,1n),order: N.le(y,x),fit: N.lt(z,cap),bal: Relation(x,y,z,b,cap)) ->
    {x == Nat.add(y,z) : Nat}:
  match b:
    case 0n: zero(x,y,z,cap,bal)
    case 1n+ +p:
      +p0 = N.le_antisymm(p,0n,N.le_of_succ_le_succ(p,0n,bit),N.zero_le(p))
      +one : {1n+p == 1n : Nat} = Equal.cong(Nat,Nat,n => 1n+n,p,0n,p0)
      +eq : {Nat.add(x,cap) == Nat.add(y,z) : Nat} = (
        %N.one_mul(cap) : {Nat.add(x,_) == Nat.add(y,z) : Nat};
        %Equal.cong(Nat,Nat,u => Nat.mul(u,cap),1n+p,1n,one) : {Nat.add(x,_) == Nat.add(y,z) : Nat}; bal)
      +small = N.add_lt_add_left(z,cap,y,fit)
      +large = N.add_le_add_right(y,x,cap,order)
      +bad = N.lt_of_lt_of_le(Nat.add(y,z),Nat.add(y,cap),Nat.add(x,cap),small,large)
      Empty.absurd({x == Nat.add(y,z) : Nat},N.lt_irrefl(Nat.add(y,z))((%eq : N.lt(Nat.add(y,z),_); bad)))
