import Base
import ./add-sub-balance-proof.bend as B
import ./decimal-sub-proof.bend as Sub
import bend-mathlib@0.8.0.0/nat.bend as N

def source(+q: Nat,+d: Nat,+r: Nat) -> Nat: Nat.add(Nat.mul(q,d),r)

def plus(+a: Nat,+q: Nat,+d: Nat,+r: Nat,+b: Nat,+t: Nat,
    tail: {source(q,d,r) == b : Nat},head: {t == Nat.add(a,q) : Nat}) -> {source(t,d,r) == Nat.add(Nat.mul(a,d),b) : Nat}:
  +x = Nat.mul(a,d)
  +y = Nat.mul(q,d)
  +z = Nat.add(a,q)
  +old = source(t,d,r)
  +mid = Nat.add(Nat.mul(z,d),r)
  +split = Nat.add(Nat.add(x,y),r)
  +new = Nat.add(x,b)
  Equal.trans(Nat,old,mid,new,Equal.cong(Nat,Nat,t0 => source(t0,d,r),t,z,head),
    Equal.trans(Nat,mid,split,new,Equal.cong(Nat,Nat,u => Nat.add(u,r),Nat.mul(z,d),Nat.add(x,y),N.add_mul(a,q,d)),
      Equal.trans(Nat,split,Nat.add(x,source(q,d,r)),new,N.add_assoc(x,y,r),Equal.cong(Nat,Nat,u => Nat.add(x,u),source(q,d,r),b,tail))))

def exact_sub(+a: Nat,+q: Nat,+d: Nat,+b: Nat,+t: Nat,
    tail: {source(q,d,0n) == b : Nat},head: {a == Nat.add(q,t) : Nat}) -> {Nat.add(b,source(t,d,0n)) == Nat.mul(a,d) : Nat}:
  +q0 = Nat.mul(q,d)
  +t0 = Nat.mul(t,d)
  +n = Nat.add(q,t)
  +out = Nat.mul(a,d)
  +l = Nat.add(b,source(t,d,0n))
  +r = Nat.add(q0,t0)
  +eq = Equal.trans(Nat,q0,source(q,d,0n),b,Equal.sym(Nat,source(q,d,0n),q0,N.add_zero(q0)),tail)
  Equal.trans(Nat,l,Nat.add(b,t0),out,Equal.cong(Nat,Nat,u => Nat.add(b,u),source(t,d,0n),t0,N.add_zero(t0)),
    Equal.trans(Nat,Nat.add(b,t0),r,out,Equal.cong(Nat,Nat,u => Nat.add(u,t0),b,q0,Equal.sym(Nat,q0,b,eq)),
      Equal.trans(Nat,r,Nat.mul(n,d),out,Equal.sym(Nat,Nat.mul(n,d),r,N.add_mul(q,t,d)),
        Equal.cong(Nat,Nat,u => Nat.mul(u,d),n,a,Equal.sym(Nat,a,n,head)))))

def borrowed_sub(+a: Nat,+q: Nat,+d: Nat,+r: Nat,+b: Nat,+t: Nat,+v: Nat,+s: Nat,
    tail: {source(q,d,r) == b : Nat},head: {a == Nat.add(q,s) : Nat},borrow: {s == Nat.add(1n,t) : Nat},complement: {Nat.add(r,v) == d : Nat}) ->
    {Nat.add(b,source(t,d,v)) == Nat.mul(a,d) : Nat}:
  +q0 = Nat.mul(q,d)
  +t0 = Nat.mul(t,d)
  +u = Nat.add(q,t)
  +j = Nat.add(Nat.add(q0,t0),d)
  +lhs = Nat.add(b,source(t,d,v))
  +mid = Nat.add(source(q,d,r),source(t,d,v))
  +cross = Nat.add(Nat.add(q0,t0),Nat.add(r,v))
  +out = Nat.mul(a,d)
  +target = Nat.add(q,Nat.add(1n,t))
  +n = Nat.add(u,1n)
  +eq0 = Equal.trans(Nat,a,Nat.add(q,s),target,head,Equal.cong(Nat,Nat,k => Nat.add(q,k),s,Nat.add(1n,t),borrow))
  +eq1 = Equal.trans(Nat,target,Nat.add(q,Nat.add(t,1n)),n,
    Equal.cong(Nat,Nat,k => Nat.add(q,k),Nat.add(1n,t),Nat.add(t,1n),N.add_comm(1n,t)),Equal.sym(Nat,n,Nat.add(q,Nat.add(t,1n)),N.add_assoc(q,t,1n)))
  +eq2 = Equal.trans(Nat,Nat.mul(n,d),Nat.add(Nat.mul(u,d),Nat.mul(1n,d)),j,N.add_mul(u,1n,d),
    Equal.trans(Nat,Nat.add(Nat.mul(u,d),Nat.mul(1n,d)),Nat.add(Nat.add(q0,t0),Nat.mul(1n,d)),j,
      Equal.cong(Nat,Nat,k => Nat.add(k,Nat.mul(1n,d)),Nat.mul(u,d),Nat.add(q0,t0),N.add_mul(q,t,d)),
      Equal.cong(Nat,Nat,k => Nat.add(Nat.add(q0,t0),k),Nat.mul(1n,d),d,N.one_mul(d))))
  Equal.trans(Nat,lhs,mid,out,Equal.cong(Nat,Nat,k => Nat.add(k,source(t,d,v)),b,source(q,d,r),Equal.sym(Nat,source(q,d,r),b,tail)),
    Equal.trans(Nat,mid,cross,out,B.shuffle(q0,r,t0,v),
      Equal.trans(Nat,cross,j,out,Equal.cong(Nat,Nat,k => Nat.add(Nat.add(q0,t0),k),Nat.add(r,v),d,complement),
        Equal.trans(Nat,j,Nat.mul(n,d),out,Equal.sym(Nat,Nat.mul(n,d),j,eq2),
          Equal.cong(Nat,Nat,k => Nat.mul(k,d),n,a,Equal.sym(Nat,a,n,Equal.trans(Nat,a,target,n,eq0,eq1)))))))

def difference(+a: Nat,+b: Nat,+c: Nat,ordered: N.le(b,a),whole: {Nat.add(b,c) == a : Nat}) -> {c == Nat.sub(a,b) : Nat}:
  +s = Nat.sub(a,b)
  +eq = Equal.trans(Nat,Nat.add(b,c),a,Nat.add(b,s),whole,
    Equal.trans(Nat,a,Nat.add(s,b),Nat.add(b,s),Equal.sym(Nat,Nat.add(s,b),a,N.sub_add_cancel(a,b,ordered)),N.add_comm(s,b)))
  Sub.cancel(b,c,s,eq)
