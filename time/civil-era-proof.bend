import Base
import ./civil-year-proof.bend as Y
import ./duration-carry-proof.bend as A
import bend-mathlib@0.8.0.0/nat.bend as N

def spread(+k: Nat,+c: Nat,+q: Nat,e: {k == Nat.add(Nat.mul(25n,c),q) : Nat}) -> {k == Nat.add(Nat.add(Nat.mul(24n,c),q),c) : Nat}:
  +v = Nat.mul(24n,c)
  Equal.trans(Nat,k,Nat.add(Nat.add(c,v),q),Nat.add(Nat.add(v,q),c),e,
    Equal.trans(Nat,Nat.add(Nat.add(c,v),q),Nat.add(Nat.add(v,c),q),Nat.add(Nat.add(v,q),c),
      Y.add.left(q,Nat.add(c,v),Nat.add(v,c),N.add_comm(c,v)),A.swap_tail(v,c,q)))

def sub.c(+k: Nat,+c: Nat,+q: Nat,e: {k == Nat.add(Nat.mul(25n,c),q) : Nat}) -> {Nat.sub(k,c) == Nat.add(Nat.mul(24n,c),q) : Nat}:
  +r = Nat.add(Nat.mul(24n,c),q)
  Equal.trans(Nat,Nat.sub(k,c),Nat.sub(Nat.add(r,c),c),r,
    Equal.cong(Nat,Nat,v => Nat.sub(v,c),k,Nat.add(r,c),spread(k,c,q,e)),N.add_sub_cancel(r,c))

def cycle.room(+k: Nat,+c: Nat,+q: Nat,hc: N.lt(c,4n),hq: N.lt(q,25n),e: {k == Nat.add(Nat.mul(25n,c),q) : Nat}) -> N.le(Nat.sub(k,c),96n):
  %Equal.sym(Nat,Nat.sub(k,c),Nat.add(Nat.mul(24n,c),q),sub.c(k,c,q,e)) : N.le(_,96n)
  N.add_le_add(Nat.mul(24n,c),q,72n,24n,N.mul_le_mul_left(c,3n,24n,N.le_of_lt_succ(c,3n,hc)),N.le_of_lt_succ(q,24n,hq))

def cycle.consistent(+k: Nat,+c: Nat,+q: Nat,e: {k == Nat.add(Nat.mul(25n,c),q) : Nat}) -> N.le(c,k):
  +r = Nat.add(Nat.mul(24n,c),q)
  %Equal.sym(Nat,k,Nat.add(r,c),spread(k,c,q,e)) : N.le(c,_)
  N.le_add_left(c,r)

def scaled.comp(+block: Nat,+unit: Nat,+k: Nat,+j: Nat) ->
  {Nat.add(Nat.mul(A.pack(block,k,j),unit),k) == Nat.add(Nat.mul(1n+Nat.mul(block,unit),k),Nat.mul(j,unit)) : Nat}:
  +m = Nat.mul(block,k)
  +w = Nat.mul(j,unit)
  +x = Nat.mul(m,unit)
  +a = Nat.mul(block,unit)
  +b = Nat.mul(a,k)
  +c = Nat.mul(1n+a,k)
  +eq = Equal.trans(Nat,x,Nat.mul(block,Nat.mul(k,unit)),b,N.mul_assoc(block,k,unit),
    Equal.trans(Nat,Nat.mul(block,Nat.mul(k,unit)),Nat.mul(block,Nat.mul(unit,k)),b,
      Equal.cong(Nat,Nat,v => Nat.mul(block,v),Nat.mul(k,unit),Nat.mul(unit,k),N.mul_comm(k,unit)),N.mul_assoc_sym(block,unit,k)))
  Equal.trans(Nat,Nat.add(Nat.mul(A.pack(block,k,j),unit),k),Nat.add(Nat.add(w,x),k),Nat.add(c,w),
    Y.add.left(k,Nat.mul(A.pack(block,k,j),unit),Nat.add(w,x),N.add_mul(j,m,unit)),
    Equal.trans(Nat,Nat.add(Nat.add(w,x),k),Nat.add(Nat.add(x,k),w),Nat.add(c,w),
      Equal.trans(Nat,Nat.add(Nat.add(w,x),k),Nat.add(Nat.add(x,w),k),Nat.add(Nat.add(x,k),w),
        Y.add.left(k,Nat.add(w,x),Nat.add(x,w),N.add_comm(w,x)),A.swap_tail(x,w,k)),
      Y.add.left(w,Nat.add(x,k),c,Equal.trans(Nat,Nat.add(x,k),Nat.add(b,k),c,Y.add.left(k,x,b,eq),N.succ_mul_sym(a,k)))))

def cycle.split(+y: Nat,+k: Nat,+j: Nat,e: {y == A.pack(4n,k,j) : Nat}) ->
  {Nat.add(Nat.mul(y,365n),k) == Nat.add(Nat.mul(1461n,k),Nat.mul(j,365n)) : Nat}:
  +a = Nat.add(Nat.mul(A.pack(4n,k,j),365n),k)
  +rhs = Nat.add(Nat.mul(1461n,k),Nat.mul(j,365n))
  Equal.trans(Nat,Nat.add(Nat.mul(y,365n),k),a,rhs,
    Equal.cong(Nat,Nat,v => Nat.add(Nat.mul(v,365n),k),y,A.pack(4n,k,j),e),scaled.comp(4n,365n,k,j))

def z.align(+y: Nat,+c: Nat,+k: Nat,+d: Nat,+z: Nat,h: N.le(c,k),
  qc: {Nat.div(y,100n) == c : Nat},qk: {Nat.div(y,4n) == k : Nat},e: {z == Nat.add(Y.start(y),d) : Nat}) ->
  {Nat.add(z,c) == Nat.add(Nat.add(Nat.mul(y,365n),d),k) : Nat}:
  +m = Nat.mul(y,365n)
  +h0 = N.le_trans(c,k,Nat.add(m,k),h,N.le_add_left(k,m))
  +zs = Nat.add(Nat.sub(Nat.add(m,k),c),d)
  +r = Nat.add(Nat.add(m,d),k)
  +s = Nat.add(Nat.add(Nat.sub(Nat.add(m,k),c),c),d)
  +v = Nat.add(Nat.add(m,k),d)
  +ze : {z == zs : Nat} = (%qk : {z == Nat.add(Nat.sub(Nat.add(m,_),c),d) : Nat}; %qc : {z == Nat.add(Nat.sub(Nat.add(m,Nat.div(y,4n)),_),d) : Nat}; e)
  Equal.trans(Nat,Nat.add(z,c),Nat.add(zs,c),r,Y.add.left(c,z,zs,ze),
    Equal.trans(Nat,Nat.add(zs,c),s,r,A.swap_tail(Nat.sub(Nat.add(m,k),c),d,c),
      Equal.trans(Nat,s,v,r,Y.add.left(d,Nat.add(Nat.sub(Nat.add(m,k),c),c),Nat.add(m,k),N.sub_add_cancel(Nat.add(m,k),c,h0)),A.swap_tail(m,k,d))))

def for.block(+y: Nat,+c: Nat,+k: Nat,+d: Nat,+j: Nat,+z: Nat,e: {y == A.pack(4n,k,j) : Nat},
  h: {Nat.add(z,c) == Nat.add(Nat.add(Nat.mul(y,365n),d),k) : Nat}) ->
  {Nat.add(z,c) == Nat.add(Nat.mul(1461n,k),Nat.add(Nat.mul(j,365n),d)) : Nat}:
  +m = Nat.mul(y,365n)
  +t = Nat.mul(1461n,k)
  +v = Nat.mul(j,365n)
  +end = Nat.add(t,Nat.add(v,d))
  Equal.trans(Nat,Nat.add(z,c),Nat.add(Nat.add(m,d),k),end,h,
    Equal.trans(Nat,Nat.add(Nat.add(m,d),k),Nat.add(Nat.add(m,k),d),end,A.swap_tail(m,d,k),
      Equal.trans(Nat,Nat.add(Nat.add(m,k),d),Nat.add(Nat.add(t,v),d),end,
        Y.add.left(d,Nat.add(m,k),Nat.add(t,v),cycle.split(y,k,j,e)),N.add_assoc(t,v,d))))

def century.layout(+block: Nat,+width: Nat,+c: Nat,+q: Nat,+v: Nat,+z: Nat,
  cycle: {Nat.mul(block,25n) == 1n+width : Nat},
  e: {Nat.add(z,c) == Nat.add(Nat.mul(block,Nat.add(Nat.mul(25n,c),q)),v) : Nat}) ->
  {z == A.pack(width,c,Nat.add(Nat.mul(block,q),v)) : Nat}:
  +cb = Nat.mul(block,Nat.mul(25n,c))
  +qb = Nat.mul(block,q)
  +cp = Nat.mul(width,c)
  +cs = Nat.mul(1n+width,c)
  +out = A.pack(width,c,Nat.add(qb,v))
  +e1 = Equal.trans(Nat,cb,Nat.mul(Nat.mul(block,25n),c),cs,N.mul_assoc_sym(block,25n,c),
    Equal.cong(Nat,Nat,w => Nat.mul(w,c),Nat.mul(block,25n),1n+width,cycle))
  +e2 = Equal.trans(Nat,Nat.mul(block,Nat.add(Nat.mul(25n,c),q)),Nat.add(cb,qb),Nat.add(cs,qb),N.mul_add(block,Nat.mul(25n,c),q),
    Y.add.left(qb,cb,cs,e1))
  +l = Nat.add(qb,v)
  +shift = Equal.trans(Nat,Nat.add(Nat.add(Nat.add(c,cp),qb),v),Nat.add(Nat.add(c,cp),l),Nat.add(out,c),
    N.add_assoc(Nat.add(c,cp),qb,v),
    Equal.trans(Nat,Nat.add(Nat.add(c,cp),l),Nat.add(l,Nat.add(c,cp)),Nat.add(out,c),N.add_comm(Nat.add(c,cp),l),
      Equal.trans(Nat,Nat.add(l,Nat.add(c,cp)),Nat.add(Nat.add(l,c),cp),Nat.add(out,c),N.add_assoc_sym(l,c,cp),A.swap_tail(l,c,cp))))
  +rhs = Nat.add(Nat.add(cs,qb),v)
  +fin = Equal.trans(Nat,Nat.add(z,c),rhs,Nat.add(out,c),
    Equal.trans(Nat,Nat.add(z,c),Nat.add(Nat.mul(block,Nat.add(Nat.mul(25n,c),q)),v),rhs,e,
      Y.add.left(v,Nat.mul(block,Nat.add(Nat.mul(25n,c),q)),Nat.add(cs,qb),e2)),
    Equal.trans(Nat,rhs,Nat.add(Nat.add(Nat.add(c,cp),qb),v),Nat.add(out,c),{==},shift))
  Y.add.cancel(z,out,c,fin)
