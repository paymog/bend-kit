import Base
import ./civil-quotient-proof.bend as Q
import ./civil-year-proof.bend as Y
import ./civil-cycle-proof.bend as C
import ./duration-carry-proof.bend as A
import bend-mathlib@0.8.0.0/nat.bend as N

def compound(+a: Nat,+b: Nat,+k: Nat,+q: Nat,+r: Nat,+j: Nat,e: {a == Nat.mul(b,k) : Nat}) ->
  {A.pack(a,q,A.pack(b,r,j)) == A.pack(b,Nat.add(Nat.mul(k,q),r),j) : Nat}:
  +x = Nat.mul(b,r)
  +y = Nat.mul(a,q)
  +z = Nat.mul(b,Nat.mul(k,q))
  +c = Nat.mul(b,Nat.add(Nat.mul(k,q),r))
  +m = Equal.trans(Nat,Nat.add(x,y),Nat.add(x,z),c,
    Y.add.right(x,y,z,Equal.trans(Nat,y,Nat.mul(Nat.mul(b,k),q),z,Equal.cong(Nat,Nat,u => Nat.mul(u,q),a,Nat.mul(b,k),e),N.mul_assoc(b,k,q))),
    Equal.trans(Nat,Nat.add(x,z),Nat.add(z,x),c,N.add_comm(x,z),N.mul_add_sym(b,Nat.mul(k,q),r)))
  Equal.trans(Nat,A.pack(a,q,A.pack(b,r,j)),Nat.add(j,Nat.add(x,y)),A.pack(b,Nat.add(Nat.mul(k,q),r),j),
    N.add_assoc(j,x,y),Y.add.right(j,Nat.add(x,y),c,m))

def unpack(+n: Nat,+b: Nat) -> {n == A.pack(1n+b,Nat.div(n,1n+b),Nat.mod(n,1n+b)) : Nat}:
  +q = Nat.div(n,1n+b)
  +r = Nat.mod(n,1n+b)
  +a = Nat.mul(q,1n+b)
  +c = Nat.mul(1n+b,q)
  Equal.trans(Nat,n,Nat.add(a,r),Nat.add(r,c),N.div_mod_eq_sym(n,b),
    Equal.trans(Nat,Nat.add(a,r),Nat.add(r,a),Nat.add(r,c),N.add_comm(a,r),Y.add.right(r,a,c,N.mul_comm(q,1n+b))))

type Parts<-y: Nat> is Data:
  Parts{century: Nat, quad: Nat, year: Nat, century_bound: N.lt(century,4n), quad_bound: N.lt(quad,25n), year_bound: N.lt(year,4n),
    hundred: {Nat.div(y,100n) == century : Nat}, quarter: {Nat.div(y,4n) == Nat.add(Nat.mul(25n,century),quad) : Nat},
    packed: {y == A.pack(100n,century,A.pack(4n,quad,year)) : Nat},
    local_quad: {Nat.div(Nat.mod(y,100n),4n) == quad : Nat}, last_year: {Nat.mod(y,4n) == year : Nat}}

def parts.at(+y: Nat,+c: Nat,+q: Nat,+j: Nat,hc: N.lt(c,4n),hq: N.lt(q,25n),+hj: N.lt(j,4n),
  hundred: {Nat.div(y,100n) == c : Nat},+packed: {y == A.pack(100n,c,A.pack(4n,q,j)) : Nat},
  quad: {Nat.div(Nat.mod(y,100n),4n) == q : Nat}) -> Parts<y>:
  +k = Nat.add(Nat.mul(25n,c),q)
  +direct = Equal.trans(Nat,y,A.pack(100n,c,A.pack(4n,q,j)),A.pack(4n,k,j),packed,compound(100n,4n,25n,c,q,j,{==}))
  +rest = Equal.trans(Nat,Nat.mod(y,4n),Nat.mod(A.pack(4n,k,j),4n),j,
    Equal.cong(Nat,Nat,v => Nat.mod(v,4n),y,A.pack(4n,k,j),direct),A.remainder(4n,k,j,hj))
  Parts{c,q,j,hc,hq,hj,hundred,C.quotient.at(4n,k,j,y,direct,hj),packed,quad,rest}

def parts(+y: Nat,h: N.lt(y,400n)) -> Parts<y>:
  +c = Nat.div(y,100n)
  +r = Nat.mod(y,100n)
  +q = Nat.div(r,4n)
  +j = Nat.mod(r,4n)
  +e = Equal.trans(Nat,y,A.pack(100n,c,r),A.pack(100n,c,A.pack(4n,q,j)),unpack(y,99n),
    Equal.cong(Nat,Nat,v => A.pack(100n,c,v),r,A.pack(4n,q,j),unpack(r,3n)))
  parts.at(y,c,q,j,Q.upper(99n,y,4n,h),Q.upper(3n,r,25n,N.mod_lt(y,99n)),N.mod_lt(r,3n),{==},e,{==})
