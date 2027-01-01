import Base
import ./civil-year-proof.bend as Y
import ./civil-cycle-proof.bend as C
import ./civil-layout-proof.bend as P
import ./civil-block-proof.bend as B
import ./civil-era-proof.bend as E
import ./duration-carry-proof.bend as A
import bend-mathlib@0.8.0.0/nat.bend as N

type Decoded<-y: Nat,-z: Nat> is Data:
  Decoded{within: N.lt(z,146097n), year: {Y.decode(z) == y : Nat}}

def verify(+y: Nat,+d: Nat,+k: Nat,+c: Nat,+z: Nat,cent: C.Century<36524n,146096n,z,c>,quad: C.Block<1460n,k,z,d>,
  eq: {Nat.add(z,c) == Nat.add(Nat.add(Nat.mul(y,365n),d),k) : Nat}) -> Decoded<y,z>:
  C.Century{extra,below,ce,ee} = cent
  C.Block{+step,qe,ok,small} = quad
  Decoded{below,Y.year(y,Nat.sub(d,step),z,small,Y.correct(y,d,k,c,step,extra,z,eq,qe,ce,ee,ok))}

def exceptional(+w: Nat,+end: Nat,+c: Nat,+z: Nat,
  p: N.lt(0n,w),one: {c == 3n : Nat},+e: {z == end : Nat},final: {Nat.mul(w,4n) == end : Nat}) -> C.Century<w,end,z,c>:
  +same = Equal.trans(Nat,z,end,Nat.mul(w,4n),e,Equal.sym(Nat,Nat.mul(w,4n),end,final))
  %Equal.sym(Nat,c,3n,one) : C.Century<w,end,z,_>
  %e : C.Century<w,_,z,3n>
  C.century.last(w,z,p,same)

def century.case(ok: Bool,+w: Nat,+last: Nat,+c: Nat,+r: Nat,+z: Nat,e: {Nat.is_lt(r,w) == ok : Bool},hc: N.lt(c,4n),hr: N.le(r,w),
  pack: {z == A.pack(w,c,r) : Nat},+size: {Nat.mul(w,4n) == 1n+last : Nat},pos: N.lt(0n,w),
  leap: {r == w : Nat} -> {c == 3n : Nat}) -> C.Century<w,1n+last,z,c>:
  match ok:
    case True{}: C.century.common(w,last,c,r,z,e,hc,pack,size)
    case False{}:
      +same = N.le_antisymm(r,w,hr,N.le_of_not_lt(r,w,e))
      +endc = leap(same)
      +z1 = Equal.trans(Nat,z,A.pack(w,c,r),A.pack(w,3n,w),pack,
        Equal.trans(Nat,A.pack(w,c,r),A.pack(w,c,w),A.pack(w,3n,w),Y.add.left(Nat.mul(w,c),r,w,same),
          Equal.cong(Nat,Nat,v => A.pack(w,v,w),c,3n,endc)))
      +z2 = Equal.trans(Nat,z,A.pack(w,3n,w),1n+last,z1,
        Equal.trans(Nat,A.pack(w,3n,w),Nat.mul(w,4n),1n+last,
          Equal.trans(Nat,A.pack(w,3n,w),Nat.add(Nat.mul(w,3n),w),Nat.mul(w,4n),N.add_comm(w,Nat.mul(w,3n)),N.mul_succ_sym(w,3n)),size))
      exceptional(w,1n+last,c,z,pos,endc,z2,size)

def bound.residue(+b: Nat,+w: Nat,+q: Nat,+j: Nat,+d: Nat,qbound: N.lt(q,25n),jbound: N.lt(j,4n),dbound: N.le(d,365n),
  limit: {Nat.add(Nat.mul(b,24n),1460n) == w : Nat}) -> N.le(Nat.add(Nat.mul(b,q),Nat.add(Nat.mul(j,365n),d)),w):
  %limit : N.le(Nat.add(Nat.mul(b,q),Nat.add(Nat.mul(j,365n),d)),_)
  N.add_le_add(Nat.mul(b,q),Nat.add(Nat.mul(j,365n),d),Nat.mul(b,24n),1460n,
    N.mul_le_mul_left(q,24n,b,N.le_of_lt_succ(q,24n,qbound)),
    N.add_le_add(Nat.mul(j,365n),d,1095n,365n,N.mul_le_mul_right(j,3n,365n,N.le_of_lt_succ(j,3n,jbound)),dbound))

def monus(+b: Nat,+q: Nat,+j: Nat,+d: Nat,hq: N.lt(q,25n),hj: N.lt(j,4n),hd: N.lt(d,365n)) ->
  N.lt(Nat.add(Nat.mul(b,q),Nat.add(Nat.mul(j,365n),d)),Nat.add(Nat.mul(b,24n),1460n)):
  +v = Nat.add(Nat.mul(j,365n),d)
  +k = Nat.mul(b,24n)
  +jlim = N.mul_le_mul_right(j,3n,365n,N.le_of_lt_succ(j,3n,hj))
  +vb = N.lt_of_le_of_lt(v,Nat.add(1095n,d),1460n,N.add_le_add_right(Nat.mul(j,365n),1095n,d,jlim),N.add_lt_add_left(d,365n,1095n,hd))
  N.lt_of_le_of_lt(Nat.add(Nat.mul(b,q),v),Nat.add(k,v),Nat.add(k,1460n),
    N.add_le_add_right(Nat.mul(b,q),k,v,N.mul_le_mul_left(q,24n,b,N.le_of_lt_succ(q,24n,hq))),N.add_lt_add_left(v,1460n,k,vb))

def last.q(+b: Nat,+q: Nat,+j: Nat,+d: Nat,hq: N.lt(q,24n),hj: N.lt(j,4n),hd: N.le(d,365n),p: N.lt(0n,b)) ->
  N.lt(Nat.add(Nat.mul(b,q),Nat.add(Nat.mul(j,365n),d)),Nat.add(Nat.mul(b,24n),1460n)):
  +v = Nat.add(Nat.mul(j,365n),d)
  +k = Nat.mul(b,24n)
  +s = Nat.mul(b,23n)
  +jlim = N.mul_le_mul_right(j,3n,365n,N.le_of_lt_succ(j,3n,hj))
  +bound = N.add_le_add(Nat.mul(b,q),v,s,1460n,N.mul_le_mul_left(q,23n,b,N.le_of_lt_succ(q,23n,hq)),
    N.add_le_add(Nat.mul(j,365n),d,1095n,365n,jlim,hd))
  +lt : N.lt(s,k) = (%N.mul_succ_sym(b,23n) : N.lt(s,_); %N.add_zero(s) : N.lt(_,Nat.add(s,b)); N.add_lt_add_left(0n,b,s,p))
  N.lt_of_le_of_lt(Nat.add(Nat.mul(b,q),v),Nat.add(s,1460n),Nat.add(k,1460n),bound,N.add_lt_add_right(s,k,1460n,lt))

def max.case(ok: Bool,+x: Nat,+cap: Nat,le: N.le(x,cap),not: N.lt(x,cap) -> Empty,e: {Nat.is_lt(x,cap) == ok : Bool}) -> {x == cap : Nat}:
  match ok:
    case True{}: Empty.absurd({x == cap : Nat},not(e))
    case False{}: N.le_antisymm(x,cap,le,N.le_of_not_lt(x,cap,e))

def max.of.not_lt(+x: Nat,+cap: Nat,le: N.le(x,cap),not: N.lt(x,cap) -> Empty) -> {x == cap : Nat}:
  max.case(Nat.is_lt(x,cap),x,cap,le,not,{==})

def residue(+b: Nat,+q: Nat,+j: Nat,+d: Nat) -> Nat:
  Nat.add(Nat.mul(b,q),Nat.add(Nat.mul(j,365n),d))

def no.more(+r: Nat,+a: Nat,+w: Nat,e: {r == w : Nat},f: {a == w : Nat},h: N.lt(r,a)) -> Empty:
  N.lt_irrefl(w)(%e : N.lt(_,w); %f : N.lt(r,_); h)

def leap.bound(+b: Nat,+w: Nat,+c: Nat,+q: Nat,+j: Nat,+d: Nat,+hq: N.lt(q,25n),+hj: N.lt(j,4n),+hd: N.le(d,365n),p: N.lt(0n,b),
  +size: {Nat.add(Nat.mul(b,24n),1460n) == w : Nat},e: {d == 365n : Nat} -> {q == 24n : Nat} -> {c == 3n : Nat},
  +hit: {residue(b,q,j,d) == w : Nat}) -> {c == 3n : Nat}:
  +r = residue(b,q,j,d)
  +limit = Nat.add(Nat.mul(b,24n),1460n)
  e(max.of.not_lt(d,365n,hd,h => no.more(r,limit,w,hit,size,monus(b,q,j,d,hq,hj,h))))(
    max.of.not_lt(q,24n,N.le_of_lt_succ(q,24n,hq),h => no.more(r,limit,w,hit,size,last.q(b,q,j,d,h,hj,hd,p))))

type Constants is Data:
  Constants{scale: {Nat.mul(1461n,25n) == 36525n : Nat}, offset: {Nat.add(Nat.mul(1461n,24n),1460n) == 36524n : Nat},
    era_end: {Nat.mul(36524n,4n) == 146096n : Nat}}

def century.prove(+b: Nat,+w: Nat,+last: Nat,+c: Nat,+q: Nat,+j: Nat,+d: Nat,+z: Nat,
  hc: N.lt(c,4n),+hq: N.lt(q,25n),+hj: N.lt(j,4n),+hd: N.le(d,365n),pos: N.lt(0n,b),pw: N.lt(0n,w),
  scale: {Nat.mul(b,25n) == 1n+w : Nat},+offset: {Nat.add(Nat.mul(b,24n),1460n) == w : Nat},size: {Nat.mul(w,4n) == 1n+last : Nat},
  end: {d == 365n : Nat} -> {q == 24n : Nat} -> {c == 3n : Nat},
  e: {Nat.add(z,c) == Nat.add(Nat.mul(b,Nat.add(Nat.mul(25n,c),q)),Nat.add(Nat.mul(j,365n),d)) : Nat}) ->
  C.Century<w,1n+last,z,c>:
  +r = residue(b,q,j,d)
  +pack = E.century.layout(b,w,c,q,Nat.add(Nat.mul(j,365n),d),z,scale,e)
  century.case(Nat.is_lt(r,w),w,last,c,r,z,{==},hc,bound.residue(b,w,q,j,d,hq,hj,hd,offset),pack,size,pw,
    h => leap.bound(b,w,c,q,j,d,hq,hj,hd,pos,offset,end,h))

def compose.parts(+y: Nat,+d: Nat,+z: Nat,+c: Nat,+q: Nat,+j: Nat,+hc: N.lt(c,4n),+hq: N.lt(q,25n),+hj: N.lt(j,4n),
  ce: {Nat.div(y,100n) == c : Nat},ke: {Nat.div(y,4n) == Nat.add(Nat.mul(25n,c),q) : Nat},
  yp: {y == A.pack(100n,c,A.pack(4n,q,j)) : Nat},+hd: N.le(d,365n),cs: Constants,
  leap: {d == 365n : Nat} -> {j == 3n : Nat},end: {d == 365n : Nat} -> {q == 24n : Nat} -> {c == 3n : Nat},
  e: {z == Nat.add(Y.start(y),d) : Nat}) -> Decoded<y,z>:
  Constants{scale,offset,size} = cs
  +k = Nat.add(Nat.mul(25n,c),q)
  +p = E.cycle.consistent(k,c,q,{==})
  +kb = E.cycle.room(k,c,q,hc,hq,{==})
  +base = E.z.align(y,c,k,d,z,p,ce,ke,e)
  +direct = Equal.trans(Nat,y,A.pack(100n,c,A.pack(4n,q,j)),A.pack(4n,k,j),yp,P.compound(100n,4n,25n,c,q,j,{==}))
  +block_e = E.for.block(y,c,k,d,j,z,direct,base)
  +cent = century.prove(1461n,36524n,146095n,c,q,j,d,z,hc,hq,hj,hd,{==},{==},scale,offset,size,end,block_e)
  verify(y,d,k,c,z,cent,B.block(k,c,j,d,z,p,kb,hj,hd,leap,block_e),base)

def compose(+y: Nat,+d: Nat,+z: Nat,parts: P.Parts<y>,hd: N.le(d,365n),cs: Constants,
  leap: {d == 365n : Nat} -> {Nat.mod(y,4n) == 3n : Nat},
  end: {d == 365n : Nat} -> {Nat.div(Nat.mod(y,100n),4n) == 24n : Nat} -> {Nat.div(y,100n) == 3n : Nat},
  e: {z == Nat.add(Y.start(y),d) : Nat}) -> Decoded<y,z>:
  P.Parts{+c,+q,+j,hc,hq,hj,+ce,ke,yp,qe,je} = parts
  compose.parts(y,d,z,c,q,j,hc,hq,hj,ce,ke,yp,hd,cs,
    h => Equal.trans(Nat,j,Nat.mod(y,4n),3n,Equal.sym(Nat,Nat.mod(y,4n),j,je),leap(h)),
    h => u => Equal.trans(Nat,c,Nat.div(y,100n),3n,Equal.sym(Nat,Nat.div(y,100n),c,ce),
      end(h)(Equal.trans(Nat,Nat.div(Nat.mod(y,100n),4n),q,24n,qe,u))),e)
