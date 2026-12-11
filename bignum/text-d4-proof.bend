import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./add-proof.bend as D
import ./add-limbs-proof.bend as A
import ./sub-word-proof.bend as R
import ./div-window-proof.bend as W
import ./mul-split-proof.bend as S
import ./text-digits-proof.bend as Digits
import ./text-quotient-proof.bend as Q
import ./text-group-proof.bend as G
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def dec(+n: Nat) -> {n == Nat.add(Nat.mod(n,10n),Nat.mul(10n,Nat.div(n,10n))) : Nat}:
  +q = Nat.div(n,10n)
  +r = Nat.mod(n,10n)
  +a = Nat.mul(q,10n)
  +b = Nat.mul(10n,q)
  Equal.trans(Nat,n,Nat.add(a,r),Nat.add(r,b),Equal.sym(Nat,Nat.add(a,r),n,D.divmod(n,10n,{==})),
    Equal.trans(Nat,Nat.add(a,r),Nat.add(r,a),Nat.add(r,b),N.add_comm(a,r),
      Equal.cong(Nat,Nat,t => Nat.add(r,t),a,b,N.mul_comm(q,10n))))

def weighted(+n: Nat) ->
  {G.weighted(Nat.mod(n,10n),Nat.mod(Nat.div(n,10n),10n),Nat.mod(Nat.div(n,100n),10n),Nat.div(n,1000n)) == n : Nat}:
  +x = Nat.div(n,10n)
  +y = Nat.div(n,100n)
  +z = Nat.div(n,1000n)
  +a = Nat.mod(n,10n)
  +b = Nat.mod(x,10n)
  +c = Nat.mod(y,10n)
  +p = Nat.add(a,Nat.mul(10n,b))
  +q = Nat.add(c,Nat.mul(10n,z))
  +m = Nat.add(a,Nat.mul(10n,x))
  +s = Nat.add(p,Nat.mul(100n,y))
  +t = Nat.add(p,Nat.mul(100n,q))
  +u = G.weighted(a,b,c,z)
  +ex = Equal.trans(Nat,x,Nat.add(b,Nat.mul(10n,Nat.div(x,10n))),Nat.add(b,Nat.mul(10n,y)),dec(x),
    Equal.cong(Nat,Nat,w => Nat.add(b,Nat.mul(10n,w)),Nat.div(x,10n),y,Equal.sym(Nat,y,Nat.div(x,10n),Q.div.div(10n,10n,n,{==},{==}))))
  +ey = Equal.trans(Nat,y,Nat.add(c,Nat.mul(10n,Nat.div(y,10n))),q,dec(y),
    Equal.cong(Nat,Nat,w => Nat.add(c,Nat.mul(10n,w)),Nat.div(y,10n),z,Equal.sym(Nat,z,Nat.div(y,10n),Q.div.div(100n,10n,n,{==},{==}))))
  Equal.sym(Nat,n,u,Equal.trans(Nat,n,m,u,dec(n),
    Equal.trans(Nat,m,s,u,S.split.fold(10n,10n,a,b,y,x,ex),
      Equal.trans(Nat,s,t,u,Equal.cong(Nat,Nat,w => Nat.add(p,Nat.mul(100n,w)),y,q,ey),S.split.fold(100n,10n,p,c,z,q,{==})))))

def mod.div(+x: U32,+p: U32,+n: Nat,e: {U32.to_nat(p) == n : Nat},pos: N.lt(0n,U32.to_nat(p))) ->
  {U32.to_nat(U32.mod(U32.div(x,p),10)) == Nat.mod(Nat.div(U32.to_nat(x),n),10n) : Nat}:
  +a = U32.to_nat(x)
  +b = U32.to_nat(p)
  +q = U32.div(x,p)
  +nq = U32.to_nat(q)
  +d = Nat.div(a,n)
  +eq = Equal.trans(Nat,nq,Nat.div(a,b),d,L.u32_div_nat(x,p,pos),Equal.cong(Nat,Nat,t => Nat.div(a,t),b,n,e))
  Equal.trans(Nat,U32.to_nat(U32.mod(q,10)),Nat.mod(nq,10n),Nat.mod(d,10n),L.u32_mod_nat(q,10,{==}),
    Equal.cong(Nat,Nat,t => Nat.mod(t,10n),nq,d,eq))

def weighted.align(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+a1: Nat,+b1: Nat,+c1: Nat,+d1: Nat,
  ea: {a == a1 : Nat},eb: {b == b1 : Nat},ec: {c == c1 : Nat},ed: {d == d1 : Nat}) ->
  {G.weighted(a,b,c,d) == G.weighted(a1,b1,c1,d1) : Nat}:
  %ea : {G.weighted(a,b,c,d) == G.weighted(_,b1,c1,d1) : Nat}
  %eb : {G.weighted(a,b,c,d) == G.weighted(a,_,c1,d1) : Nat}
  %ec : {G.weighted(a,b,c,d) == G.weighted(a,b,_,d1) : Nat}
  %ed : {G.weighted(a,b,c,d) == G.weighted(a,b,c,_) : Nat}
  {==}

def unpack(+x: U32) -> M.Limbs:
  U32.div(x,1000) <> U32.mod(U32.div(x,100),10) <> U32.mod(U32.div(x,10),10) <> U32.mod(x,10) <> Nil{}

def limbs(+x: U32,+a: U32,+b: U32,+c: U32,+d: U32,
  ea: {U32.to_nat(a) == Nat.mod(U32.to_nat(x),10n) : Nat},eb: {U32.to_nat(b) == Nat.mod(Nat.div(U32.to_nat(x),10n),10n) : Nat},
  ec: {U32.to_nat(c) == Nat.mod(Nat.div(U32.to_nat(x),100n),10n) : Nat},ed: {U32.to_nat(d) == Nat.div(U32.to_nat(x),1000n) : Nat}) ->
  {G.weighted(U32.to_nat(a),U32.to_nat(b),U32.to_nat(c),U32.to_nat(d)) == U32.to_nat(x) : Nat}:
  +n = U32.to_nat(x)
  +a0 = Nat.mod(n,10n)
  +b0 = Nat.mod(Nat.div(n,10n),10n)
  +c0 = Nat.mod(Nat.div(n,100n),10n)
  +d0 = Nat.div(n,1000n)
  Equal.trans(Nat,G.weighted(U32.to_nat(a),U32.to_nat(b),U32.to_nat(c),U32.to_nat(d)),G.weighted(a0,b0,c0,d0),n,
    weighted.align(U32.to_nat(a),U32.to_nat(b),U32.to_nat(c),U32.to_nat(d),a0,b0,c0,d0,ea,eb,ec,ed),weighted(n))

def valid(+x: U32,h: N.lt(U32.to_nat(x),10000n)) -> M.digits(10,unpack(x)):
  +q = U32.div(x,1000)
  +n = U32.to_nat(x)
  +a = Nat.div(n,1000n)
  +bound = A.word.lt(q,a,10n,L.u32_div_nat(x,1000,{==}),W.div.bound(1000n,n,10n,h))
  (bound,(R.remainder(U32.div(x,100),10,10n,{==},{==}),
    (R.remainder(U32.div(x,10),10,10n,{==},{==}),(R.remainder(x,10,10n,{==},{==}),Unit{}))))

def group(+x: U32,+tail: M.Limbs,+cap: Nat,e: {cap == L.pow2(32n) : Nat},room: N.lt(U32.to_nat(x),cap)) ->
  {B.Mag.group(Digits.collect(unpack(x),tail)) == x <> B.Mag.group(tail) : M.Limbs}:
  +a = U32.mod(x,10)
  +b = U32.mod(U32.div(x,10),10)
  +c = U32.mod(U32.div(x,100),10)
  +d = U32.div(x,1000)
  +n = limbs(x,a,b,c,d,L.u32_mod_nat(x,10,{==}),mod.div(x,10,10n,{==},{==}),mod.div(x,100,100n,{==},{==}),L.u32_div_nat(x,1000,{==}))
  G.four(a,b,c,d,x,tail,cap,e,n,room)

def scan(+x: U32,+s: String,+acc: M.Limbs,+cap: Nat,e: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),h: N.lt(U32.to_nat(x),10000n)) ->
  {B.Mag.digits(B.Mag.d4(x,s),True{},acc) == B.Mag.digits(s,True{},Digits.collect(unpack(x),acc)) : Bool & M.Limbs}:
  Digits.scan(unpack(x),s,acc,cap,e,lim,valid(x,h))
