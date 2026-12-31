import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./mul-limb-proof.bend as P
import ./mul-kara-proof.bend as K
import ./div-settle-proof.bend as S
import ./div-step-proof.bend as Step
import ./div-factor-word-proof.bend as Factor
import ./div-normalize-proof.bend as Normal
import ./div-long-proof.bend as Long
import ./div-array-proof.bend as ArrayDiv
import ./div-short-proof.bend as Short
import ./div-fold-proof.bend as Fold
import ./div-unscale-proof.bend as U
import ./digit-proof.bend as Digits
import ./norm-top-proof.bend as Top
import bend-mathlib@0.8.0.0/nat.bend as N

type Certificate<-r: Nat,-a: Nat,-b: Nat,-out: M.Limbs & M.Limbs> is Data:
  Certificate{values: U.Reconstructed<a,b,M.value(r,S.quotient(out)),M.value(r,B.Mag.snd(out))>,
    quotient: M.Canon(10000,S.quotient(out)), remainder: M.top.ok(B.Mag.snd(out))}

def result(+r: Nat,+a: Nat,+b: Nat,out: M.Limbs & M.Limbs) -> Data:
  Certificate<r,a,b,out>

def reshape(+a: Nat,+b: Nat,+q: Nat,+r: Nat,+u: Nat,+v: Nat,
  qe: {q == u : Nat},re: {r == v : Nat},h: U.Reconstructed<a,b,u,v>) -> U.Reconstructed<a,b,q,r>:
  %Equal.sym(Nat,q,u,qe) : U.Reconstructed<a,b,_,r>
  %Equal.sym(Nat,r,v,re) : U.Reconstructed<a,b,u,_>
  h

def finish(+r: Nat,+cap: Nat,env: K.Settings<r,cap>,+a: Nat,+b: Nat,+f: U32,+pos: N.lt(0n,U32.to_nat(f)),room: N.lt(U32.to_nat(f),r),
  qr: M.Limbs & M.Limbs,h: Long.State<r,Nat.mul(b,U32.to_nat(f)),Nat.mul(a,U32.to_nat(f)),qr>) -> result(r,a,b,B.Mag.divmod.fin(f,qr)):
  (+q,+s) = qr
  Long.State{digits,_,strict,exact,qdigs} = h
  +qn = M.value(r,q)
  +sn = M.value(r,s)
  +d = U32.to_nat(f)
  +rem = B.Mag.norm(B.Mag.dsmall(List.reverse(&2,U32,s),f,0,Nil{}))
  +raw = B.Mag.dsmall(List.reverse(&2,U32,s),f,0,Nil{})
  Certificate{reshape(a,b,M.value(r,B.Mag.norm(q)),M.value(r,rem),qn,Nat.div(sn,d),M.norm(r,q),Short.divide(r,cap,env,s,f,pos,room,digits),
    U.unscale(a,b,qn,d,sn,pos,exact,strict)),(Digits.norm(10000,q,qdigs),Top.norm(q)),Top.norm(raw)}

def transport.state(+r: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,qr: M.Limbs & M.Limbs,
  be: {b == y : Nat},ae: {a == x : Nat},h: Long.State<r,b,a,qr>) -> Long.State<r,y,x,qr>:
  %be : Long.State<r,_,x,qr>
  %ae : Long.State<r,b,_,qr>
  h

def loop.out(+rev: M.Limbs,+bn: M.Limbs,+k: Nat) -> M.Limbs & M.Limbs:
  B.Mag.long(rev,bn,1n+k,k,B.Mag.top(bn),(Nil{},Nil{}))

def normalized(+r: Nat,+cap: Nat,+limit: Nat,+env: K.Settings<r,cap>,el: {U32.to_nat(9999) == limit : Nat},er: {r == 1n+limit : Nat},
  +dr: N.lt(0n,r),+a: Nat,+b: Nat,+f: U32,+pf: N.lt(0n,U32.to_nat(f)),hf: N.lt(U32.to_nat(f),r),
  +k: Nat,+as: M.Limbs,+bn: M.Limbs,+divisor: Step.Divisor<r,k,bn>,
  ha: P.Eval<r,as,Nat.mul(a,U32.to_nat(f))>,hb: {M.value(r,bn) == Nat.mul(b,U32.to_nat(f)) : Nat}) ->
  result(r,a,b,B.Mag.divmod.fin(f,B.Mag.solve(as,bn,1n+k,k,B.Mag.top(bn)))):
  P.Eval{ad,ae} = ha
  +fa = Nat.mul(a,U32.to_nat(f))
  +fb = Nat.mul(b,U32.to_nat(f))
  +n = M.value(r,as)
  +m = M.value(r,bn)
  +rev = List.reverse(&2,U32,as)
  +total = Fold.run(r,rev,0n)
  +to = Equal.trans(Nat,total,n,fa,Fold.reversed(r,as),ae)
  +ref = Long.long(rev,r,cap,limit,env,el,er,dr,k,bn,divisor,0n,(Nil{},Nil{}),Fold.reverse.digits(10000,as,ad),Long.initial(r,m,Long.div.pos(r,k,bn,divisor)))
  +ready : Long.State<r,m,n,loop.out(rev,bn,k)> = (%Fold.reversed(r,as) : Long.State<r,m,_,loop.out(rev,bn,k)>; ref)
  +eq = ArrayDiv.solve(B.Mag.fits(B.Mag.len(as),1n+k),r,cap,env,k,f,as,bn,dr,divisor,ready)
  %Equal.sym(M.Limbs & M.Limbs,B.Mag.divmod.fin(f,B.Mag.solve(as,bn,1n+k,k,B.Mag.top(bn))),B.Mag.divmod.fin(f,loop.out(rev,bn,k)),eq) : result(r,a,b,_)
  finish(r,cap,env,a,b,f,pf,hf,loop.out(rev,bn,k),transport.state(r,total,m,fa,fb,loop.out(rev,bn,k),hb,to,ref))

def index(+f: U32,+as: M.Limbs,+bn: M.Limbs,+k: Nat,e: {B.Mag.len(bn) == 1n+k : Nat}) ->
  {B.Mag.divmod.fin(f,B.Mag.solve(as,bn,B.Mag.len(bn),Nat.sub(B.Mag.len(bn),1n),B.Mag.top(bn))) ==
    B.Mag.divmod.fin(f,B.Mag.solve(as,bn,1n+k,k,B.Mag.top(bn))) : M.Limbs & M.Limbs}:
  +size = B.Mag.len(bn)
  +top = B.Mag.top(bn)
  out = B.Mag.divmod.fin(f,B.Mag.solve(as,bn,1n+k,k,top))
  mid = B.Mag.divmod.fin(f,B.Mag.solve(as,bn,1n+k,Nat.sub(k,0n),top))
  Equal.trans(M.Limbs & M.Limbs,B.Mag.divmod.fin(f,B.Mag.solve(as,bn,size,Nat.sub(size,1n),top)),mid,out,
    Equal.cong(Nat,M.Limbs & M.Limbs,n => B.Mag.divmod.fin(f,B.Mag.solve(as,bn,n,Nat.sub(n,1n),top)),size,1n+k,e),
    Equal.cong(Nat,M.Limbs & M.Limbs,n => B.Mag.divmod.fin(f,B.Mag.solve(as,bn,1n+k,n,top)),Nat.sub(k,0n),k,N.sub_zero(k)))

def length(+r: Nat,+k: Nat,+b: M.Limbs,h: Step.Divisor<r,k,b>) -> {B.Mag.len(b) == 1n+k : Nat}:
  Step.Divisor{e,_,_,_,_,_,_} = h
  e

def transport.out(+r: Nat,+a: Nat,+b: Nat,x: M.Limbs & M.Limbs,y: M.Limbs & M.Limbs,e: {x == y : M.Limbs & M.Limbs},
  h: result(r,a,b,y)) -> result(r,a,b,x):
  %Equal.sym(M.Limbs & M.Limbs,x,y,e) : result(r,a,b,_)
  h

def start(+r: Nat,+cap: Nat,+limit: Nat,+half: Nat,+env: K.Settings<r,cap>,el: {U32.to_nat(9999) == limit : Nat},er: {r == 1n+limit : Nat},
  even: {r == Nat.mul(2n,half) : Nat},+dr: N.lt(0n,r),+as: M.Limbs,+bs: M.Limbs,+k: Nat,eq: {B.Mag.len(bs) == 1n+k : Nat},
  da: M.digits(10000,as),+db: M.digits(10000,bs),tb: M.top.ok(bs),+info: Factor.FactorInfo<r,U32.to_nat(B.Mag.top(bs)),U32.to_nat(Factor.word(bs))>) ->
  result(r,M.value(r,as),M.value(r,bs),B.Mag.divmod(as,bs)):
  Factor.FactorInfo{_,+pf,+hf} = info
  +f = Factor.word(bs)
  +fs = U32.to_nat(f)
  +a = M.value(r,as)
  +b = M.value(r,bs)
  +an = B.Mag.mul1(as,f,0)
  +bn = B.Mag.mul1(bs,f,0)

  +divisor : Step.Divisor<r,k,bn> = Normal.divisor(r,cap,half,env,bs,k,eq,even,dr,db,tb,info)
  old = B.Mag.divmod(as,bs)
  new = B.Mag.divmod.fin(f,B.Mag.solve(an,bn,1n+k,k,B.Mag.top(bn)))
  transport.out(r,a,b,old,new,index(f,an,bn,k,length(r,k,bn,divisor)),
    normalized(r,cap,limit,env,el,er,dr,a,b,f,pf,hf,k,an,bn,divisor,Normal.value(r,cap,env,as,f,dr,hf,da),
      K.value(r,bn,Nat.mul(b,fs),Normal.value(r,cap,env,bs,f,dr,hf,db))))

def prove(+r: Nat,+cap: Nat,+limit: Nat,+half: Nat,+env: K.Settings<r,cap>,el: {U32.to_nat(9999) == limit : Nat},er: {r == 1n+limit : Nat},
  even: {r == Nat.mul(2n,half) : Nat},+dr: N.lt(0n,r),+as: M.Limbs,+bl: U32,+bt: M.Limbs,
  da: M.digits(10000,as),+db: M.digits(10000,bl <> bt),+tb: M.top.ok(bl <> bt)) -> result(r,M.value(r,as),M.value(r,bl <> bt),B.Mag.divmod(as,bl <> bt)):
  +bs : M.Limbs = bl <> bt
  +k = B.Mag.len(bt)
  +factor : Factor.FactorInfo<r,U32.to_nat(B.Mag.top(bs)),U32.to_nat(Factor.word(bs))> = Factor.factor(r,cap,env,bs,k,{==},dr,db,tb)
  start(r,cap,limit,half,env,el,er,even,dr,as,bs,k,{==},da,db,tb,factor)
