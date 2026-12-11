import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./mul-limb-proof.bend as P
import ./mul-kara-proof.bend as K
import ./div-window-proof.bend as W
import ./div-settle-proof.bend as S
import ./div-step-proof.bend as Step
import ./div-fold-proof.bend as Fold
import bend-mathlib@0.8.0.0/nat.bend as N

type State<-r: Nat,-b: Nat,-n: Nat,-qr: M.Limbs & M.Limbs> is Data:
  State{digits: M.digits(10000,B.Mag.snd(qr)), normal: M.top.ok(B.Mag.snd(qr)),
    strict: N.lt(M.value(r,B.Mag.snd(qr)),b),
    exact: {Fold.pack(b,M.value(r,S.quotient(qr)),M.value(r,B.Mag.snd(qr))) == n : Nat}}

def initial(+r: Nat,+b: Nat,p: N.lt(0n,b)) -> State<r,b,0n,(Nil{},Nil{})>:
  State{Unit{},Unit{},p,{==}}

def reconstruct(+x: Nat,+b: Nat,+q: Nat,w: W.Quotient<b,x,q>) -> {Fold.pack(b,q,Nat.sub(x,Nat.mul(q,b))) == x : Nat}:
  W.Quotient{lo,_} = w
  W.reconstruction(b,x,q,lo)

def update.out(+r: Nat,+b: Nat,+n: Nat,+x: U32,+oldr: M.Limbs,+oldq: M.Limbs,+trial: Nat,+qd: Nat,
  out: M.Limbs & M.Limbs,old: {Fold.pack(b,M.value(r,oldq),M.value(r,oldr)) == n : Nat},
  re: {trial == Fold.push(r,U32.to_nat(x),M.value(r,oldr)) : Nat},
  done: S.Settled<r,trial,b,qd,oldq,out>,win: W.Quotient<b,trial,qd>) -> State<r,b,Fold.push(r,U32.to_nat(x),n),out>:
  (+outq,+outr) = out
  S.Settled{qeq,e,normal,strict} = done
  P.Eval{digits,+veq} = e
  +vr = M.value(r,outr)
  +v = Nat.sub(trial,Nat.mul(qd,b))
  +total = Fold.push(r,U32.to_nat(x),M.value(r,oldr))
  +row = Equal.trans(Nat,Fold.pack(b,qd,vr),Fold.pack(b,qd,v),total,
    Equal.cong(Nat,Nat,t => Fold.pack(b,qd,t),vr,v,veq),
    Equal.trans(Nat,Fold.pack(b,qd,v),trial,total,reconstruct(trial,b,qd,win),re))
  State{digits,normal,(%Equal.sym(Nat,vr,v,veq) : N.lt(_,b); strict),
    Fold.advance.exact(r,b,U32.to_nat(x),M.value(r,oldq),M.value(r,oldr),M.value(r,outq),vr,qd,n,old,qeq,row)}

def div.pos(+r: Nat,+k: Nat,+bn: M.Limbs,divisor: Step.Divisor<r,k,bn>) -> N.lt(0n,M.value(r,bn)):
  Step.Divisor{_,_,_,pos,_,_,_} = divisor
  pos

def update(+r: Nat,+cap: Nat,+limit: Nat,+env: K.Settings<r,cap>,el: {U32.to_nat(9999) == limit : Nat},er: {r == 1n+limit : Nat},
  dr: N.lt(0n,r),+k: Nat,+bn: M.Limbs,+divisor: Step.Divisor<r,k,bn>,+x: U32,+n: Nat,+qs: M.Limbs,+xs: M.Limbs,
  dx: N.lt(U32.to_nat(x),U32.to_nat(10000)),h: State<r,M.value(r,bn),n,(qs,xs)>) ->
  State<r,M.value(r,bn),Fold.push(r,U32.to_nat(x),n),B.Mag.step(x,bn,1n+k,k,B.Mag.top(bn),(qs,xs))>:
  State{digits,normal,strict,exact} = h
  +row = B.Mag.cons(x,xs)
  +v = M.value(r,row)
  +b = M.value(r,bn)
  +qd = Nat.div(v,b)
  update.out(r,b,n,x,xs,qs,v,qd,B.Mag.step(x,bn,1n+k,k,B.Mag.top(bn),(qs,xs)),exact,M.cons(r,x,xs),
    Step.step(r,cap,limit,env,el,er,dr,k,bn,divisor,x,qs,xs,dx,digits,normal,strict),W.from.div(b,v,div.pos(r,k,bn,divisor)))

def long(+xs: M.Limbs,+r: Nat,+cap: Nat,+lim: Nat,+env: K.Settings<r,cap>,+el: {U32.to_nat(9999) == lim : Nat},+er: {r == 1n+lim : Nat},
  +dr: N.lt(0n,r),+k: Nat,+bn: M.Limbs,+divisor: Step.Divisor<r,k,bn>,+x: Nat,qr: M.Limbs & M.Limbs,
  hd: M.digits(10000,xs),h: State<r,M.value(r,bn),x,qr>) ->
  State<r,M.value(r,bn),Fold.run(r,xs,x),B.Mag.long(xs,bn,1n+k,k,B.Mag.top(bn),qr)>:
  match xs:
    case Nil{}: h
    case +d <> +t:
      (+qs,+rs) = qr
      (head,tail) = hd
      long(t,r,cap,lim,env,el,er,dr,k,bn,divisor,Fold.push(r,U32.to_nat(d),x),B.Mag.step(d,bn,1n+k,k,B.Mag.top(bn),(qs,rs)),tail,
        update(r,cap,lim,env,el,er,dr,k,bn,divisor,d,x,qs,rs,head,h))
