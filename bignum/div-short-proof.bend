import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./mul-kara-proof.bend as K
import ./order-proof.bend as O
import ./div-fold-proof.bend as Fold
import ./div-word-estimate-proof.bend as WordProof
import ./div-scale-proof.bend as Scale
import ./add-proof.bend as D
import ./sub-word-proof.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N

def quotient(b: Nat,+q: Nat,+rem: Nat,h: N.lt(rem,b)) -> {Nat.div(Fold.pack(b,q,rem),b) == q : Nat}:
  match b:
    case 0n: Empty.absurd({Nat.div(Fold.pack(0n,q,rem),0n) == q : Nat},N.lt_zero(rem)(h))
    case 1n+ +p:
      +b0 : Nat = 1n+p
      +w = Fold.pack(b0,q,rem)
      +v = Nat.add(rem,Nat.mul(b0,q))
      +z = Nat.div(rem,b0)
      +zero = N.div_eq_zero_of_le(rem,p,N.le_of_lt_succ(rem,p,h))
      Equal.trans(Nat,Nat.div(w,b0),Nat.div(v,b0),q,
        Equal.cong(Nat,Nat,t => Nat.div(Nat.add(rem,t),b0),Nat.mul(q,b0),Nat.mul(b0,q),N.mul_comm(q,b0)),
        Equal.trans(Nat,Nat.div(v,b0),Nat.add(z,q),q,N.add_mul_div_left(rem,q,p),
          Equal.trans(Nat,Nat.add(z,q),Nat.add(0n,q),q,Equal.cong(Nat,Nat,t => Nat.add(t,q),z,0n,zero),N.zero_add(q))))

def step(+r: Nat,+cap: Nat,env: K.Settings<r,cap>,+x: U32,+d: U32,+c: U32,+q: Nat,
  +pos: N.lt(0n,U32.to_nat(d)),hd: N.lt(U32.to_nat(d),r),hc: N.lt(U32.to_nat(c),U32.to_nat(d)),hx: N.lt(U32.to_nat(x),U32.to_nat(10000))) ->
  {Fold.pack(U32.to_nat(d),Fold.push(r,U32.to_nat(U32.div(U32.add(U32.mul(c,10000),x),d)),q),U32.to_nat(U32.mod(U32.add(U32.mul(c,10000),x),d))) ==
    Fold.push(r,U32.to_nat(x),Fold.pack(U32.to_nat(d),q,U32.to_nat(c))) : Nat}:
  K.Settings{+er,ec,_,fit,_,_} = env
  +b = U32.to_nat(d)
  +word = U32.add(U32.mul(c,10000),x)
  +v = U32.to_nat(word)
  +q1 = U32.to_nat(U32.div(word,d))
  +s1 = U32.to_nat(U32.mod(word,d))
  +s = U32.to_nat(c)
  +a = U32.to_nat(x)
  +weight = Fold.push(r,a,s)
  +part = Nat.add(s1,Nat.mul(b,q1))
  +split = Equal.trans(Nat,Fold.pack(b,q1,s1),part,weight,
    Equal.cong(Nat,Nat,t => Nat.add(s1,t),Nat.mul(q1,b),Nat.mul(b,q1),N.mul_comm(q1,b)),
    Equal.trans(Nat,part,v,weight,D.peel(word,d,b,{==},pos),
      WordProof.pair(10000,c,x,r,cap,er,ec,fit,N.lt_trans(s,b,r,hc,hd),O.digit(10000,r,x,er,hx))))
  Fold.advance(r,b,a,q,q1,s,s1,split)

def dot(+r: Nat,+b: Nat,+xs: M.Limbs,+old: Nat,+next: Nat,e: {next == old : Nat},+y: Nat,h: {y == Nat.div(Fold.run(r,xs,next),b) : Nat}) ->
  {y == Nat.div(Fold.run(r,xs,old),b) : Nat}:
  %e : {y == Nat.div(Fold.run(r,xs,_),b) : Nat}
  h

def loop(+xs: M.Limbs,+r: Nat,+cap: Nat,+env: K.Settings<r,cap>,+d: U32,+c: U32,+acc: M.Limbs,
  +pos: N.lt(0n,U32.to_nat(d)),+hd: N.lt(U32.to_nat(d),r),hc: N.lt(U32.to_nat(c),U32.to_nat(d)),dx: M.digits(10000,xs)) ->
  {M.value(r,B.Mag.dsmall(xs,d,c,acc)) == Nat.div(Fold.run(r,xs,Fold.pack(U32.to_nat(d),M.value(r,acc),U32.to_nat(c))),U32.to_nat(d)) : Nat}:
  match xs:
    case Nil{}:
      +b = U32.to_nat(d)
      +q = M.value(r,acc)
      +s = U32.to_nat(c)
      Equal.sym(Nat,Nat.div(Fold.pack(b,q,s),b),q,quotient(b,q,s,hc))
    case +x <> +t:
      (dh,dt) = dx
      +b = U32.to_nat(d)
      +word = U32.add(U32.mul(c,10000),x)
      +q = U32.div(word,d)
      +s = U32.mod(word,d)
      +qs : M.Limbs = q <> acc
      +old = Fold.push(r,U32.to_nat(x),Fold.pack(b,M.value(r,acc),U32.to_nat(c)))
      +next = Fold.pack(b,M.value(r,qs),U32.to_nat(s))
      dot(r,b,t,old,next,step(r,cap,env,x,d,c,M.value(r,acc),pos,hd,hc,dh),M.value(r,B.Mag.dsmall(t,d,s,qs)),
        loop(t,r,cap,env,d,s,qs,pos,hd,R.remainder(word,d,b,pos,{==}),dt))

def divide(+r: Nat,+cap: Nat,env: K.Settings<r,cap>,+xs: M.Limbs,+d: U32,+pos: N.lt(0n,U32.to_nat(d)),hd: N.lt(U32.to_nat(d),r),dx: M.digits(10000,xs)) ->
  {M.value(r,B.Mag.norm(B.Mag.dsmall(List.reverse(&2,U32,xs),d,0,Nil{}))) == Nat.div(M.value(r,xs),U32.to_nat(d)) : Nat}:
  +ys = List.reverse(&2,U32,xs)
  +out = B.Mag.dsmall(ys,d,0,Nil{})
  +b = U32.to_nat(d)
  +v = M.value(r,xs)
  +run = Fold.run(r,ys,0n)
  Equal.trans(Nat,M.value(r,B.Mag.norm(out)),M.value(r,out),Nat.div(v,b),M.norm(r,out),
    Equal.trans(Nat,M.value(r,out),Nat.div(run,b),Nat.div(v,b),loop(ys,r,cap,env,d,0,Nil{},pos,hd,pos,Fold.reverse.digits(10000,xs,dx)),
      Equal.cong(Nat,Nat,t => Nat.div(t,b),run,v,Fold.reversed(r,xs))))
