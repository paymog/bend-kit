import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./mul-kara-proof.bend as K
import ./mul-limb-proof.bend as P
import ./norm-top-proof.bend as Top
import ./div-window-proof.bend as W
import ./add-limbs-proof.bend as A
import bend-mathlib@0.8.0.0/nat.bend as N

def quotient(qr: M.Limbs & M.Limbs) -> M.Limbs:
  (q,r) = qr
  q

type Settled<-r: Nat,-x: Nat,-b: Nat,-q: Nat,-qs: M.Limbs,-out: M.Limbs & M.Limbs> is Type:
  Settled{exact: {M.value(r,quotient(out)) == Nat.add(q,Nat.mul(r,M.value(r,qs))) : Nat},
    remainder: P.Eval<r,B.Mag.snd(out),Nat.sub(x,Nat.mul(q,b))>,
    normal: M.top.ok(B.Mag.snd(out)), strict: N.lt(Nat.sub(x,Nat.mul(q,b)),b),
    digit: U32, digit_value: {U32.to_nat(digit) == q : Nat}, quotient_limbs: {quotient(out) == digit <> qs : M.Limbs}}

def product.le(+b: Nat,+x: Nat,+d: Nat,+q: Nat,e: {d == q : Nat},h: N.le(Nat.mul(q,b),x)) -> N.le(Nat.mul(d,b),x):
  A.le.rewrite(Nat.mul(q,b),Nat.mul(d,b),x,
    Equal.cong(Nat,Nat,n => Nat.mul(n,b),q,d,Equal.sym(Nat,d,q,e)),h)

def diff(+a: M.Limbs,+b: M.Limbs,+w: U32) ->
  {B.Mag.norm(B.Mag.sub(a,b,w)) == B.Mag.diff(a,b,w) : M.Limbs}:
  match a b:
    case +x <> +xs +y <> +ys:
      +t = (x + 10000 - y - w : U32)
      +v = (1 - t / 10000 : U32)
      Equal.cong(M.Limbs,M.Limbs,s => B.Mag.cons((t % 10000 : U32),s),
        B.Mag.norm(B.Mag.sub(xs,ys,v)),B.Mag.diff(xs,ys,v),diff(xs,ys,v))
    case Nil{} Nil{}: {==}
    case x <> xs Nil{}: {==}
    case Nil{} y <> ys: {==}

def settle(+r: Nat,+cap: Nat,env: K.Settings<r,cap>,+b: Nat,+x: Nat,+q: Nat,+d: Nat,+word: U32,
  +p: M.Limbs,+xs: M.Limbs,+qs: M.Limbs,trial: P.Eval<r,p,Nat.mul(d,b)>,hx: P.Eval<r,xs,x>,
  wd: {U32.to_nat(word) == d : Nat},+exact: {d == q : Nat},+window: W.Quotient<b,x,q>) ->
  Settled<r,x,b,q,qs,(word <> qs,B.Mag.diff(xs,p,0))>:
  W.Quotient{lo,hi} = window
  %diff(xs,p,0) : Settled<r,x,b,q,qs,(word <> qs,_)>
  +n = Nat.mul(r,M.value(r,qs))
  +rr = B.Mag.norm(B.Mag.sub(xs,p,0))
  +wq = Equal.trans(Nat,U32.to_nat(word),d,q,wd,exact)
  +eq = Equal.cong(Nat,Nat,w => Nat.add(w,n),U32.to_nat(word),q,wq)
  rem : P.Eval<r,rr,Nat.sub(x,Nat.mul(d,b))> = K.sub(r,cap,env,xs,p,x,Nat.mul(d,b),hx,trial,product.le(b,x,d,q,exact,lo))
  rem2 : P.Eval<r,rr,Nat.sub(x,Nat.mul(q,b))> = (%exact : P.Eval<r,rr,Nat.sub(x,Nat.mul(_,b))>; rem)
  Settled{eq,rem2,Top.norm(B.Mag.sub(xs,p,0)),W.remainder(b,x,q,window),word,wq,{==}}
