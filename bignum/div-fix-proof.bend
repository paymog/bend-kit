import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./mul-limb-proof.bend as P
import ./mul-kara-proof.bend as K
import ./norm-top-proof.bend as Top
import ./div-window-proof.bend as W
import ./div-settle-proof.bend as S
import ./order-proof.bend as O
import ./add-limbs-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def order.exact(+c: Cmp,+a: Nat,+b: Nat,+x: Nat,+y: Nat,ex: {a == x : Nat},ey: {b == y : Nat},h: O.Order(c,a,b)) -> O.Order(c,x,y):
  %ex : O.Order(c,_,y)
  %ey : O.Order(c,a,_)
  h

def compare(+r: Nat,+cap: Nat,env: K.Settings<r,cap>,+p: M.Limbs,+xs: M.Limbs,+v: Nat,+x: Nat,
  hp: P.Eval<r,p,v>,hx: P.Eval<r,xs,x>,tp: M.top.ok(p),tx: M.top.ok(xs)) -> O.Order(B.Mag.cmp(p,xs),v,x):
  K.Settings{+er,_,_,_,pos,_} = env
  P.Eval{dp,ep} = hp
  P.Eval{dx,ex} = hx
  +a = M.value(r,p)
  +b = M.value(r,xs)
  order.exact(B.Mag.cmp(p,xs),a,b,v,x,ep,ex,O.compare(10000,r,er,O.digit(10000,r,0,er,pos),p,xs,dp,dx,tp,tx))

def lower.product(+b: Nat,+d: Nat) -> N.le(b,Nat.mul(1n+d,b)):
  N.le_add_right(b,Nat.mul(d,b))

def previous(+word: U32,+d: Nat,+wd: {U32.to_nat(word) == 1n+d : Nat}) -> {U32.to_nat(U32.sub(word,1)) == d : Nat}:
  +wn = U32.to_nat(word)
  +h : N.le(1n,wn) = (%Equal.sym(Nat,wn,1n+d,wd) : N.le(1n,_); N.le_add_right(1n,d))
  Equal.trans(Nat,U32.to_nat(U32.sub(word,1)),Nat.sub(wn,1n),d,L.u32_sub_nat(word,1,h),
    Equal.trans(Nat,Nat.sub(wn,1n),Nat.sub(d,0n),d,Equal.cong(Nat,Nat,n => Nat.sub(n,1n),wn,1n+d,wd),N.sub_zero(d)))

def trial.prev(+r: Nat,+cap: Nat,env: K.Settings<r,cap>,+b: Nat,+d: Nat,+p: M.Limbs,+bn: M.Limbs,
  hp: P.Eval<r,p,Nat.mul(1n+d,b)>,hb: P.Eval<r,bn,b>) -> P.Eval<r,B.Mag.norm(B.Mag.sub(p,bn,0)),Nat.mul(d,b)>:
  %W.product.pred(b,d) : P.Eval<r,B.Mag.norm(B.Mag.sub(p,bn,0)),_>
  K.sub(r,cap,env,p,bn,Nat.mul(1n+d,b),b,hp,hb,lower.product(b,d))

def select(c: Cmp,+f: Nat,+w: U32,+p: M.Limbs,+xs: M.Limbs,+bn: M.Limbs,+qs: M.Limbs) -> M.Limbs & M.Limbs:
  B.Mag.if(M.Limbs & M.Limbs,Cmp.is_gt(c),u => B.Mag.fix(f,U32.sub(w,1),B.Mag.norm(B.Mag.sub(p,bn,0)),xs,bn,qs),
    u => (w <> qs,B.Mag.norm(B.Mag.sub(xs,p,0))))

def align(+c: Cmp,+f: Nat,+w: U32,+p: M.Limbs,+xs: M.Limbs,+bn: M.Limbs,+qs: M.Limbs,
  e: {B.Mag.cmp(p,xs) == c : Cmp}) ->
  {B.Mag.fix(1n+f,w,p,xs,bn,qs) == select(c,f,w,p,xs,bn,qs) : M.Limbs & M.Limbs}:
  Equal.cong(Cmp,M.Limbs & M.Limbs,k => select(k,f,w,p,xs,bn,qs),B.Mag.cmp(p,xs),c,e)

def align.result(+r: Nat,+x: Nat,+b: Nat,+q: Nat,+qs: M.Limbs,after: M.Limbs & M.Limbs,before: M.Limbs & M.Limbs,
  e: {before == after : M.Limbs & M.Limbs},h: S.Settled<r,x,b,q,qs,after>) -> S.Settled<r,x,b,q,qs,before>:
  %Equal.sym(M.Limbs & M.Limbs,before,after,e) : S.Settled<r,x,b,q,qs,_>
  h

def select.result(+r: Nat,+x: Nat,+b: Nat,+q: Nat,+qs: M.Limbs,+c: Cmp,+f: Nat,+w: U32,+p: M.Limbs,+xs: M.Limbs,+bn: M.Limbs,
  e: {B.Mag.cmp(p,xs) == c : Cmp},h: S.Settled<r,x,b,q,qs,select(c,f,w,p,xs,bn,qs)>) ->
  S.Settled<r,x,b,q,qs,B.Mag.fix(1n+f,w,p,xs,bn,qs)>:
  align.result(r,x,b,q,qs,select(c,f,w,p,xs,bn,qs),B.Mag.fix(1n+f,w,p,xs,bn,qs),align(c,f,w,p,xs,bn,qs,e),h)

def stop.exact(+b: Nat,+x: Nat,+q: Nat,+d: Nat,window: W.Quotient<b,x,q>,ok: N.le(Nat.mul(d,b),x),h: N.le(q,d)) -> {d == q : Nat}:
  W.Quotient{_,hi} = window
  W.exact(b,x,q,d,hi,ok,h)

def fix(+f: Nat,+c: Cmp,+d: Nat,+r: Nat,+cap: Nat,+env: K.Settings<r,cap>,+b: Nat,+x: Nat,+q: Nat,+w: U32,
  +p: M.Limbs,+xs: M.Limbs,+bn: M.Limbs,+qs: M.Limbs,+hp: P.Eval<r,p,Nat.mul(d,b)>,+hx: P.Eval<r,xs,x>,+hb: P.Eval<r,bn,b>,
  +tx: M.top.ok(xs),+wd: {U32.to_nat(w) == d : Nat},e: {B.Mag.cmp(p,xs) == c : Cmp},ord: O.Order(c,Nat.mul(d,b),x),
  +window: W.Quotient<b,x,q>,low: N.le(q,d),fuel: N.le(d,Nat.add(f,q))) ->
  S.Settled<r,x,b,q,qs,B.Mag.fix(f,w,p,xs,bn,qs)>:
  match f c d:
    case 0n cmp digit:
      S.settle(r,cap,env,b,x,q,digit,w,p,xs,qs,hp,hx,wd,N.le_antisymm(digit,q,fuel,low),window)
    case 1n+g LT{} digit:
      +eq = stop.exact(b,x,q,digit,window,N.le_of_lt(Nat.mul(digit,b),x,ord),low)
      select.result(r,x,b,q,qs,LT{},g,w,p,xs,bn,e,S.settle(r,cap,env,b,x,q,digit,w,p,xs,qs,hp,hx,wd,eq,window))
    case 1n+g EQ{} digit:
      +eq = stop.exact(b,x,q,digit,window,A.le.rewrite(x,Nat.mul(digit,b),x,Equal.sym(Nat,Nat.mul(digit,b),x,ord),N.le_refl(x)),low)
      select.result(r,x,b,q,qs,EQ{},g,w,p,xs,bn,e,S.settle(r,cap,env,b,x,q,digit,w,p,xs,qs,hp,hx,wd,eq,window))
    case 1n+g GT{} 0n:
      Empty.absurd(S.Settled<r,x,b,q,qs,B.Mag.fix(1n+g,w,p,xs,bn,qs)>,N.lt_zero(x)(ord))
    case 1n+ +g GT{} 1n+ +prev:
      W.Quotient{lo,hi} = window
      +next = B.Mag.norm(B.Mag.sub(p,bn,0))
      +word = U32.sub(w,1)
      +num = Nat.mul(prev,b)
      +ev : P.Eval<r,next,num> = trial.prev(r,cap,env,b,prev,p,bn,hp,hb)
      +cmp = B.Mag.cmp(next,xs)
      +order = compare(r,cap,env,next,xs,num,x,ev,hx,Top.norm(B.Mag.sub(p,bn,0)),tx)
      select.result(r,x,b,q,qs,GT{},g,w,p,xs,bn,e,
        fix(g,cmp,prev,r,cap,env,b,x,q,word,next,xs,bn,qs,ev,hx,hb,tx,previous(w,prev,wd),{==},order,
          window,W.next.lower(b,x,q,prev,lo,ord),N.le_of_succ_le_succ(prev,Nat.add(g,q),fuel)))
