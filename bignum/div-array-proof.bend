import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./mul-kara-proof.bend as K
import ./mul-limb-proof.bend as P
import ./div-long-proof.bend as Long
import ./div-step-proof.bend as Step
import ./div-window-proof.bend as Window
import ./div-fold-proof.bend as Fold
import ./div-settle-proof.bend as S
import ./order-proof.bend as O
import ./norm-top-proof.bend as T
import ./limb-injective-proof.bend as I
import ./digit-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def impossible(e: {False{} == True{} : Bool}) -> Empty:
  T.contradiction(Equal.sym(Bool,False{},True{},e))

def left(+a: Bool,+b: Bool,e: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: e

def right(a: Bool,+b: Bool,e: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: e
    case False{}: Empty.absurd({b == True{} : Bool},impossible(e))

def below(+x: U32,+base: U32,e: {U32.is_lt(x,base) == True{} : Bool}) -> N.lt(U32.to_nat(x),U32.to_nat(base)):
  %L.u32_is_lt_nat(x,base) : {_ == True{} : Bool}
  e

def digits(+xs: M.Limbs,+e: {B.Mag.in_base(xs) == True{} : Bool}) -> M.digits(10000,xs):
  match xs:
    case Nil{}: Unit{}
    case +x <> +t:
      +a = U32.is_lt(x,10000)
      +b = B.Mag.in_base(t)
      (below(x,10000,left(a,b,e)),digits(t,right(a,b,e)))

def same(+xs: M.Limbs,+ys: M.Limbs,+e: {B.Mag.same(xs,ys) == True{} : Bool}) -> {xs == ys : M.Limbs}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} y <> u: Empty.absurd({Nil{} == y <> u : M.Limbs},impossible(e))
    case x <> t Nil{}: Empty.absurd({x <> t == Nil{} : M.Limbs},impossible(e))
    case +x <> +t +y <> +u:
      +a = U32.is_eq(x,y)
      +b = B.Mag.same(t,u)
      +hx = N.eq_of_is_eq(U32.to_nat(x),U32.to_nat(y),(%L.u32_is_eq_nat(x,y) : {_ == True{} : Bool}; left(a,b,e)))
      I.pair.same(x,y,t,u,L.u32_to_nat_inj(x,y,hx),same(t,u,right(a,b,e)))

def less(c: Cmp,+x: Nat,+y: Nat,h: O.Order(c,x,y),e: {Cmp.is_lt(c) == True{} : Bool}) -> N.lt(x,y):
  match c:
    case LT{}: h
    case EQ{}: Empty.absurd(N.lt(x,y),impossible(e))
    case GT{}: Empty.absurd(N.lt(x,y),impossible(e))

def mul(+r: Nat,+cap: Nat,env: K.Settings<r,cap>,+q: M.Limbs,+b: M.Limbs,dq: M.digits(10000,q),db: M.digits(10000,b)) ->
  P.Eval<r,B.Mag.mul(q,b),Nat.mul(M.value(r,q),M.value(r,b))>:
  +k = B.Mag.kmul.cut(q,b)
  K.kmul(r,cap,env,1n+Nat.min(k,31n),q,b,dq,db)

def exact(+r: Nat,+cap: Nat,+env: K.Settings<r,cap>,+a: M.Limbs,+b: M.Limbs,+q: M.Limbs,+s: M.Limbs,
  db: M.digits(10000,b),dq: M.digits(10000,q),ds: M.digits(10000,s),e: {B.Mag.same(B.Mag.add(s,B.Mag.mul(q,b),0),a) == True{} : Bool}) ->
  {Fold.pack(M.value(r,b),M.value(r,q),M.value(r,s)) == M.value(r,a) : Nat}:
  +p = B.Mag.mul(q,b)
  +xs = B.Mag.add(s,p,0)
  +n = Nat.mul(M.value(r,q),M.value(r,b))
  +v = Nat.add(M.value(r,s),n)
  +sum = K.add(r,cap,env,s,p,M.value(r,s),n,K.as_input(r,s,ds),mul(r,cap,env,q,b,dq,db))
  %same(xs,a,e) : {v == M.value(r,_) : Nat}
  Equal.sym(Nat,M.value(r,xs),v,K.value(r,xs,v,sum))

def accepted(+r: Nat,+cap: Nat,+env: K.Settings<r,cap>,+k: Nat,+a: M.Limbs,+b: M.Limbs,+q: M.Limbs,+s: M.Limbs,
  pos: N.lt(0n,r),div: Step.Divisor<r,k,b>,+ts: M.top.ok(s),+e: {B.Mag.accept(a,b,q,s) == True{} : Bool}) ->
  Long.State<r,M.value(r,b),M.value(r,a),(q,s)>:
  Step.Divisor{_,+db,tb,_,_,_,_} = div
  +u = B.Mag.in_base(q)
  +v = B.Mag.in_base(s)
  +lt = Cmp.is_lt(B.Mag.cmp(s,b))
  +eq = B.Mag.same(B.Mag.add(s,B.Mag.mul(q,b),0),a)
  +valid = left(Bool.and(u,v),Bool.and(lt,eq),e)
  +checks = right(Bool.and(u,v),Bool.and(lt,eq),e)
  +dq = digits(q,left(u,v,valid))
  +ds = digits(s,right(u,v,valid))
  +ord = O.compare(10000,r,Step.radix(r,cap,env),pos,s,b,ds,db,ts,tb)
  Long.State{ds,ts,less(B.Mag.cmp(s,b),M.value(r,s),M.value(r,b),ord,left(lt,eq,checks)),
    exact(r,cap,env,a,b,q,s,db,dq,ds,right(lt,eq,checks)),dq}

def bounds(+a: Nat,+b: Nat,+q: Nat,+s: Nat,+e: {Fold.pack(b,q,s) == a : Nat},h: N.lt(s,b)) -> Window.Quotient<b,a,q>:
  +p = Nat.mul(q,b)
  %e : Window.Quotient<b,_,q>
  Window.Quotient{N.le_add_left(p,s),N.add_lt_add_right(s,b,p,h)}

def unique(+a: Nat,+b: Nat,+q: Nat,+u: Nat,h: Window.Quotient<b,a,q>,k: Window.Quotient<b,a,u>) -> {q == u : Nat}:
  Window.Quotient{lo,hi} = h
  Window.Quotient{small,large} = k
  N.le_antisymm(q,u,Window.next.lower(b,a,q,u,lo,large),Window.next.lower(b,a,u,q,small,hi))

def modulus(+a: Nat,+b: Nat,+q: Nat,+s: Nat,+u: Nat,+t: Nat,eq: {q == u : Nat},
  e: {Fold.pack(b,q,s) == a : Nat},g: {Fold.pack(b,u,t) == a : Nat}) -> {s == t : Nat}:
  +p = Nat.mul(q,b)
  +same : {Nat.add(t,p) == a : Nat} = (%Equal.sym(Nat,q,u,eq) : {Fold.pack(b,_,t) == a : Nat}; g)
  N.add_right_cancel(s,p,t,Equal.trans(Nat,Nat.add(s,p),a,Nat.add(t,p),e,Equal.sym(Nat,Nat.add(t,p),a,same)))

def final(+f: U32,+q: M.Limbs,+s: M.Limbs,+u: M.Limbs,+t: M.Limbs,eq: {B.Mag.norm(q) == B.Mag.norm(u) : M.Limbs},es: {s == t : M.Limbs}) ->
  {B.Mag.divmod.fin(f,(q,s)) == B.Mag.divmod.fin(f,(u,t)) : M.Limbs & M.Limbs}:
  %es : {B.Mag.divmod.fin(f,(q,s)) == B.Mag.divmod.fin(f,(u,_)) : M.Limbs & M.Limbs}
  %eq : {B.Mag.divmod.fin(f,(q,s)) == (_,B.Mag.norm(B.Mag.dsmall(List.reverse(&2,U32,s),f,0,Nil{}))) : M.Limbs & M.Limbs}
  {==}

def agree(+r: Nat,+a: Nat,+b: Nat,+f: U32,+er: {U32.to_nat(10000) == r : Nat},+pos: N.lt(0n,r),
  x: M.Limbs & M.Limbs,y: M.Limbs & M.Limbs,h: Long.State<r,b,a,x>,k: Long.State<r,b,a,y>) ->
  {B.Mag.divmod.fin(f,x) == B.Mag.divmod.fin(f,y) : M.Limbs & M.Limbs}:
  (+q,+s) = x
  (+u,+t) = y
  Long.State{ds,ts,hs,+e,dq} = h
  Long.State{dt,tt,ht,+g,du} = k
  +qn = M.value(r,q)
  +un = M.value(r,u)
  +sn = M.value(r,s)
  +tn = M.value(r,t)
  +eq = unique(a,b,qn,un,bounds(a,b,qn,sn,e,hs),bounds(a,b,un,tn,g,ht))
  +es = modulus(a,b,qn,sn,un,tn,eq,e,g)
  +l = B.Mag.norm(q)
  +v = B.Mag.norm(u)
  +en = Equal.trans(Nat,M.value(r,l),qn,M.value(r,v),M.norm(r,q),
    Equal.trans(Nat,qn,un,M.value(r,v),eq,Equal.sym(Nat,M.value(r,v),un,M.norm(r,u))))
  final(f,q,s,u,t,I.inject(10000,r,l,v,er,pos,D.norm(10000,q,dq),D.norm(10000,u,du),T.norm(q),T.norm(u),en),
    I.inject(10000,r,s,t,er,pos,ds,dt,ts,tt,es))

def reference(+a: M.Limbs,+b: M.Limbs,+k: Nat) -> M.Limbs & M.Limbs:
  B.Mag.long(List.reverse(&2,U32,a),b,1n+k,k,B.Mag.top(b),(Nil{},Nil{}))

def choose(ok: Bool,+r: Nat,+cap: Nat,+env: K.Settings<r,cap>,+k: Nat,+f: U32,+a: M.Limbs,+b: M.Limbs,+q: M.Limbs,+s: M.Limbs,
  +pos: N.lt(0n,r),div: Step.Divisor<r,k,b>,ts: M.top.ok(s),e: {B.Mag.accept(a,b,q,s) == ok : Bool},
  ref: Long.State<r,M.value(r,b),M.value(r,a),reference(a,b,k)>) ->
  {B.Mag.divmod.fin(f,B.Mag.choose(ok,a,b,1n+k,k,B.Mag.top(b),q,s)) == B.Mag.divmod.fin(f,reference(a,b,k)) : M.Limbs & M.Limbs}:
  match ok:
    case False{}: {==}
    case True{}:
      agree(r,M.value(r,a),M.value(r,b),f,Step.radix(r,cap,env),pos,(q,s),reference(a,b,k),
        accepted(r,cap,env,k,a,b,q,s,pos,div,ts,e),ref)

def verify(+r: Nat,+cap: Nat,+env: K.Settings<r,cap>,+k: Nat,+f: U32,+a: M.Limbs,+b: M.Limbs,pair: M.Limbs & M.Limbs,
  pos: N.lt(0n,r),div: Step.Divisor<r,k,b>,ref: Long.State<r,M.value(r,b),M.value(r,a),reference(a,b,k)>) ->
  {B.Mag.divmod.fin(f,B.Mag.verify(a,b,1n+k,k,B.Mag.top(b),pair)) == B.Mag.divmod.fin(f,reference(a,b,k)) : M.Limbs & M.Limbs}:
  (+q,+s) = pair
  +t = B.Mag.norm(s)
  choose(B.Mag.accept(a,b,q,t),r,cap,env,k,f,a,b,q,t,pos,div,T.norm(s),{==},ref)

def solve(fit: Bool,+r: Nat,+cap: Nat,+env: K.Settings<r,cap>,+k: Nat,+f: U32,+a: M.Limbs,+b: M.Limbs,
  pos: N.lt(0n,r),div: Step.Divisor<r,k,b>,ref: Long.State<r,M.value(r,b),M.value(r,a),reference(a,b,k)>) ->
  {B.Mag.divmod.fin(f,B.Mag.solve.go(fit,a,b,1n+k,k,B.Mag.top(b))) == B.Mag.divmod.fin(f,reference(a,b,k)) : M.Limbs & M.Limbs}:
  match fit:
    case False{}: {==}
    case True{}: verify(r,cap,env,k,f,a,b,B.Mag.candidate(a,b,1n+k,B.Mag.top(b)),pos,div,ref)
