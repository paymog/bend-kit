import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./add-default-proof.bend as A
import ./digit-proof.bend as Digits
import ./mul-limb-proof.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def eval.cast(+r: Nat,+xs: M.Limbs,+a: Nat,+b: Nat,e: {a == b : Nat},h: P.Eval<r,xs,a>) -> P.Eval<r,xs,b>:
  %e : P.Eval<r,xs,_>
  h

def scale.case(+r: Nat,+top: Nat,+er: {U32.to_nat(10000) == r : Nat},cap: {top == L.pow2(32n) : Nat},
  fit: N.le(Nat.mul(r,r),top),+pos: N.lt(0n,U32.to_nat(10000)),+xs: M.Limbs,z: Bool,+m: U32,
  zero: {U32.is_zero(m) == z : Bool},hm: N.lt(U32.to_nat(m),r),dx: M.digits(10000,xs)) ->
  P.Eval<r,B.Mag.scale.go(z,xs,m),Nat.mul(M.value(r,xs),U32.to_nat(m))>:
  match z:
    case True{}:
      %Equal.sym(Nat,U32.to_nat(m),0n,M.zero.eq(m,zero)) : P.Eval<r,Nil{},Nat.mul(M.value(r,xs),_)>
      P.Eval{Unit{},Equal.sym(Nat,Nat.mul(M.value(r,xs),0n),0n,N.mul_zero(M.value(r,xs)))}
    case False{}:
      +n = Nat.mul(M.value(r,xs),U32.to_nat(m))
      eval.cast(r,B.Mag.mul1(xs,m,0),Nat.add(n,0n),n,N.add_zero(n),
        P.mul1(r,top,er,cap,fit,pos,xs,m,0,hm,(%er : N.lt(0n,_); pos),dx))

def put.empty(+r: Nat,+xs: M.Limbs,dx: M.digits(10000,xs),z: N.lt(U32.to_nat(0),U32.to_nat(10000))) ->
  P.Eval<r,B.Mag.school.put(Nil{},xs),Nat.add(0n,Nat.mul(r,M.value(r,xs)))>:
  P.Eval{Digits.cons(10000,0,xs,z,dx),M.cons(r,0,xs)}

def put.nonempty(+r: Nat,+h: U32,+t: M.Limbs,+xs: M.Limbs,dh: N.lt(U32.to_nat(h),U32.to_nat(10000)),
  dt: M.digits(10000,B.Mag.add(t,xs,0)),
  sum: {M.value(r,B.Mag.add(t,xs,0)) == Nat.add(M.value(r,t),M.value(r,xs)) : Nat}) ->
  P.Eval<r,B.Mag.school.put(h <> t,xs),Nat.add(M.value(r,h <> t),Nat.mul(r,M.value(r,xs)))>:
  +v = B.Mag.add(t,xs,0)
  +head = U32.to_nat(h)
  +a = M.value(r,t)
  +b = M.value(r,xs)
  +ra = Nat.mul(r,a)
  +rb = Nat.mul(r,b)
  +goal = Nat.add(Nat.add(head,ra),rb)
  +eq = Equal.trans(Nat,M.value(r,B.Mag.cons(h,v)),Nat.add(head,Nat.mul(r,M.value(r,v))),goal,M.cons(r,h,v),
    Equal.trans(Nat,Nat.add(head,Nat.mul(r,M.value(r,v))),Nat.add(head,Nat.mul(r,Nat.add(a,b))),goal,
      Equal.cong(Nat,Nat,n => Nat.add(head,Nat.mul(r,n)),M.value(r,v),Nat.add(a,b),sum),
      Equal.trans(Nat,Nat.add(head,Nat.mul(r,Nat.add(a,b))),Nat.add(head,Nat.add(ra,rb)),goal,
        Equal.cong(Nat,Nat,n => Nat.add(head,n),Nat.mul(r,Nat.add(a,b)),Nat.add(ra,rb),N.mul_add(r,a,b)),
        Equal.sym(Nat,goal,Nat.add(head,Nat.add(ra,rb)),N.add_assoc(head,ra,rb)))))
  P.Eval{Digits.cons(10000,h,v,dh,dt),eq}

def put(+r: Nat,+top: Nat,+er: {U32.to_nat(10000) == r : Nat},+cap: {top == L.pow2(32n) : Nat},
  +fit: N.le(Nat.mul(2n,r),top),+pos: N.lt(0n,U32.to_nat(10000)),two: N.le(2n,r),+p: M.Limbs,+q: M.Limbs,
  dp: M.digits(10000,p),+dq: M.digits(10000,q)) ->
  P.Eval<r,B.Mag.school.put(p,q),Nat.add(M.value(r,p),Nat.mul(r,M.value(r,q)))>:
  match p:
    case Nil{}: put.empty(r,q,dq,pos)
    case +h <> +t:
      (hd,+td) = dp
      put.nonempty(r,h,t,q,hd,Digits.add(r,top,er,cap,fit,pos,two,t,q,0,{==},td,dq),A.limbs(r,top,t,q,er,cap,fit,pos,td,dq))

def school.form(+r: Nat,+h: Nat,+a: Nat,+b: Nat) ->
  {Nat.add(Nat.mul(b,h),Nat.mul(r,Nat.mul(a,b))) == Nat.mul(Nat.add(h,Nat.mul(r,a)),b) : Nat}:
  +base = Nat.mul(r,a)
  +p = Nat.mul(h,b)
  +q = Nat.mul(r,Nat.mul(a,b))
  %Equal.sym(Nat,Nat.mul(b,h),p,N.mul_comm(b,h)) : {Nat.add(_,q) == Nat.mul(Nat.add(h,base),b) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(h,base),b),Nat.add(p,Nat.mul(base,b)),N.add_mul(h,base,b)) : {Nat.add(p,q) == _ : Nat}
  Equal.cong(Nat,Nat,n => Nat.add(p,n),q,Nat.mul(base,b),Equal.sym(Nat,Nat.mul(base,b),q,N.mul_assoc(r,a,b)))

def row(+a: M.Limbs,+b: M.Limbs,+m: U32,+c: U32,+w: U32) ->
  {B.Mag.row(a,b,m,c,w) == B.Mag.add(B.Mag.mul1(a,m,c),b,w) : M.Limbs}:
  match a b:
    case Nil{} s: {==}
    case x <> xs Nil{}: {==}
    case +x <> +xs +y <> +ys:
      +p = (x * m + c : U32)
      +s = (p % 10000 + y + w : U32)
      +q = (p / 10000 : U32)
      +v = (s / 10000 : U32)
      Equal.cong(M.Limbs,M.Limbs,t => (s % 10000 : U32) <> t,
        B.Mag.row(xs,ys,m,q,v),B.Mag.add(B.Mag.mul1(xs,m,q),ys,v),row(xs,ys,m,q,v))

def row.put(z: Bool,+b: M.Limbs,+m: U32,+r: M.Limbs) ->
  {B.Mag.school.put(B.Mag.scale.go(z,b,m),r) == B.Mag.row.put(z,b,m,r) : M.Limbs}:
  match z b:
    case True{} s: {==}
    case False{} Nil{}: {==}
    case False{} +x <> +xs:
      +p = (x * m + 0 : U32)
      +q = (p / 10000 : U32)
      +a = B.Mag.add(B.Mag.mul1(xs,m,q),r,0)
      +v = B.Mag.row(xs,r,m,q,0)
      Equal.cong(M.Limbs,M.Limbs,t => B.Mag.cons((p % 10000 : U32),t),a,v,
        Equal.sym(M.Limbs,v,a,row(xs,r,m,q,0)))

def school.join(+r: Nat,+top: Nat,er: {U32.to_nat(10000) == r : Nat},cap: {top == L.pow2(32n) : Nat},
  fit: N.le(Nat.mul(2n,r),top),pos: N.lt(0n,U32.to_nat(10000)),two: N.le(2n,r),+h: U32,+xs: M.Limbs,+ys: M.Limbs,
  low: P.Eval<r,B.Mag.scale(ys,h),Nat.mul(M.value(r,ys),U32.to_nat(h))>,
  high: P.Eval<r,B.Mag.school(xs,ys),Nat.mul(M.value(r,xs),M.value(r,ys))>) ->
  P.Eval<r,B.Mag.school(h <> xs,ys),Nat.mul(M.value(r,h <> xs),M.value(r,ys))>:
  P.Eval{dl,el} = low
  P.Eval{dh,eh} = high
  +p = B.Mag.scale(ys,h)
  +q = B.Mag.school(xs,ys)
  +a = M.value(r,xs)
  +b = M.value(r,ys)
  +target = Nat.mul(M.value(r,h <> xs),b)
  +init = Nat.add(M.value(r,p),Nat.mul(r,M.value(r,q)))
  +mid = Nat.add(Nat.mul(b,U32.to_nat(h)),Nat.mul(r,Nat.mul(a,b)))
  +first = Nat.add(Nat.mul(b,U32.to_nat(h)),Nat.mul(r,M.value(r,q)))
  +ee = Equal.trans(Nat,init,mid,target,
    Equal.trans(Nat,init,first,mid,
      Equal.cong(Nat,Nat,u => Nat.add(u,Nat.mul(r,M.value(r,q))),M.value(r,p),Nat.mul(b,U32.to_nat(h)),el),
      Equal.cong(Nat,Nat,v => Nat.add(Nat.mul(b,U32.to_nat(h)),Nat.mul(r,v)),M.value(r,q),Nat.mul(a,b),eh)),
    school.form(r,U32.to_nat(h),a,b))
  %row.put(U32.is_zero(h),ys,h,q) : P.Eval<r,_,target>
  eval.cast(r,B.Mag.school.put(p,q),init,target,ee,put(r,top,er,cap,fit,pos,two,p,q,dl,dh))

def school(+r: Nat,+top: Nat,+er: {U32.to_nat(10000) == r : Nat},+cap: {top == L.pow2(32n) : Nat},
  +fit_mul: N.le(Nat.mul(r,r),top),+fit_add: N.le(Nat.mul(2n,r),top),+pos: N.lt(0n,U32.to_nat(10000)),+two: N.le(2n,r),
  +xs: M.Limbs,+ys: M.Limbs,dx: M.digits(10000,xs),+dy: M.digits(10000,ys)) ->
  P.Eval<r,B.Mag.school(xs,ys),Nat.mul(M.value(r,xs),M.value(r,ys))>:
  match xs:
    case Nil{}: P.Eval{Unit{},{==}}
    case +h <> +t:
      (hd,td) = dx
      school.join(r,top,er,cap,fit_add,pos,two,h,t,ys,
        scale.case(r,top,er,cap,fit_mul,pos,ys,U32.is_zero(h),h,{==},(%er : N.lt(U32.to_nat(h),_); hd),dy),
        school(r,top,er,cap,fit_mul,fit_add,pos,two,t,ys,td,dy))
