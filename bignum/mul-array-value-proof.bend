import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./limb-array-proof.bend as A
import ./mul-array-model.bend as R
import ./add-limbs-proof.bend as D
import ./add-proof.bend as Add
import ./sub-word-proof.bend as W
import ./mul-word-proof.bend as P
import ./mul-limb-proof.bend as E
import ./mul-school-proof.bend as S
import ./mul-split-proof.bend as Split
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# (r-1)^2 + 2(r-1) = r^2-1, so one carry covers the whole column.
def bound(+x: Nat,+m: Nat,+y: Nat,+c: Nat,+r: Nat,hx: N.lt(x,r),hm: N.lt(m,r),hy: N.lt(y,r),hc: N.lt(c,r)) ->
  N.lt(Nat.add(Nat.add(Nat.mul(x,m),y),c),Nat.mul(r,r)):
  match r:
    case 0n: Empty.absurd(N.lt(Nat.add(Nat.add(Nat.mul(x,m),y),c),0n),N.lt_zero(x)(hx))
    case 1n+ +s:
      +base : Nat = 1n+s
      +p = Nat.mul(x,m)
      +a = Nat.add(p,y)
      +b = Nat.mul(s,base)
      +u = Nat.mul(s,m)
      +h = N.add_le_add(p,y,u,s,N.mul_le_mul_right(x,s,m,N.le_of_lt_succ(x,s,hx)),N.le_of_lt_succ(y,s,hy))
      +z : N.le(a,Nat.mul(s,1n+m)) = (%Equal.sym(Nat,Nat.mul(s,1n+m),Nat.add(u,s),N.mul_succ(s,m)) : N.le(a,_); h)
      +fit = N.le_trans(a,Nat.mul(s,1n+m),b,z,N.mul_le_mul_left(1n+m,base,s,N.succ_le_of_lt(m,base,hm)))
      %Equal.sym(Nat,Nat.mul(base,base),Nat.add(b,base),N.succ_mul(s,base)) : N.lt(Nat.add(a,c),_)
      N.lt_of_le_of_lt(Nat.add(a,c),Nat.add(b,c),Nat.add(b,base),N.add_le_add_right(a,b,c,fit),N.add_lt_add_left(c,base,b,hc))

def exact(+x: U32,+m: U32,+y: U32,+c: U32,+top: Nat,+cap: {top == L.pow2(32n) : Nat},
  +h: N.lt(Nat.add(Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(y)),U32.to_nat(c)),top)) ->
  {U32.to_nat((x * m + y + c : U32)) == Nat.add(Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(y)),U32.to_nat(c)) : Nat}:
  +v = (x * m + y : U32)
  +a = Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(y))
  +b = U32.to_nat(c)
  +e = P.product.word(x,m,y,top,cap,N.lt_of_le_of_lt(a,Nat.add(a,b),top,N.le_add_right(a,b),h))
  +room : N.lt(Nat.add(U32.to_nat(v),b),top) = (%Equal.sym(Nat,U32.to_nat(v),a,e) : N.lt(Nat.add(_,b),top); h)
  %e : {U32.to_nat(U32.add(v,c)) == Nat.add(_,b) : Nat}
  D.plus.exact(v,c,top,cap,room)

def product.cons(+r: Nat,+x: Nat,+a: Nat,+m: Nat) ->
  {Nat.add(Nat.mul(x,m),Nat.mul(r,Nat.mul(a,m))) == Nat.mul(Nat.add(x,Nat.mul(r,a)),m) : Nat}:
  %N.mul_assoc(r,a,m) : {Nat.add(Nat.mul(x,m),_) == Nat.mul(Nat.add(x,Nat.mul(r,a)),m) : Nat}
  Equal.sym(Nat,Nat.mul(Nat.add(x,Nat.mul(r,a)),m),Nat.add(Nat.mul(x,m),Nat.mul(Nat.mul(r,a),m)),N.add_mul(x,Nat.mul(r,a),m))

def total(+r: Nat,xs: M.Limbs,ys: M.Limbs,m: U32,c: U32) -> Nat:
  Nat.add(Nat.add(Nat.mul(M.value(r,xs),U32.to_nat(m)),M.value(r,ys)),U32.to_nat(c))

def fold(+r: Nat,+x: U32,+xs: M.Limbs,+y: U32,+ys: M.Limbs,+m: U32,+c: U32,+w: U32,+d: U32,+carry: U32,+out: M.Limbs,
  peel: {Nat.add(U32.to_nat(d),Nat.mul(r,U32.to_nat(carry))) == U32.to_nat(w) : Nat},
  num: {U32.to_nat(w) == Nat.add(Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(y)),U32.to_nat(c)) : Nat},
  rec: {M.value(r,out) == total(r,xs,ys,m,carry) : Nat}) ->
  {M.value(r,d <> out) == total(r,x <> xs,y <> ys,m,c) : Nat}:
  +digit = U32.to_nat(d)
  +q = U32.to_nat(carry)
  +a = M.value(r,xs)
  +b = M.value(r,ys)
  +t = U32.to_nat(m)
  +u = U32.to_nat(x)
  +v = U32.to_nat(y)
  +z = U32.to_nat(c)
  %Equal.sym(Nat,M.value(r,out),total(r,xs,ys,m,carry),rec) : {Nat.add(digit,Nat.mul(r,_)) == total(r,x <> xs,y <> ys,m,c) : Nat}
  %product.cons(r,u,a,t) : {Nat.add(digit,Nat.mul(r,total(r,xs,ys,m,carry))) == Nat.add(Nat.add(_,M.value(r,y <> ys)),z) : Nat}
  D.add.fold(r,digit,q,U32.to_nat(w),Nat.mul(a,t),b,Nat.mul(u,t),v,z,peel,num)

def single(+r: Nat,+c: U32) -> {M.value(r,[c]) == U32.to_nat(c) : Nat}:
  %Equal.sym(Nat,Nat.mul(r,0n),0n,N.mul_zero(r)) : {Nat.add(U32.to_nat(c),_) == U32.to_nat(c) : Nat}
  N.add_zero(U32.to_nat(c))

def column(+r: Nat,+x: U32,+t: M.Limbs,+y: U32,+u: M.Limbs,+m: U32,+c: U32,+w: U32,+d: U32,+q: U32,
  ed: {U32.mod((x * m + y + c : U32),10000) == d : U32},eq: {U32.div((x * m + y + c : U32),10000) == q : U32},
  hd: N.lt(U32.to_nat(d),U32.to_nat(10000)),
  num: {U32.to_nat(w) == Nat.add(Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(y)),U32.to_nat(c)) : Nat},
  peel: {Nat.add(U32.to_nat(d),Nat.mul(r,U32.to_nat(q))) == U32.to_nat(w) : Nat},
  rec: E.Eval<r,R.row(t,u,m,q),total(r,t,u,m,q)>) -> E.Eval<r,R.row(x <> t,y <> u,m,c),total(r,x <> t,y <> u,m,c)>:
  E.Eval{ds,e} = rec
  +n = total(r,x <> t,y <> u,m,c)
  +word = (x * m + y + c : U32)
  %Equal.sym(U32,U32.mod(word,10000),d,ed) : E.Eval<r,_ <> R.row(t,u,m,U32.div(word,10000)),n>
  %Equal.sym(U32,U32.div(word,10000),q,eq) : E.Eval<r,d <> R.row(t,u,m,_),n>
  E.Eval{(hd,ds),fold(r,x,t,y,u,m,c,w,d,q,R.row(t,u,m,q),peel,num,e)}

def row(+r: Nat,+top: Nat,+er: {U32.to_nat(10000) == r : Nat},+cap: {top == L.pow2(32n) : Nat},
  +fit: N.le(Nat.mul(r,r),top),+pos: N.lt(0n,U32.to_nat(10000)),+xs: M.Limbs,+ys: M.Limbs,+m: U32,+c: U32,
  +hm: N.lt(U32.to_nat(m),r),hc: N.lt(U32.to_nat(c),r),dx: M.digits(10000,xs),dy: M.digits(10000,ys),
  len: {B.Mag.len(ys) == B.Mag.len(xs) : Nat}) -> E.Eval<r,R.row(xs,ys,m,c),total(r,xs,ys,m,c)>:
  match xs ys:
    case Nil{} Nil{}:
      %Equal.sym(Nat,Nat.add(0n,U32.to_nat(c)),U32.to_nat(c),N.zero_add(U32.to_nat(c))) : E.Eval<r,[c],_>
      E.Eval{(E.to.base(r,c,er,hc),Unit{}),single(r,c)}
    case Nil{} +y <> +u:
      Empty.absurd(E.Eval<r,[c],total(r,Nil{},y <> u,m,c)>,R.mismatch(B.Mag.len(u),Equal.sym(Nat,1n+B.Mag.len(u),0n,len)))
    case +x <> +t Nil{}:
      Empty.absurd(E.Eval<r,R.row(x <> t,Nil{},m,c),total(r,x <> t,Nil{},m,c)>,R.mismatch(B.Mag.len(t),len))
    case +x <> +t +y <> +u:
      (hx,tx) = dx
      (hy,ty) = dy
      +a = U32.to_nat(x)
      +b = U32.to_nat(y)
      +n = Nat.add(Nat.add(Nat.mul(a,U32.to_nat(m)),b),U32.to_nat(c))
      +w = (x * m + y + c : U32)
      +q = U32.div(w,10000)
      +h = bound(a,U32.to_nat(m),b,U32.to_nat(c),r,D.digit_nat(r,x,hx,er),hm,D.digit_nat(r,y,hy,er),hc)
      +num = exact(x,m,y,c,top,cap,N.lt_of_lt_of_le(n,Nat.mul(r,r),top,h,fit))
      +room = D.word.lt(w,n,Nat.mul(r,r),num,h)
      +cast = Equal.cong(Nat,Nat,v => Nat.mul(r,v),U32.to_nat(10000),r,er)
      +qc = D.div.small(w,10000,r,pos,(%Equal.sym(Nat,Nat.mul(r,U32.to_nat(10000)),Nat.mul(r,r),cast) : N.lt(U32.to_nat(w),_); room))
      column(r,x,t,y,u,m,c,w,U32.mod(w,10000),q,{==},{==},W.remainder(w,10000,U32.to_nat(10000),pos,{==}),
        num,Add.peel(w,10000,r,er,pos),row(r,top,er,cap,fit,pos,t,u,m,q,hm,qc,tx,ty,N.succ_inj(B.Mag.len(u),B.Mag.len(t),len)))

def result(+r: Nat,a: M.Limbs,b: M.Limbs,ys: M.Limbs) -> Nat:
  Nat.add(Nat.mul(M.value(r,a),M.value(r,b)),M.value(r,ys))

def step(+r: Nat,+x: Nat,+a: Nat,+b: Nat,+y: Nat,+l: Nat,+u: Nat,+t: Nat,
  low: {Nat.add(l,Nat.mul(r,u)) == Nat.add(Nat.add(Nat.mul(b,x),y),0n) : Nat},
  high: {t == Nat.add(Nat.mul(a,b),u) : Nat}) ->
  {Nat.add(l,Nat.mul(r,t)) == Nat.add(Nat.mul(Nat.add(x,Nat.mul(r,a)),b),y) : Nat}:
  +p = Nat.mul(b,x)
  +q = Nat.mul(a,b)
  +w = Nat.add(p,y)
  +out = Nat.add(Nat.mul(Nat.add(x,Nat.mul(r,a)),b),y)
  +split = Equal.trans(Nat,Nat.add(l,Nat.mul(r,u)),Nat.add(w,0n),w,low,N.add_zero(w))
  %Equal.sym(Nat,t,Nat.add(q,u),high) : {Nat.add(l,Nat.mul(r,_)) == out : Nat}
  %S.school.form(r,x,a,b) : {Nat.add(l,Nat.mul(r,Nat.add(q,u))) == Nat.add(_,y) : Nat}
  Equal.trans(Nat,Nat.add(l,Nat.mul(r,Nat.add(q,u))),Nat.add(w,Nat.mul(r,q)),Nat.add(Nat.add(p,Nat.mul(r,q)),y),
    Add.fold_step(r,u,l,w,q,split),D.swap_last(p,y,Nat.mul(r,q)))



def rest(+x: U32,+xs: M.Limbs,d: M.digits(10000,x <> xs)) -> M.digits(10000,xs):
  (_,t) = d
  t

def join(+r: Nat,+x: U32,+a: M.Limbs,+b: M.Limbs,+ys: M.Limbs,+l: U32,+u: M.Limbs,
  low: E.Eval<r,l <> u,total(r,b,ys,x,0)>,high: E.Eval<r,R.rows(a,b,u),result(r,a,b,u)>) ->
  E.Eval<r,l <> R.rows(a,b,u),result(r,x <> a,b,ys)>:
  E.Eval{dl,el} = low
  (h,_) = dl
  E.Eval{dh,eh} = high
  E.Eval{(h,dh),step(r,U32.to_nat(x),M.value(r,a),M.value(r,b),M.value(r,ys),U32.to_nat(l),M.value(r,u),M.value(r,R.rows(a,b,u)),el,eh)}

def digits(+r: Nat,+xs: M.Limbs,n: Nat,h: E.Eval<r,xs,n>) -> M.digits(10000,xs):
  E.Eval{ds,_} = h
  ds

def rows(+r: Nat,+top: Nat,+er: {U32.to_nat(10000) == r : Nat},+cap: {top == L.pow2(32n) : Nat},
  +fit: N.le(Nat.mul(r,r),top),+pos: N.lt(0n,U32.to_nat(10000)),+a: M.Limbs,+b: M.Limbs,+ys: M.Limbs,
  da: M.digits(10000,a),+db: M.digits(10000,b),dy: M.digits(10000,ys),len: {B.Mag.len(ys) == B.Mag.len(b) : Nat}) ->
  E.Eval<r,R.rows(a,b,ys),result(r,a,b,ys)>:
  match a:
    case Nil{}: E.Eval{dy,Equal.sym(Nat,Nat.add(0n,M.value(r,ys)),M.value(r,ys),N.zero_add(M.value(r,ys)))}
    case +x <> +t:
      (dx,dt) = da
      +z = R.row(b,ys,x,0)
      +l = A.head(z)
      +u = A.tail(z)
      +n = total(r,b,ys,x,0)
      +lo : E.Eval<r,l <> u,n> =
        (%Equal.sym(M.Limbs,l <> u,z,R.row.split(b,ys,x,0)) : E.Eval<r,_,n>;
         row(r,top,er,cap,fit,pos,b,ys,x,0,D.digit_nat(r,x,dx,er),(%er : N.lt(0n,_); pos),db,dy,len))
      +du = rest(l,u,digits(r,l <> u,n,lo))
      join(r,x,t,b,ys,l,u,lo,rows(r,top,er,cap,fit,pos,t,b,u,dt,db,du,R.tail.len(b,ys,x,0)))

def product(+r: Nat,+top: Nat,+er: {U32.to_nat(10000) == r : Nat},cap: {top == L.pow2(32n) : Nat},
  fit: N.le(Nat.mul(r,r),top),+pos: N.lt(0n,U32.to_nat(10000)),+a: M.Limbs,+b: M.Limbs,
  da: M.digits(10000,a),db: M.digits(10000,b)) -> E.Eval<r,R.product(a,b),Nat.mul(M.value(r,a),M.value(r,b))>:
  +k = B.Mag.len(b)
  +ys = B.Mag.zeros(k,Nil{})
  +n = Nat.mul(M.value(r,a),M.value(r,b))
  +zero = Equal.trans(Nat,M.value(r,ys),Nat.mul(Split.place(r,k),0n),0n,Split.zeros(r,k,Nil{}),N.mul_zero(Split.place(r,k)))
  +e = Equal.trans(Nat,result(r,a,b,ys),Nat.add(n,0n),n,Equal.cong(Nat,Nat,v => Nat.add(n,v),M.value(r,ys),0n,zero),N.add_zero(n))
  S.eval.cast(r,R.product(a,b),result(r,a,b,ys),n,e,rows(r,top,er,cap,fit,pos,a,b,ys,da,db,Split.zeros.digits(10000,k,Nil{},pos,Unit{}),R.zeros.len(k)))
