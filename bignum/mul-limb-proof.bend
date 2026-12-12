import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./add-proof.bend as D
import ./add-limbs-proof.bend as A
import ./sub-word-proof.bend as W
import ./mul-word-proof.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Eval<-r: Nat,-xs: M.Limbs,-n: Nat> is Data:
  Eval{digits: M.digits(10000,xs), value: {M.value(r,xs) == n : Nat}}

def to.base(+r: Nat,+d: U32,e: {U32.to_nat(10000) == r : Nat},h: N.lt(U32.to_nat(d),r)) -> N.lt(U32.to_nat(d),U32.to_nat(10000)):
  %Equal.sym(Nat,U32.to_nat(10000),r,e) : N.lt(U32.to_nat(d),_)
  h

def lone.valid(z: Bool,+x: U32,h: N.lt(U32.to_nat(x),U32.to_nat(10000))) -> M.digits(10000,B.Mag.lone(z,x)):
  match z:
    case True{}: Unit{}
    case False{}: (h,Unit{})

def lone.eval(+r: Nat,+c: U32,h: N.lt(U32.to_nat(c),U32.to_nat(10000))) ->
  Eval<r,B.Mag.lone(U32.is_zero(c),c),U32.to_nat(c)>:
  Eval{lone.valid(U32.is_zero(c),c,h),M.lone(U32.is_zero(c),r,c,{==})}

def base.case(+r: Nat,+m: U32,+c: U32,h: N.lt(U32.to_nat(c),U32.to_nat(10000))) ->
  Eval<r,B.Mag.mul1(Nil{},m,c),Nat.add(Nat.mul(0n,U32.to_nat(m)),U32.to_nat(c))>:
  %Equal.sym(Nat,Nat.add(0n,U32.to_nat(c)),U32.to_nat(c),N.zero_add(U32.to_nat(c))) : Eval<r,B.Mag.lone(U32.is_zero(c),c),_>
  lone.eval(r,c,h)

def join.value(+r: Nat,+x: U32,+m: U32,+c: U32,+a: M.Limbs,+q: U32,+d: U32,+word: U32,
  +out: M.Limbs,e: {M.value(r,out) == Nat.add(Nat.mul(M.value(r,a),U32.to_nat(m)),U32.to_nat(q)) : Nat},
  peel: {Nat.add(U32.to_nat(d),Nat.mul(r,U32.to_nat(q))) == U32.to_nat(word) : Nat},
  total: {U32.to_nat(word) == Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(c)) : Nat}) ->
  {M.value(r,d <> out) == Nat.add(Nat.mul(M.value(r,x <> a),U32.to_nat(m)),U32.to_nat(c)) : Nat}:
  %Equal.sym(Nat,M.value(r,out),Nat.add(Nat.mul(M.value(r,a),U32.to_nat(m)),U32.to_nat(q)),e) :
    {Nat.add(U32.to_nat(d),Nat.mul(r,_)) == Nat.add(Nat.mul(M.value(r,x <> a),U32.to_nat(m)),U32.to_nat(c)) : Nat}
  P.fold(r,U32.to_nat(x),M.value(r,a),U32.to_nat(m),U32.to_nat(c),U32.to_nat(q),U32.to_nat(d),U32.to_nat(word),peel,total)

def join(+r: Nat,+x: U32,+m: U32,+c: U32,+a: M.Limbs,+w: U32,+d: U32,+q: U32,
  ed: {U32.mod(U32.add(U32.mul(x,m),c),10000) == d : U32},
  eq: {U32.div(U32.add(U32.mul(x,m),c),10000) == q : U32},
  hd: N.lt(U32.to_nat(d),U32.to_nat(10000)),
  peel: {Nat.add(U32.to_nat(d),Nat.mul(r,U32.to_nat(q))) == U32.to_nat(w) : Nat},
  total: {U32.to_nat(w) == Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(c)) : Nat},
  tail: Eval<r,B.Mag.mul1(a,m,q),Nat.add(Nat.mul(M.value(r,a),U32.to_nat(m)),U32.to_nat(q))>) ->
  Eval<r,B.Mag.mul1(x <> a,m,c),Nat.add(Nat.mul(M.value(r,x <> a),U32.to_nat(m)),U32.to_nat(c))>:
  Eval{td,te} = tail
  +sum = U32.add(U32.mul(x,m),c)
  +t = Nat.add(Nat.mul(M.value(r,x <> a),U32.to_nat(m)),U32.to_nat(c))
  %Equal.sym(U32,U32.mod(sum,10000),d,ed) : Eval<r,_ <> B.Mag.mul1(a,m,U32.div(sum,10000)),t>
  %Equal.sym(U32,U32.div(sum,10000),q,eq) : Eval<r,d <> B.Mag.mul1(a,m,_),t>
  Eval{(hd,td),join.value(r,x,m,c,a,q,d,w,B.Mag.mul1(a,m,q),te,peel,total)}

def mul1(+r: Nat,+top: Nat,+er: {U32.to_nat(10000) == r : Nat},+cap: {top == L.pow2(32n) : Nat},
  +fit: N.le(Nat.mul(r,r),top),+pos: N.lt(0n,U32.to_nat(10000)),+a: M.Limbs,+m: U32,+c: U32,
  +hm: N.lt(U32.to_nat(m),r),hc: N.lt(U32.to_nat(c),r),da: M.digits(10000,a)) ->
  Eval<r,B.Mag.mul1(a,m,c),Nat.add(Nat.mul(M.value(r,a),U32.to_nat(m)),U32.to_nat(c))>:
  match a:
    case Nil{}: base.case(r,m,c,to.base(r,c,er,hc))
    case +x <> +xs:
      (dx,ds) = da
      +xn = U32.to_nat(x)
      +mn = U32.to_nat(m)
      +cn = U32.to_nat(c)
      +bound = P.bound(xn,mn,cn,r,A.digit_nat(r,x,dx,er),hm,hc)
      +n = Nat.add(Nat.mul(xn,mn),cn)
      +w = U32.add(U32.mul(x,m),c)
      +total = P.product.word(x,m,c,top,cap,N.lt_of_lt_of_le(n,Nat.mul(r,r),top,bound,fit))
      +b = U32.to_nat(10000)
      +room = A.word.lt(w,n,Nat.mul(r,r),total,bound)
      +cast = Equal.cong(Nat,Nat,y => Nat.mul(r,y),b,r,er)
      +q = U32.div(w,10000)
      +r0 = U32.mod(w,10000)
      +qc = A.div.small(w,10000,r,pos,(%Equal.sym(Nat,Nat.mul(r,b),Nat.mul(r,r),cast) : N.lt(U32.to_nat(w),_); room))
      +digit = W.remainder(w,10000,b,pos,{==})
      join(r,x,m,c,xs,w,r0,q,{==},{==},digit,D.peel(w,10000,r,er,pos),total,mul1(r,top,er,cap,fit,pos,xs,m,q,hm,qc,ds))
