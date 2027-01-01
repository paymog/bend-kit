import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./order-proof.bend as O
import ./mul-word-proof.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/u32.bend as U

def at.digit(+base: U32,+k: Nat,+xs: M.Limbs,+pos: N.lt(0n,U32.to_nat(base)),d: M.digits(base,xs)) ->
  N.lt(U32.to_nat(B.Mag.at(xs,k)),U32.to_nat(base)):
  match k xs:
    case 0n Nil{}: pos
    case 1n+j Nil{}: pos
    case 0n x <> t:
      (hd,td) = d
      hd
    case 1n+j x <> +t:
      (hd,td) = d
      at.digit(base,j,t,pos,td)

def pair.room(+r: Nat,+h: Nat,+l: Nat,hi: N.lt(h,r),lo: N.lt(l,r)) -> N.lt(Nat.add(Nat.mul(h,r),l),Nat.mul(r,r)):
  +hr = Nat.mul(h,r)
  +rh = Nat.mul(r,h)
  +rr = Nat.mul(r,r)
  +s = Nat.add(hr,l)
  +t = Nat.add(l,rh)
  +e = Equal.trans(Nat,s,Nat.add(l,hr),t,N.add_comm(hr,l),Equal.cong(Nat,Nat,n => Nat.add(l,n),hr,rh,N.mul_comm(h,r)))
  +b : N.lt(t,rr) = (%Equal.sym(Nat,Nat.add(0n,rr),rr,N.zero_add(rr)) : N.lt(t,_); O.lift_lt(r,l,0n,h,r,lo,hi))
  %Equal.sym(Nat,s,t,e) : N.lt(_,rr)
  b

def pair(+base: U32,+h: U32,+l: U32,+r: Nat,+cap: Nat,er: {U32.to_nat(base) == r : Nat},ec: {cap == L.pow2(32n) : Nat},
  fit: N.le(Nat.mul(r,r),cap),hi: N.lt(U32.to_nat(h),r),lo: N.lt(U32.to_nat(l),r)) ->
  {U32.to_nat(U32.add(U32.mul(h,base),l)) == Nat.add(U32.to_nat(l),Nat.mul(r,U32.to_nat(h))) : Nat}:
  +hn = U32.to_nat(h)
  +ln = U32.to_nat(l)
  +b = U32.to_nat(base)
  +x = Nat.add(Nat.mul(hn,b),ln)
  +y = Nat.add(Nat.mul(hn,r),ln)
  +out = Nat.add(ln,Nat.mul(r,hn))
  +e = Equal.cong(Nat,Nat,n => Nat.add(Nat.mul(hn,n),ln),b,r,er)
  +room : N.lt(x,cap) = (%Equal.sym(Nat,x,y,e) : N.lt(_,cap); N.lt_of_lt_of_le(y,Nat.mul(r,r),cap,pair.room(r,hn,ln,hi,lo),fit))
  Equal.trans(Nat,U32.to_nat(U32.add(U32.mul(h,base),l)),x,out,P.product.word(h,base,l,cap,ec,room),
    Equal.trans(Nat,x,y,out,e,Equal.trans(Nat,y,Nat.add(ln,Nat.mul(hn,r)),out,N.add_comm(Nat.mul(hn,r),ln),
      Equal.cong(Nat,Nat,w => Nat.add(ln,w),Nat.mul(hn,r),Nat.mul(r,hn),N.mul_comm(hn,r)))))

def estimate(+word: U32,+vt: U32,+limit: U32,+x: Nat,+v: Nat,+c: Nat,
  en: {U32.to_nat(word) == x : Nat},ev: {U32.to_nat(vt) == v : Nat},ec: {U32.to_nat(limit) == c : Nat},pos: N.lt(0n,U32.to_nat(vt))) ->
  {U32.to_nat(U32.min(U32.div(word,vt),limit)) == Nat.min(Nat.div(x,v),c) : Nat}:
  +d = U32.div(word,vt)
  +n = U32.to_nat(word)
  +t = U32.to_nat(vt)
  +k = U32.to_nat(limit)
  +dq = Equal.trans(Nat,U32.to_nat(d),Nat.div(n,t),Nat.div(x,v),L.u32_div_nat(word,vt,pos),
    Equal.trans(Nat,Nat.div(n,t),Nat.div(x,t),Nat.div(x,v),Equal.cong(Nat,Nat,y => Nat.div(y,t),n,x,en),
      Equal.cong(Nat,Nat,y => Nat.div(x,y),t,v,ev)))
  Equal.trans(Nat,U32.to_nat(U32.min(d,limit)),Nat.min(U32.to_nat(d),k),Nat.min(Nat.div(x,v),c),U.u32_min_to_nat(d,limit),
    Equal.trans(Nat,Nat.min(U32.to_nat(d),k),Nat.min(Nat.div(x,v),k),Nat.min(Nat.div(x,v),c),
      Equal.cong(Nat,Nat,y => Nat.min(y,k),U32.to_nat(d),Nat.div(x,v),dq),
      Equal.cong(Nat,Nat,y => Nat.min(Nat.div(x,v),y),k,c,ec)))
