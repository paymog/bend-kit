import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./sub-word-proof.bend as R
import ./text-digits-proof.bend as D
import ./text-top-proof.bend as Top
import ./text-d4-proof.bend as D4
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def digit.subst(-P: U32 -> Data,+a: U32,+b: U32,e: {a == b : U32},h: P(b)) -> P(a):
  %Equal.sym(U32,a,b,e) : P(_)
  h

def digit.elim.nat(-P: U32 -> Data,+w: U32,n: Nat,e: {U32.to_nat(w) == n : Nat},h: N.lt(n,10n),
  p0: P(0),p1: P(1),p2: P(2),p3: P(3),p4: P(4),p5: P(5),p6: P(6),p7: P(7),p8: P(8),p9: P(9)) -> P(w):
  match n:
    case 0n: digit.subst(P,w,0,L.u32_to_nat_inj(w,0,e),p0)
    case 1n: digit.subst(P,w,1,L.u32_to_nat_inj(w,1,e),p1)
    case 2n: digit.subst(P,w,2,L.u32_to_nat_inj(w,2,e),p2)
    case 3n: digit.subst(P,w,3,L.u32_to_nat_inj(w,3,e),p3)
    case 4n: digit.subst(P,w,4,L.u32_to_nat_inj(w,4,e),p4)
    case 5n: digit.subst(P,w,5,L.u32_to_nat_inj(w,5,e),p5)
    case 6n: digit.subst(P,w,6,L.u32_to_nat_inj(w,6,e),p6)
    case 7n: digit.subst(P,w,7,L.u32_to_nat_inj(w,7,e),p7)
    case 8n: digit.subst(P,w,8,L.u32_to_nat_inj(w,8,e),p8)
    case 9n: digit.subst(P,w,9,L.u32_to_nat_inj(w,9,e),p9)
    case 10n+ +k: Empty.absurd(P(w),N.lt_irrefl(10n)(N.lt_of_le_of_lt(10n,10n+k,10n,N.le_add_right(10n,k),h)))

def digit.elim(-P: U32 -> Data,+w: U32,h: N.lt(U32.to_nat(w),10n),
  p0: P(0),p1: P(1),p2: P(2),p3: P(3),p4: P(4),p5: P(5),p6: P(6),p7: P(7),p8: P(8),p9: P(9)) -> P(w):
  digit.elim.nat(P,w,U32.to_nat(w),{==},h,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9)

type Digit<-c: U32> is Data:
  Digit{word: U32, bound: N.lt(U32.to_nat(word),10n), ascii: {c == U32.add(48,word) : U32}}

def All(s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{Chr{c},t}: +Sigma<Digit<c>,_ => All(t)>

def Nonempty(s: String) -> Data:
  match s:
    case SNil{}: Empty
    case SCon{c,t}: Unit

def append(+a: String,+b: String,da: All(a),db: All(b)) -> All(a ++ b):
  match a:
    case SNil{}: db
    case SCon{Chr{c},+t}:
      (h,tail) = da
      (h,append(t,b,tail,db))

def render(+xs: M.Limbs,+s: String,d: M.digits(10,xs),rest: All(s)) -> All(D.render(xs,s)):
  match xs:
    case Nil{}: rest
    case +x <> +t:
      (h,tail) = d
      (Digit{x,h,{==}},render(t,s,tail,rest))

def go.case(z: Bool,+g: Nat,+x: U32,+s: String,h: All(s),rec: All(U32.show.go(g,U32.div(x,10),SCon{B.Mag.dig(U32.mod(x,10)),s}))) ->
  All(U32.show.fin(g,s,x,z)):
  match z:
    case True{}: h
    case False{}: rec

def go(f: Nat,+x: U32,+s: String,+h: All(s)) -> All(U32.show.go(f,x,s)):
  match f:
    case 0n: h
    case 1n+ +g:
      +d = U32.mod(x,10)
      go.case(U32.is_zero(x),g,x,s,h,go(g,U32.div(x,10),SCon{B.Mag.dig(d),s},(Digit{d,R.remainder(x,10,10n,{==},{==}),{==}},h)))

def u32.case(z: Bool,+x: U32,h: All(U32.show.go(10n,x,SNil{}))) -> All(U32.show.if(x,z)):
  match z:
    case True{}: (Digit{0,{==},{==}},Unit{})
    case False{}: h

def u32.all(+x: U32) -> All(U32.show(x)):
  u32.case(U32.is_zero(x),x,go(10n,x,SNil{},Unit{}))

def mag(+xs: M.Limbs,+s: String,d: M.digits(10000,xs),rest: All(s)) -> All(B.Mag.show(xs,s)):
  match xs:
    case Nil{}: rest
    case +x <> Nil{}:
      %Top.render(U32.is_zero(x),x,s) : All(_)
      append(U32.show(x),s,u32.all(x),rest)
    case +x <> +y <> +t:
      (h,tail) = d
      mag(y <> t,B.Mag.d4(x,s),tail,render(D4.unpack(x),s,D4.valid(x,h),rest))

def after.nonempty(+a: String,+b: String,h: Nonempty(a)) -> Nonempty(a ++ b):
  match a:
    case SNil{}: Empty.absurd(Nonempty(b),h)
    case SCon{h,t}: Unit{}

def go.nonempty.case(z: Bool,+g: Nat,+x: U32,+s: String,h: Nonempty(s),rec: Nonempty(U32.show.go(g,U32.div(x,10),SCon{B.Mag.dig(U32.mod(x,10)),s}))) ->
  Nonempty(U32.show.fin(g,s,x,z)):
  match z:
    case True{}: h
    case False{}: rec

def go.nonempty(f: Nat,+x: U32,+s: String,h: Nonempty(s)) -> Nonempty(U32.show.go(f,x,s)):
  match f:
    case 0n: h
    case 1n+ +g:
      go.nonempty.case(U32.is_zero(x),g,x,s,h,go.nonempty(g,U32.div(x,10),SCon{B.Mag.dig(U32.mod(x,10)),s},Unit{}))

def u32.nonempty.case(z: Bool,+x: U32,e: {U32.is_zero(x) == z : Bool}) -> Nonempty(U32.show.if(x,z)):
  match z:
    case True{}: Unit{}
    case False{}:
      %Equal.sym(Bool,U32.is_zero(x),False{},e) : Nonempty(U32.show.fin(9n,SNil{},x,_))
      go.nonempty(9n,U32.div(x,10),SCon{B.Mag.dig(U32.mod(x,10)),SNil{}},Unit{})

def u32.nonempty(+x: U32) -> Nonempty(U32.show(x)):
  u32.nonempty.case(U32.is_zero(x),x,{==})

def mag.nonempty(+tail: M.Limbs,+x: U32,+s: String) -> Nonempty(B.Mag.show(x <> tail,s)):
  match tail:
    case Nil{}:
      %Top.render(U32.is_zero(x),x,s) : Nonempty(_)
      after.nonempty(U32.show(x),s,u32.nonempty(x))
    case +y <> +t: mag.nonempty(t,y,B.Mag.d4(x,s))

def unsigned(+xs: M.Limbs,d: M.digits(10000,xs)) -> All(B.BigInt.show(B.BigInt{False{},xs})):
  match xs:
    case Nil{}: (Digit{0,{==},{==}},Unit{})
    case x <> t: mag(x <> t,SNil{},d,Unit{})

def unsigned.nonempty(+xs: M.Limbs) -> Nonempty(B.BigInt.show(B.BigInt{False{},xs})):
  match xs:
    case Nil{}: Unit{}
    case x <> t: mag.nonempty(t,x,SNil{})
