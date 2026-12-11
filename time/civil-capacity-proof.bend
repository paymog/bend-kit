import Base
import ./civil-budget-proof.bend as B
import ./civil-literals-proof.bend as Lit
import ./civil-constant-proof.bend as C
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def power.add(n: Nat,+m: Nat) -> {L.pow2(Nat.add(n,m)) == Nat.mul(L.pow2(n),L.pow2(m)) : Nat}:
  match n:
    case 0n: N.one_mul_sym(L.pow2(m))
    case 1n+ +p:
      +a = L.pow2(Nat.add(p,m))
      +b = Nat.mul(L.pow2(p),L.pow2(m))
      Equal.trans(Nat,Nat.double(a),Nat.double(b),Nat.mul(Nat.double(L.pow2(p)),L.pow2(m)),
        Equal.cong(Nat,Nat,Nat.double,a,b,power.add(p,m)),N.double_mul(L.pow2(p),L.pow2(m)))

def twice.pos(+x: Nat,h: N.lt(0n,x)) -> N.lt(0n,Nat.double(x)):
  %N.double_eq_add_sym(x) : N.lt(0n,_)
  N.lt_of_lt_of_le(0n,x,Nat.add(x,x),h,N.le_add_right(x,x))

def power.pos(n: Nat) -> N.lt(0n,L.pow2(n)):
  match n:
    case 0n: {==}
    case 1n+p: twice.pos(L.pow2(p),power.pos(p))

def twice.more(+x: Nat,h: N.lt(0n,x)) -> N.lt(x,Nat.double(x)):
  %N.double_eq_add_sym(x) : N.lt(x,_)
  %N.add_zero(x) : N.lt(_,Nat.add(x,x))
  N.add_lt_add_left(0n,x,x,h)

def power.grow(+n: Nat,d: Nat) -> N.le(L.pow2(n),L.pow2(Nat.add(d,n))):
  match d:
    case 0n: N.le_refl(L.pow2(n))
    case 1n+ +p:
      +x = L.pow2(Nat.add(p,n))
      N.le_trans(L.pow2(n),x,Nat.double(x),power.grow(n,p),N.le_of_lt(x,Nat.double(x),twice.more(x,power.pos(Nat.add(p,n)))))

def power.bit(n: Nat,+p: Nat) -> Word(Nat.add(n,1n+p)):
  match n:
    case 0n: WCon{True{},Word.zero(p)}
    case 1n+k: WCon{False{},power.bit(k,p)}

def power.word(n: Nat,+p: Nat) -> {Word.to_nat(Nat.add(n,1n+p),power.bit(n,p)) == L.pow2(n) : Nat}:
  match n:
    case 0n:
      Equal.cong(Nat,Nat,v => 1n+Nat.double(v),Word.to_nat(p,Word.zero(p)),0n,L.word_zero_nat(p))
    case 1n+ +k:
      Equal.cong(Nat,Nat,Nat.double,Word.to_nat(Nat.add(k,1n+p),power.bit(k,p)),L.pow2(k),power.word(k,p))

def base.bound() -> N.le(146097n,L.pow2(18n)):
  +lo = U32.to_nat(146097)
  +hi = U32.to_nat(262144)
  +p = C.value(262144,power.bit(18n,13n),L.pow2(18n),{==},power.word(18n,13n))
  %p : N.le(146097n,_)
  %Lit.word.n146097() : N.le(_,hi)
  %L.u32_is_le_nat(146097,262144) : {_ == True{} : Bool}
  {==}

def small.bound() -> N.le(2000n,L.pow2(18n)):
  N.le_trans(2000n,L.pow2(11n),L.pow2(18n),{==},power.grow(11n,7n))

def square.bound(+a: Nat,+b: Nat,h: N.le(a,512n),j: N.le(b,512n)) -> N.le(Nat.mul(a,b),L.pow2(18n)):
  %Equal.sym(Nat,L.pow2(18n),Nat.mul(L.pow2(9n),L.pow2(9n)),power.add(9n,9n)) : N.le(Nat.mul(a,b),_)
  N.mul_le_mul(a,b,512n,512n,h,j)

def area.bound() -> N.lt(Nat.mul(32n,L.pow2(18n)),L.pow2(32n)):
  %power.add(5n,18n) : N.lt(_,L.pow2(32n))
  N.lt_of_le_of_lt(L.pow2(23n),L.pow2(31n),L.pow2(32n),power.grow(23n,8n),twice.more(L.pow2(31n),power.pos(31n)))

def default() -> B.Size<146097n,L.pow2(18n),L.pow2(32n)>:
  B.Size{base.bound(),small.bound(),square.bound(400n,365n,{==},{==}),base.bound(),square.bound(26n,400n,{==},{==}),area.bound()}
