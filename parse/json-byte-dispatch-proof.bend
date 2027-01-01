import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def extend(d: Nat,+p: Nat,w: Word(d)) -> Word(Nat.add(d,p)):
  match d:
    case 0n: Word.zero(p)
    case 1n+ +n:
      match w:
        case WCon{b,t}: WCon{b,extend(n,p,t)}

type Low<-d: Nat,-p: Nat,-w: Word(Nat.add(d,p))> is Type:
  Low{bits: Word(d),form: {w == extend(d,p,bits) : Word(Nat.add(d,p))}}

def zero(a: Nat,h: N.lt(a,1n)) -> {a == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+n: Empty.absurd({1n+n == 0n : Nat},N.lt_zero(n)(h))

def low_push(+d: Nat,+p: Nat,+b: Bool,+t: Word(Nat.add(d,p)),low: Low<d,p,t>) -> Low<1n+d,p,WCon{b,t}>:
  Low{+w,eq} = low
  Low{WCon{b,w},Equal.cong(Word(Nat.add(d,p)),Word(Nat.add(1n+d,p)),x => WCon{b,x},t,extend(d,p,w),eq)}

def low(d: Nat,+p: Nat,+w: Word(Nat.add(d,p)),h: N.lt(Word.to_nat(Nat.add(d,p),w),L.pow2(d))) -> Low<d,p,w>:
  match d:
    case 0n:
      Low{WNil{},L.word_to_nat_inj(p,w,Word.zero(p),Equal.trans(Nat,Word.to_nat(p,w),0n,Word.to_nat(p,Word.zero(p)),
        zero(Word.to_nat(p,w),h),Equal.sym(Nat,Word.to_nat(p,Word.zero(p)),0n,L.word_zero_nat(p))))}
    case 1n+ +n:
      match w:
        case WCon{False{},+t}:
          low_push(n,p,False{},t,low(n,p,t,L.lt_of_double_lt(Word.to_nat(Nat.add(n,p),t),L.pow2(n),h)))
        case WCon{True{},+t}:
          +a = Word.to_nat(Nat.add(n,p),t)
          +q = Nat.double(a)
          +bound = N.lt_of_le_of_lt(q,1n+q,Nat.double(L.pow2(n)),N.le_succ(q),h)
          low_push(n,p,True{},t,low(n,p,t,L.lt_of_double_lt(a,L.pow2(n),bound)))

def packed(+w: Word(9n)) -> U32:
  U32{extend(9n,23n,w)}

type ByteWord<-c: U32> is Type:
  ByteWord{bits: Word(9n),form: {c == packed(bits) : U32}}

def wrap(+w: Word(32n),rep: Low<9n,23n,w>) -> ByteWord<U32{w}>:
  Low{+bits,eq} = rep
  ByteWord{bits,Equal.cong(Word(32n),U32,x => U32{x},w,extend(9n,23n,bits),eq)}

def byte(c: U32,h: N.lt(U32.to_nat(c),512n)) -> ByteWord<c>:
  match c:
    case U32{+w}: wrap(w,low(9n,23n,w,(%Equal.sym(Nat,Word.to_nat(32n,w),U32.to_nat(U32{w}),L.u32_to_nat_word(w)) : N.lt(_,512n); h)))
