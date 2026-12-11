import Base
import ./duration-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def widen(+n: Nat,w: Word(n)) -> Word(1n+n):
  match n:
    case 0n: WCon{False{},WNil{}}
    case 1n+p:
      WCon{b,t} = w
      WCon{b,widen(p,t)}

def widen.value(+n: Nat,+w: Word(n)) -> {Word.to_nat(1n+n,widen(n,w)) == Word.to_nat(n,w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+ +p:
      match w:
        case WCon{False{},+t}:
          Equal.cong(Nat,Nat,Nat.double,Word.to_nat(1n+p,widen(p,t)),Word.to_nat(p,t),widen.value(p,t))
        case WCon{True{},+t}:
          Equal.cong(Nat,Nat,v => 1n+Nat.double(v),Word.to_nat(1n+p,widen(p,t)),Word.to_nat(p,t),widen.value(p,t))

def value(+w: Word(31n),+u: U32,e: {U32{widen(31n,w)} == u : U32}) -> {Word.to_nat(31n,w) == U32.to_nat(u) : Nat}:
  +big = widen(31n,w)
  +s = Word.to_nat(31n,w)
  +t = Word.to_nat(32n,big)
  +b = U32.to_nat(U32{big})
  Equal.trans(Nat,s,t,U32.to_nat(u),Equal.sym(Nat,t,s,widen.value(31n,w)),
    Equal.trans(Nat,t,b,U32.to_nat(u),L.u32_to_nat_word(big),Equal.cong(U32,Nat,U32.to_nat,U32{big},u,e)))

def fit(+u: U32,+w: Word(31n),e: {U32{widen(31n,w)} == u : U32}) -> N.le(D.twice(U32.to_nat(u)),L.pow2(32n)):
  +a = Word.to_nat(31n,w)
  +r = U32.to_nat(u)
  +p = L.pow2(32n)
  +same = Equal.trans(Nat,Word.to_nat(32n,WCon{False{},w}),Nat.add(a,a),D.twice(r),N.double_eq_add(a),
    Equal.cong(Nat,Nat,v => D.twice(v),a,r,value(w,u,e)))
  D.le.lower(Word.to_nat(32n,WCon{False{},w}),D.twice(r),p,same,
    N.le_of_lt(Word.to_nat(32n,WCon{False{},w}),p,L.word_to_nat_lt(32n,WCon{False{},w})))

def half(u: U32) -> Word(31n):
  U32{w} = u
  WCon{b,t} = w
  t

def default() -> N.le(D.twice(U32.to_nat(1000000000)),L.pow2(32n)):
  fit(1000000000,half(2000000000),{==})
