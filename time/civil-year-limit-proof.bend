import Base
import ./civil-constant-proof.bend as C
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

# Keep the conversion local to small doublings, rather than expanding 9999 unary successors.
def double624() -> {Nat.double(624n) == 1248n : Nat}:
  C.stretch(112n,224n,512n,1024n,624n,1248n,{==},{==},{==},{==})

def double737() -> {Nat.double(737n) == 1474n : Nat}:
  C.stretch(225n,450n,512n,1024n,737n,1474n,{==},{==},{==},{==})

def double1249() -> {Nat.double(1249n) == 2498n : Nat}:
  C.stretch(737n,1474n,512n,1024n,1249n,2498n,double737(),{==},{==},{==})

def double963() -> {Nat.double(963n) == 1926n : Nat}:
  C.stretch(451n,902n,512n,1024n,963n,1926n,{==},{==},{==},{==})

def double1475() -> {Nat.double(1475n) == 2950n : Nat}:
  C.stretch(963n,1926n,512n,1024n,1475n,2950n,double963(),{==},{==},{==})

def double1987() -> {Nat.double(1987n) == 3974n : Nat}:
  C.stretch(1475n,2950n,512n,1024n,1987n,3974n,double1475(),{==},{==},{==})

def double2499() -> {Nat.double(2499n) == 4998n : Nat}:
  C.stretch(1987n,3974n,512n,1024n,2499n,4998n,double1987(),{==},{==},{==})

def double903() -> {Nat.double(903n) == 1806n : Nat}:
  C.stretch(391n,782n,512n,1024n,903n,1806n,{==},{==},{==},{==})

def double1415() -> {Nat.double(1415n) == 2830n : Nat}:
  C.stretch(903n,1806n,512n,1024n,1415n,2830n,double903(),{==},{==},{==})

def double1927() -> {Nat.double(1927n) == 3854n : Nat}:
  C.stretch(1415n,2830n,512n,1024n,1927n,3854n,double1415(),{==},{==},{==})

def double2439() -> {Nat.double(2439n) == 4878n : Nat}:
  C.stretch(1927n,3854n,512n,1024n,2439n,4878n,double1927(),{==},{==},{==})

def double2951() -> {Nat.double(2951n) == 5902n : Nat}:
  C.stretch(2439n,4878n,512n,1024n,2951n,5902n,double2439(),{==},{==},{==})

def double3463() -> {Nat.double(3463n) == 6926n : Nat}:
  C.stretch(2951n,5902n,512n,1024n,3463n,6926n,double2951(),{==},{==},{==})

def double3975() -> {Nat.double(3975n) == 7950n : Nat}:
  C.stretch(3463n,6926n,512n,1024n,3975n,7950n,double3463(),{==},{==},{==})

def double4487() -> {Nat.double(4487n) == 8974n : Nat}:
  C.stretch(3975n,7950n,512n,1024n,4487n,8974n,double3975(),{==},{==},{==})

def double4999() -> {Nat.double(4999n) == 9998n : Nat}:
  C.stretch(4487n,8974n,512n,1024n,4999n,9998n,double4487(),{==},{==},{==})

def upper_year() -> {U32.to_nat(9999) == 9999n : Nat}:
  +w0 : Word(18n) = Word.zero(18n)
  +e0 = L.word_zero_nat(18n)
  +w1 : Word(19n) = WCon{True{},w0}
  +e1 : {Word.to_nat(19n,w1) == 1n : Nat} = C.odd(18n,w0,0n,0n,e0,{==})
  +w2 : Word(20n) = WCon{False{},w1}
  +e2 : {Word.to_nat(20n,w2) == 2n : Nat} = C.even(19n,w1,1n,2n,e1,{==})
  +w3 : Word(21n) = WCon{False{},w2}
  +e3 : {Word.to_nat(21n,w3) == 4n : Nat} = C.even(20n,w2,2n,4n,e2,{==})
  +w4 : Word(22n) = WCon{True{},w3}
  +e4 : {Word.to_nat(22n,w4) == 9n : Nat} = C.odd(21n,w3,4n,8n,e3,{==})
  +w5 : Word(23n) = WCon{True{},w4}
  +e5 : {Word.to_nat(23n,w5) == 19n : Nat} = C.odd(22n,w4,9n,18n,e4,{==})
  +w6 : Word(24n) = WCon{True{},w5}
  +e6 : {Word.to_nat(24n,w6) == 39n : Nat} = C.odd(23n,w5,19n,38n,e5,{==})
  +w7 : Word(25n) = WCon{False{},w6}
  +e7 : {Word.to_nat(25n,w7) == 78n : Nat} = C.even(24n,w6,39n,78n,e6,{==})
  +w8 : Word(26n) = WCon{False{},w7}
  +e8 : {Word.to_nat(26n,w8) == 156n : Nat} = C.even(25n,w7,78n,156n,e7,{==})
  +w9 : Word(27n) = WCon{False{},w8}
  +e9 : {Word.to_nat(27n,w9) == 312n : Nat} = C.even(26n,w8,156n,312n,e8,{==})
  +w10 : Word(28n) = WCon{False{},w9}
  +e10 : {Word.to_nat(28n,w10) == 624n : Nat} = C.even(27n,w9,312n,624n,e9,{==})
  +w11 : Word(29n) = WCon{True{},w10}
  +e11 : {Word.to_nat(29n,w11) == 1249n : Nat} = C.odd(28n,w10,624n,1248n,e10,double624())
  +w12 : Word(30n) = WCon{True{},w11}
  +e12 : {Word.to_nat(30n,w12) == 2499n : Nat} = C.odd(29n,w11,1249n,2498n,e11,double1249())
  +w13 : Word(31n) = WCon{True{},w12}
  +e13 : {Word.to_nat(31n,w13) == 4999n : Nat} = C.odd(30n,w12,2499n,4998n,e12,double2499())
  +w14 : Word(32n) = WCon{True{},w13}
  +e14 : {Word.to_nat(32n,w14) == 9999n : Nat} = C.odd(31n,w13,4999n,9998n,e13,double4999())
  C.value(9999,w14,9999n,{==},e14)
