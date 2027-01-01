import Base
import ./civil-word-proof.bend as W
import ./civil-year-proof.bend as Y
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def correction0(+z: Nat) -> Nat: Nat.sub(z,Nat.div(z,1460n))
def correction1(+z: Nat) -> Nat: Nat.add(correction0(z),Nat.div(z,36524n))

def corrected(+word: U32,+z: Nat,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},+e: {U32.to_nat(word) == z : Nat},
  e4: {U32.to_nat(1460) == 1460n : Nat},e100: {U32.to_nat(36524) == 36524n : Nat},e400: {U32.to_nat(146096) == 146096n : Nat},
  room: N.lt(correction1(z),cap),under: N.le(Nat.div(z,146096n),correction1(z))) ->
  {U32.to_nat((word - word / 1460 + word / 36524 - word / 146096 : U32)) == Y.corrected(z) : Nat}:
  +a = U32.div(word,1460)
  +b = U32.div(word,36524)
  +c = U32.div(word,146096)
  +low = U32.sub(word,a)
  +sum = U32.add(low,b)
  +e0 : {U32.to_nat(a) == Nat.div(z,1460n) : Nat} = W.div(word,1460,z,1460n,e,e4,{==})
  +e1 : {U32.to_nat(b) == Nat.div(z,36524n) : Nat} = W.div(word,36524,z,36524n,e,e100,{==})
  +e2 : {U32.to_nat(c) == Nat.div(z,146096n) : Nat} = W.div(word,146096,z,146096n,e,e400,{==})
  +q = W.sub(word,a,z,Nat.div(z,1460n),e,e0,N.div_le_self(z,1460n))
  +t = W.add(low,b,correction0(z),Nat.div(z,36524n),cap,ec,q,e1,room)
  W.sub(sum,c,correction1(z),Nat.div(z,146096n),t,e2,under)

def year(+word: U32,+z: Nat,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},e: {U32.to_nat(word) == z : Nat},
  e4: {U32.to_nat(1460) == 1460n : Nat},e100: {U32.to_nat(36524) == 36524n : Nat},e400: {U32.to_nat(146096) == 146096n : Nat},
  room: N.lt(correction1(z),cap),under: N.le(Nat.div(z,146096n),correction1(z))) ->
  {U32.to_nat(((word - word / 1460 + word / 36524 - word / 146096) / 365 : U32)) == Y.decode(z) : Nat}:
  +w = (word - word / 1460 + word / 36524 - word / 146096 : U32)
  W.div(w,365,Y.corrected(z),365n,corrected(word,z,cap,ec,e,e4,e100,e400,room,under),{==},{==})

def start(+word: U32,+y: Nat,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},+e: {U32.to_nat(word) == y : Nat},
  fit: N.lt(Nat.mul(365n,y),cap),room: N.lt(Nat.add(Nat.mul(365n,y),Nat.div(y,4n)),cap),
  under: N.le(Nat.div(y,100n),Nat.add(Nat.mul(365n,y),Nat.div(y,4n)))) ->
  {U32.to_nat((365 * word + word / 4 - word / 100 : U32)) == Y.start(y) : Nat}:
  +a = U32.mul(365,word)
  +b = U32.div(word,4)
  +c = U32.div(word,100)
  +n = Nat.mul(365n,y)
  +r = Nat.div(y,4n)
  +s = Nat.div(y,100n)
  +p = Nat.add(n,r)
  +q = Nat.add(Nat.mul(y,365n),r)
  +ea = W.mul(365,word,365n,y,cap,ec,{==},e,fit)
  +eb = W.div(word,4,y,4n,e,{==},{==})
  +ec0 = W.div(word,100,y,100n,e,{==},{==})
  +es = W.add(a,b,n,r,cap,ec,ea,eb,room)
  Equal.trans(Nat,U32.to_nat((365 * word + word / 4 - word / 100 : U32)),Nat.sub(p,s),Y.start(y),
    W.sub(U32.add(a,b),c,p,s,es,ec0,under),Equal.cong(Nat,Nat,v => Nat.sub(v,s),p,q,Y.add.left(r,n,Nat.mul(y,365n),N.mul_comm(365n,y))))
