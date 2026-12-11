import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./add-limbs-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def shift_nat(+w: Word(31n)) ->
  {U32.to_nat(U32{WCon{False{},w}}) == Nat.mul(2n,Word.to_nat(31n,w)) : Nat}:
  Equal.trans(Nat,U32.to_nat(U32{WCon{False{},w}}),Nat.double(Word.to_nat(31n,w)),Nat.mul(2n,Word.to_nat(31n,w)),
    Equal.sym(Nat,Word.to_nat(32n,WCon{False{},w}),U32.to_nat(U32{WCon{False{},w}}),L.u32_to_nat_word(WCon{False{},w})),
    N.double_eq_two_mul(Word.to_nat(31n,w)))

def fit(+radix: Nat,+w: U32,e: {U32.to_nat(w) == Nat.mul(2n,radix) : Nat}) ->
  N.le(Nat.mul(2n,radix),L.pow2(32n)):
  +n = U32.to_nat(w)
  +cap = L.pow2(32n)
  A.le.rewrite(n,Nat.mul(2n,radix),cap,e,N.le_of_lt(n,cap,L.u32_to_nat_lt(w)))

def half(w: Word(32n)) -> Word(31n):
  WCon{s,t} = w
  t

def widen(+n: Nat,w: Word(n)) -> Word(1n+n):
  match n:
    case 0n: WCon{False{},WNil{}}
    case 1n+k:
      WCon{s,t} = w
      WCon{s,widen(k,t)}

def widen.nat(+n: Nat,+w: Word(n)) -> {Word.to_nat(1n+n,widen(n,w)) == Word.to_nat(n,w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+ +k:
      match w:
        case WCon{False{},+t}:
          Equal.cong(Nat,Nat,v => Nat.double(v),Word.to_nat(1n+k,widen(k,t)),Word.to_nat(k,t),widen.nat(k,t))
        case WCon{True{},+t}:
          Equal.cong(Nat,Nat,v => 1n+Nat.double(v),Word.to_nat(1n+k,widen(k,t)),Word.to_nat(k,t),widen.nat(k,t))

def bits(w: U32) -> Word(32n):
  U32{x} = w
  x

def fit.widen(+w: Word(31n),+base: U32,e: {U32{widen(31n,w)} == base : U32}) ->
  N.le(Nat.mul(2n,U32.to_nat(base)),L.pow2(32n)):
  +h = Word.to_nat(31n,w)
  +b = U32.to_nat(base)
  +eh = Equal.trans(Nat,h,Word.to_nat(32n,widen(31n,w)),b,
    Equal.sym(Nat,Word.to_nat(32n,widen(31n,w)),h,widen.nat(31n,w)),
    Equal.trans(Nat,Word.to_nat(32n,widen(31n,w)),U32.to_nat(U32{widen(31n,w)}),b,L.u32_to_nat_word(widen(31n,w)),
      Equal.cong(U32,Nat,x => U32.to_nat(x),U32{widen(31n,w)},base,e)))
  +word : U32 = U32{WCon{False{},w}}
  fit(b,word,Equal.trans(Nat,U32.to_nat(word),Nat.mul(2n,h),Nat.mul(2n,b),shift_nat(w),
    Equal.cong(Nat,Nat,x => Nat.mul(2n,x),h,b,eh)))

def default_fit() -> N.le(Nat.mul(2n,U32.to_nat(10000)),L.pow2(32n)):
  fit.widen(half(bits(20000)),10000,{==})

def no_carry(+actual: Nat,+a: Nat,+b: Nat,e: {actual == Nat.add(Nat.add(a,b),0n) : Nat}) ->
  {actual == Nat.add(a,b) : Nat}:
  +s = Nat.add(a,b)
  Equal.trans(Nat,actual,Nat.add(s,0n),s,e,N.add_zero(s))

def limbs(+radix: Nat,+top: Nat,+xs: M.Limbs,+ys: M.Limbs,e: {U32.to_nat(10000) == radix : Nat},
  cap: {top == L.pow2(32n) : Nat},bound: N.le(Nat.mul(2n,radix),top),pos: N.lt(0n,U32.to_nat(10000)),
  dx: M.digits(10000,xs),dy: M.digits(10000,ys)) ->
  {M.value(radix,B.Mag.add(xs,ys,0)) == Nat.add(M.value(radix,xs),M.value(radix,ys)) : Nat}:
  no_carry(M.value(radix,B.Mag.add(xs,ys,0)),M.value(radix,xs),M.value(radix,ys),
    A.add(radix,top,e,cap,bound,pos,xs,ys,0,{==},dx,dy))

def same_sign(+radix: Nat,+top: Nat,+s: Bool,+xs: M.Limbs,+ys: M.Limbs,e: {U32.to_nat(10000) == radix : Nat},
  cap: {top == L.pow2(32n) : Nat},bound: N.le(Nat.mul(2n,radix),top),pos: N.lt(0n,U32.to_nat(10000)),
  dx: M.digits(10000,xs),dy: M.digits(10000,ys)) ->
  {M.magnitude(radix,B.BigInt.add(B.BigInt{s,xs},B.BigInt{s,ys})) == Nat.add(M.value(radix,xs),M.value(radix,ys)) : Nat}:
  match s:
    case False{}: limbs(radix,top,xs,ys,e,cap,bound,pos,dx,dy)
    case True{}: limbs(radix,top,xs,ys,e,cap,bound,pos,dx,dy)
