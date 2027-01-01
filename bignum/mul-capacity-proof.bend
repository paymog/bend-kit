import Base
import ./add-default-proof.bend as A
import ./add-limbs-proof.bend as Add
import ./sub-model-proof.bend as S
import ./mul-kara-proof.bend as K
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def width(+m: Nat,n: Nat) -> Nat:
  match n:
    case 0n: m
    case 1n+p: 1n+width(m,p)

def extend(+m: Nat,n: Nat,w: Word(n)) -> Word(width(m,n)):
  match n:
    case 0n: Word.zero(m)
    case 1n+p:
      WCon{s,t} = w
      WCon{s,extend(m,p,t)}

def low(+m: Nat,n: Nat,w: Word(width(m,n))) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+p:
      WCon{s,t} = w
      WCon{s,low(m,p,t)}

def extend_nat(+m: Nat,+n: Nat,+w: Word(n)) -> {Word.to_nat(width(m,n),extend(m,n,w)) == Word.to_nat(n,w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}: L.word_zero_nat(m)
    case 1n+ +p:
      match w:
        case WCon{False{},+t}:
          Equal.cong(Nat,Nat,Nat.double,Word.to_nat(width(m,p),extend(m,p,t)),Word.to_nat(p,t),extend_nat(m,p,t))
        case WCon{True{},+t}:
          Equal.cong(Nat,Nat,v => 1n+Nat.double(v),Word.to_nat(width(m,p),extend(m,p,t)),Word.to_nat(p,t),extend_nat(m,p,t))

def pow2_add(a: Nat,+b: Nat) -> {L.pow2(Nat.add(a,b)) == Nat.mul(L.pow2(a),L.pow2(b)) : Nat}:
  match a:
    case 0n: N.one_mul_sym(L.pow2(b))
    case 1n+ +c:
      Equal.trans(Nat,Nat.double(L.pow2(Nat.add(c,b))),Nat.double(Nat.mul(L.pow2(c),L.pow2(b))),Nat.mul(Nat.double(L.pow2(c)),L.pow2(b)),
        Equal.cong(Nat,Nat,Nat.double,L.pow2(Nat.add(c,b)),Nat.mul(L.pow2(c),L.pow2(b)),pow2_add(c,b)),N.double_mul(L.pow2(c),L.pow2(b)))

def square_limit(+r: Nat,+b: Nat,+top: Nat,+h: N.le(r,b),e: {Nat.mul(b,b) == top : Nat}) -> N.le(Nat.mul(r,r),top):
  +rr = Nat.mul(r,r)
  +rb = Nat.mul(r,b)
  +bb = Nat.mul(b,b)
  S.le.right(rr,bb,top,e,N.le_trans(rr,rb,bb,N.mul_le_mul_left(r,b,r,h),N.mul_le_mul_right(r,b,b,h)))

def cap(+n: Nat,+m: Nat,+w: Word(n),+r: Nat,e: {Word.to_nat(n,w) == r : Nat},size: {Nat.add(n,n) == m : Nat}) ->
  N.le(Nat.mul(r,r),L.pow2(m)):
  +b = L.pow2(n)
  +v = Word.to_nat(n,w)
  +small = Add.le.rewrite(v,r,b,e,N.le_of_lt(v,b,L.word_to_nat_lt(n,w)))
  +square = Equal.trans(Nat,Nat.mul(b,b),L.pow2(Nat.add(n,n)),L.pow2(m),
    Equal.sym(Nat,L.pow2(Nat.add(n,n)),Nat.mul(b,b),pow2_add(n,n)),Equal.cong(Nat,Nat,L.pow2,Nat.add(n,n),m,size))
  square_limit(r,b,L.pow2(m),small,square)

def cap_word(+w: Word(16n),+radix: U32,e: {U32{extend(16n,16n,w)} == radix : U32}) ->
  N.le(Nat.mul(U32.to_nat(radix),U32.to_nat(radix)),L.pow2(32n)):
  +raw = extend(16n,16n,w)
  +n = Word.to_nat(16n,w)
  +upper = Word.to_nat(32n,raw)
  +r = U32.to_nat(radix)
  +mid = U32.to_nat(U32{raw})
  +en = Equal.trans(Nat,n,upper,r,Equal.sym(Nat,upper,n,extend_nat(16n,16n,w)),
    Equal.trans(Nat,upper,mid,r,L.u32_to_nat_word(raw),Equal.cong(U32,Nat,U32.to_nat,U32{raw},radix,e)))
  cap(16n,32n,w,r,en,{==})

def default_mul() -> N.le(Nat.mul(U32.to_nat(10000),U32.to_nat(10000)),L.pow2(32n)):
  cap_word(low(16n,16n,A.bits(10000)),10000,{==})

def le_word(+a: U32,+b: U32,h: {U32.is_le(a,b) == True{} : Bool}) -> N.le(U32.to_nat(a),U32.to_nat(b)):
  %L.u32_is_le_nat(a,b) : {_ == True{} : Bool}
  h

def two(+base: U32,h: {U32.is_le(2,base) == True{} : Bool}) -> N.le(2n,U32.to_nat(base)):
  le_word(2,base,h)

def default() -> K.Settings<U32.to_nat(10000),L.pow2(32n)>:
  K.Settings{{==},{==},A.default_fit(),default_mul(),{==},two(10000,{==})}
