import Base
import ./f64.bend as F
import ./decimal-printer-packed-proof.bend as Packed
import ../bits/field-proof.bend as Field
import ../bits/bits.bend as Bits
import ../bytes/append-proof.bend as W

def signed(k: Nat,+s: Bool) -> Word(1n+k):
  match k:
    case 0n: WCon{s,WNil{}}
    case 1n+p: WCon{False{},signed(p,s)}

type Last<-k: Nat,-w: Word(1n+k)> is Data:
  High{bit: Bool,cleared: {Field.clear_low(1n+k,k,w) == signed(k,bit) : Word(1n+k)}}

def prepend(+k: Nat,+x: Bool,+w: Word(1n+k),p: Last<k,w>) -> Last<1n+k,WCon{x,w}>:
  High{s,eq} = p
  High{s,Equal.cong(Word(1n+k),Word(2n+k),q => WCon{False{},q},Field.clear_low(1n+k,k,w),signed(k,s),eq)}

def last(k: Nat,w: Word(1n+k)) -> Last<k,w>:
  match k w:
    case 0n WCon{s,WNil{}}: High{s,{==}}
    case 1n+ +k0 WCon{x,+t}: prepend(k0,x,t,last(k0,t))

def remaining(+d: Nat,+k: Nat,+w: Word(d),e: {Field.low(d,k,w) == Word.zero(d) : Word(d)}) ->
    {Field.clear_low(d,k,w) == w : Word(d)}:
  +v = Field.clear_low(d,k,w)
  Equal.trans(Word(d),v,Word.or(d,Word.zero(d),v),w,
    Equal.sym(Word(d),Word.or(d,Word.zero(d),v),v,
      Equal.trans(Word(d),Word.or(d,Word.zero(d),v),Word.or(d,v,Word.zero(d)),v,Field.word_or_comm(d,Word.zero(d),v),Field.word_or_zero(d,v))),
    (%e : {Word.or(d,_,v) == w : Word(d)}; Field.low_clear(d,k,w)))

def signed_zero(s: Bool,+h: U32,eq: {h == U32{signed(31n,s)} : U32}) -> {Packed.zero(h,0) == True{} : Bool}:
  match s:
    case True{}:
      %Equal.sym(U32,h,U32{signed(31n,True{})},eq) : {Packed.zero(_,0) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(U32,h,U32{signed(31n,False{})},eq) : {Packed.zero(_,0) == True{} : Bool}
      {==}

def sign_at(+h: U32,+w: Word(32n),all: {h == U32{w} : U32},p: Last<31n,w>,lo: {Field.low(32n,31n,w) == Word.zero(32n) : Word(32n)}) ->
    {Packed.zero(h,0) == True{} : Bool}:
  High{+s,eq} = p
  +v = Field.clear_low(32n,31n,w)
  signed_zero(s,h,Equal.trans(U32,h,U32{w},U32{signed(31n,s)},all,
    Equal.cong(Word(32n),U32,z => U32{z},w,signed(31n,s),
      Equal.trans(Word(32n),w,v,signed(31n,s),Equal.sym(Word(32n),v,w,remaining(32n,31n,w,lo)),eq))))

def sign_only(+h: U32,lo: {Field.low(32n,31n,Field.word(h)) == Word.zero(32n) : Word(32n)}) ->
    {Packed.zero(h,0) == True{} : Bool}:
  match h:
    case U32{+w}: sign_at(U32{w},w,{==},last(31n,w),lo)

def zero_low(+h: U32,e: {U32.and(h,2147483647) == 0 : U32}) -> {Packed.zero(h,0) == True{} : Bool}:
  sign_only(h,Field.and_mask_zero(h,31,e))

def select(a: Bool,b: Bool,+h: U32,+l: U32,lo: {U32.is_zero(l) == b : Bool},hi: {U32.is_zero(U32.and(h,2147483647)) == a : Bool},
    check: {Packed.zero(h,l) == False{} : Bool}) -> {Bool.and(a,b) == False{} : Bool}:
  match a b:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      +x = U32.and(h,2147483647)
      +eq = W.u32_eq_true(l,0,lo)
      +z = Equal.trans(Bool,Packed.zero(h,l),Packed.zero(h,0),True{},Equal.cong(U32,Bool,t => Packed.zero(h,t),l,0,eq),zero_low(h,W.u32_eq_true(x,0,hi)))
      Equal.trans(Bool,True{},Packed.zero(h,l),False{},Equal.sym(Bool,Packed.zero(h,l),True{},z),check)

def exact(+h: U32,+l: U32,p: {Packed.zero(h,l) == False{} : Bool}) -> {F.F64.is_zero(F.F64{h,l}) == False{} : Bool}:
  select(U32.is_zero(U32.and(h,2147483647)),U32.is_zero(l),h,l,{==},{==},p)
