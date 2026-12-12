import Base
import ./pure.bend as T
import ./timestamp-signed-word-proof.bend as R
import ../int/sign-bit-proof.bend as Sign
import ../lemmas/lemmas.bend as SourceL
import bend-kit-int@0.2.0.0/int.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def empty_extend(n: Nat) -> {I.Int.ext(n,0n,False{},WNil{}) == Word.zero(n) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      Equal.cong(Word(k),Word(1n+k),v => WCon{False{},v},I.Int.ext(k,0n,False{},WNil{}),Word.zero(k),empty_extend(k))

def widen(n: Nat,+k: Nat,+w: Word(n)) -> {Word.to_nat(Nat.add(n,k),I.Int.ext(Nat.add(n,k),n,False{},w)) == Word.to_nat(n,w) : Nat}:
  match n w:
    case 0n WNil{}:
      %Equal.sym(Word(k),I.Int.ext(k,0n,False{},WNil{}),Word.zero(k),empty_extend(k)) : {Word.to_nat(k,_) == 0n : Nat}
      L.word_zero_nat(k)
    case 1n+ +p WCon{+b,+t}:
      +q = Nat.add(p,k)
      +ext = I.Int.ext(q,p,False{},t)
      +v = Word.to_nat(q,ext)
      +a = Word.to_nat(p,t)
      Equal.trans(Nat,Word.to_nat(1n+q,WCon{b,ext}),L.bit(b,v),Word.to_nat(1n+p,WCon{b,t}),
        Equal.sym(Nat,L.bit(b,v),Word.to_nat(1n+q,WCon{b,ext}),L.to_nat_con(q,b,ext)),
        Equal.trans(Nat,L.bit(b,v),L.bit(b,a),Word.to_nat(1n+p,WCon{b,t}),Equal.cong(Nat,Nat,x => L.bit(b,x),v,a,widen(p,k,t)),L.to_nat_con(p,b,t)))

def bits(x: I.I64) -> Word(64n):
  match x:
    case I.I64{w}: w

def i32(+x: U32) -> {Word.to_nat(64n,bits(T.i64(x))) == U32.to_nat(x) : Nat}:
  match x:
    case U32{+w}:
      Equal.trans(Nat,Word.to_nat(64n,bits(T.i64(U32{w}))),Word.to_nat(32n,w),U32.to_nat(U32{w}),widen(32n,32n,w),L.u32_to_nat_word(w))

def add(+n: Nat,+a: Word(n),+b: Word(n),+x: Nat,+y: Nat,+cap: Nat,e: {cap == L.pow2(n) : Nat},
  +ea: {Word.to_nat(n,a) == x : Nat},+eb: {Word.to_nat(n,b) == y : Nat},h: N.lt(Nat.add(x,y),cap)) ->
  {Word.to_nat(n,Word.add(n,a,b)) == Nat.add(x,y) : Nat}:
  +r = Word.to_nat(n,Word.add(n,a,b))
  %ea : {r == Nat.add(_,y) : Nat}
  %eb : {r == Nat.add(Word.to_nat(n,a),_) : Nat}
  L.word_add_nat(n,a,b,(%e : N.lt(Nat.add(Word.to_nat(n,a),Word.to_nat(n,b)),_);
    %Equal.sym(Nat,Word.to_nat(n,a),x,ea) : N.lt(Nat.add(_,Word.to_nat(n,b)),cap);
    %Equal.sym(Nat,Word.to_nat(n,b),y,eb) : N.lt(Nat.add(x,_),cap); h))

def mul(+n: Nat,+a: Word(n),+b: Word(n),+x: Nat,+y: Nat,+cap: Nat,e: {cap == L.pow2(n) : Nat},
  ea: {Word.to_nat(n,a) == x : Nat},eb: {Word.to_nat(n,b) == y : Nat},h: N.lt(Nat.mul(x,y),cap)) ->
  {Word.to_nat(n,Word.mul(n,a,b)) == Nat.mul(x,y) : Nat}:
  +r = Word.to_nat(n,Word.mul(n,a,b))
  +q = Nat.mul(x,y)
  +e0 : {r == Nat.mod(q,cap) : Nat} = (%Equal.sym(Nat,cap,L.pow2(n),e) : {r == Nat.mod(q,_) : Nat};
    %ea : {r == Nat.mod(Nat.mul(_,y),L.pow2(n)) : Nat};
    %eb : {r == Nat.mod(Nat.mul(Word.to_nat(n,a),_),L.pow2(n)) : Nat}; L.word_mul_mod(n,a,b))
  Equal.trans(Nat,r,Nat.mod(q,cap),q,e0,N.mod_eq_of_lt(q,cap,h))

def sub(+n: Nat,+a: Word(n),+b: Word(n),+x: Nat,+y: Nat,
  +ea: {Word.to_nat(n,a) == x : Nat},+eb: {Word.to_nat(n,b) == y : Nat},h: N.le(y,x)) ->
  {Word.to_nat(n,Word.sub(n,a,b)) == Nat.sub(x,y) : Nat}:
  +w = Word.to_nat(n,Word.sub(n,a,b))
  %ea : {w == Nat.sub(_,y) : Nat}
  %eb : {w == Nat.sub(Word.to_nat(n,a),_) : Nat}
  L.word_sub_nat(n,a,b,(%Equal.sym(Nat,Word.to_nat(n,a),x,ea) : N.le(Word.to_nat(n,b),_);
    %Equal.sym(Nat,Word.to_nat(n,b),y,eb) : N.le(_,x); h))

def powers(n: Nat) -> {SourceL.pow2(n) == L.pow2(n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      Equal.cong(Nat,Nat,Nat.double,SourceL.pow2(k),L.pow2(k),powers(k))

def same_top(+n: Nat,b: Bool,w: Word(1n+n)) -> {I.Int.msb.go(1n+n,b,w) == Sign.top(n,w) : Bool}:
  match n w:
    case 0n WCon{c,WNil{}}: {==}
    case 1n+ +k WCon{c,t}: same_top(k,c,t)

def sign(+n: Nat,+w: Word(1n+n)) -> {I.Int.msb(1n+n,w) == Nat.is_le(L.pow2(n),Word.to_nat(1n+n,w)) : Bool}:
  +p = SourceL.pow2(n)
  +v = Word.to_nat(1n+n,w)
  +b = Sign.top(n,w)
  +q = Sign.low(n,w)
  %powers(n) : {I.Int.msb(1n+n,w) == Nat.is_le(_,v) : Bool}
  Equal.trans(Bool,I.Int.msb(1n+n,w),b,Nat.is_le(p,v),same_top(n,False{},w),Equal.sym(Bool,Nat.is_le(p,v),b,
    Sign.sign_at(b,p,q,v,Sign.low_lt(n,w),Equal.sym(Nat,v,Nat.add(SourceL.scale(b,p),q),Sign.value_split(n,w)))))

def nonnegative(+n: Nat,+w: Word(1n+n),+h: Nat,e: {h == L.pow2(n) : Nat},lt: N.lt(Word.to_nat(1n+n,w),h)) ->
  {I.Int.msb(1n+n,w) == False{} : Bool}:
  %Equal.sym(Bool,I.Int.msb(1n+n,w),Nat.is_le(L.pow2(n),Word.to_nat(1n+n,w)),sign(n,w)) : {_ == False{} : Bool}
  %e : {Nat.is_le(_,Word.to_nat(1n+n,w)) == False{} : Bool}
  N.not_le_of_lt(Word.to_nat(1n+n,w),h,lt)

def neg_value(+n: Nat,+w: Word(n),+a: Nat,+cap: Nat,ec: {cap == L.pow2(n) : Nat},+ea: {Word.to_nat(n,w) == a : Nat},
  pos: N.lt(0n,a)) -> {Word.to_nat(n,R.neg(n,w)) == Nat.sub(cap,a) : Nat}:
  +z = Word.zero(n)
  +r = Word.to_nat(n,R.neg(n,w))
  %Equal.sym(Nat,cap,L.pow2(n),ec) : {r == Nat.sub(_,a) : Nat}
  %ea : {r == Nat.sub(L.pow2(n),_) : Nat}
  %L.word_zero_nat(n) : {r == Nat.sub(Nat.add(_,L.pow2(n)),Word.to_nat(n,w)) : Nat}
  L.word_sub_wrap(n,z,w,(%Equal.sym(Nat,Word.to_nat(n,z),0n,L.word_zero_nat(n)) : N.lt(_,Word.to_nat(n,w));
    %Equal.sym(Nat,Word.to_nat(n,w),a,ea) : N.lt(0n,_); pos))

def reflect_bound(+a: Nat,+h: Nat,bound: N.le(a,h)) -> N.le(h,Nat.sub(Nat.double(h),a)):
  %N.add_sub_cancel(h,a) : N.le(_,Nat.sub(Nat.double(h),a))
  %Equal.sym(Nat,Nat.double(h),Nat.add(h,h),N.double_eq_add(h)) : N.le(Nat.sub(Nat.add(h,a),a),Nat.sub(_,a))
  N.sub_le_sub_right(Nat.add(h,a),Nat.add(h,h),N.add_le_add_left(a,h,h,bound),a)

def negative(+n: Nat,+w: Word(1n+n),+h: Nat,+a: Nat,+ec: {h == L.pow2(n) : Nat},
  v: {Word.to_nat(1n+n,w) == a : Nat},pos: N.lt(0n,a),bound: N.le(a,h)) -> {I.Int.msb(1n+n,R.neg(1n+n,w)) == True{} : Bool}:
  +nw = R.neg(1n+n,w)
  +r = Word.to_nat(1n+n,nw)
  +ed = Equal.cong(Nat,Nat,Nat.double,h,L.pow2(n),ec)
  +ev = neg_value(1n+n,w,a,Nat.double(h),ed,v,pos)
  %Equal.sym(Bool,I.Int.msb(1n+n,nw),Nat.is_le(L.pow2(n),r),sign(n,nw)) : {_ == True{} : Bool}
  %ec : N.le(_,r)
  %Equal.sym(Nat,r,Nat.sub(Nat.double(h),a),ev) : N.le(h,_)
  reflect_bound(a,h,bound)

def zero(+n: Nat,+a: Word(n),v: {Word.to_nat(n,a) == 0n : Nat}) -> {a == Word.zero(n) : Word(n)}:
  L.word_to_nat_inj(n,a,Word.zero(n),Equal.trans(Nat,Word.to_nat(n,a),0n,Word.to_nat(n,Word.zero(n)),v,
    Equal.sym(Nat,Word.to_nat(n,Word.zero(n)),0n,L.word_zero_nat(n))))
