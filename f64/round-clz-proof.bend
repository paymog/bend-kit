import Base
import ./f64.bend as F
import ./trunc-order-bits.bend as B
import ./trunc-integral-proof.bend as I
import ../bits/field-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./trunc-proof.bend as T

def masked_top(+n: Nat, w: Word(1n+n)) ->
    {Word.and(1n+n,w,B.sign_mask(n)) == I.sign_only(B.top(n,w),n) : Word(1n+n)}:
  match n w:
    case 0n WCon{False{},WNil{}}:
      {==}
    case 0n WCon{True{},WNil{}}:
      {==}
    case 1n+ +p WCon{+b,+t}:
      %Equal.sym(Bool,Bool.and(b,False{}),False{},W.and_false(b)) :
        {WCon{_,Word.and(1n+p,t,B.sign_mask(p))} == WCon{False{},I.sign_only(B.top(p,t),p)} : Word(2n+p)}
      Equal.cong(Word(1n+p),Word(2n+p),v => WCon{False{},v},Word.and(1n+p,t,B.sign_mask(p)),I.sign_only(B.top(p,t),p),masked_top(p,t))

def sign_is_zero(b: Bool) -> {U32.is_zero(U32{I.sign_only(b,31n)}) == Bool.not(b) : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def complement(c: Cmp) -> {Bool.not(Cmp.is_ge(c)) == Cmp.is_lt(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def flag(+a: U32) -> {U32.is_zero(U32.and(a,2147483648)) == U32.is_lt(a,2147483648) : Bool}:
  match a:
    case U32{+w}:
      %Equal.sym(Word(32n),Word.and(32n,w,B.sign_mask(31n)),I.sign_only(B.top(31n,w),31n),masked_top(31n,w)) :
        {U32.is_zero(U32{_}) == U32.is_lt(U32{w},2147483648) : Bool}
      %B.sign_ge(31n,w) :
        {U32.is_zero(U32{I.sign_only(_,31n)}) == U32.is_lt(U32{w},2147483648) : Bool}
      %B.ge_as_le(U32{w},2147483648) : {U32.is_zero(U32{I.sign_only(_,31n)}) == U32.is_lt(U32{w},2147483648) : Bool}
      Equal.trans(Bool,U32.is_zero(U32{I.sign_only(U32.is_ge(U32{w},2147483648),31n)}),Bool.not(U32.is_ge(U32{w},2147483648)),U32.is_lt(U32{w},2147483648),
        sign_is_zero(U32.is_ge(U32{w},2147483648)),complement(U32.cmp(U32{w},2147483648)))

def flag_at(+a: U32, +m: Nat, e: {U32.to_nat(2147483648) == m : Nat}) ->
    {U32.is_zero(U32.and(a,2147483648)) == Nat.is_lt(U32.to_nat(a),m) : Bool}:
  %e : {U32.is_zero(U32.and(a,2147483648)) == Nat.is_lt(U32.to_nat(a),_) : Bool}
  Equal.trans(Bool,U32.is_zero(U32.and(a,2147483648)),U32.is_lt(a,2147483648),Nat.is_lt(U32.to_nat(a),U32.to_nat(2147483648)),flag(a),L.u32_is_lt_nat(a,2147483648))

def nat_of_equal(+a: U32, +b: U32, +v: Nat, ew: {a == b : U32}, en: {U32.to_nat(a) == v : Nat}) -> {U32.to_nat(b) == v : Nat}:
  %ew : {U32.to_nat(_) == v : Nat}
  en

def pow_le(a: Nat, b: Nat, h: N.le(a,b)) -> N.le(L.pow2(a),L.pow2(b)):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+ +q:
      N.succ_le_of_lt(0n,L.pow2(1n+q),W.pow2_pos(1n+q))
    case 1n+ +p 0n:
      Empty.absurd(N.le(L.pow2(1n+p),1n),N.succ_ne_zero(p)(N.le_zero_eq(1n+p,h)))
    case 1n+ +p 1n+ +q:
      N.double_le_double(L.pow2(p),L.pow2(q),pow_le(p,q,h))

def carry_top(+n: Nat, c: Bool, w: Word(1n+n)) -> {L.shl_carry(1n+n,c,w) == B.top(n,w) : Bool}:
  match n w:
    case 0n WCon{b,WNil{}}:
      {==}
    case 1n+ +p WCon{b,t}:
      carry_top(p,b,t)

def shl_put(+n: Nat, +w: Word(1n+n)) ->
    {Nat.add(Word.to_nat(1n+n,Word.shl(1n+n,w)),L.scale(L.shl_carry(1n+n,False{},w),L.pow2(1n+n))) == Nat.double(Word.to_nat(1n+n,w)) : Nat}:
  match w:
    case WCon{+b,+t}:
      L.word_shl_put_nat(1n+n,False{},WCon{b,t})

def word_left(+n: Nat, +w: Word(1n+n), clear: {B.top(n,w) == False{} : Bool},
    +Shift: Word(1n+n), actual: {Word.shl(1n+n,w) == Shift : Word(1n+n)}) ->
    {Word.to_nat(1n+n,Shift) == Nat.double(Word.to_nat(1n+n,w)) : Nat}:
  +width : Nat = 1n+n
  +r = Word.to_nat(width,Shift)
  +v = Nat.double(Word.to_nat(width,w))
  %Equal.sym(Nat,r,Nat.add(r,0n),N.add_zero_sym(r)) : {_ == v : Nat}
  %clear : {Nat.add(r,L.scale(_,L.pow2(width))) == v : Nat}
  %carry_top(n,False{},w) : {Nat.add(r,L.scale(_,L.pow2(width))) == v : Nat}
  %actual : {Nat.add(Word.to_nat(width,_),L.scale(L.shl_carry(width,False{},w),L.pow2(width))) == v : Nat}
  shl_put(n,w)

def invert_not(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool},T.false_true(h))
    case False{}:
      {==}

def exactly_clear(+w: Word(32n), e: {U32.is_zero(U32.and(U32{w},2147483648)) == True{} : Bool}) ->
    {B.top(31n,w) == False{} : Bool}:
  +b = B.top(31n,w)
  +z : {U32.is_zero(U32{I.sign_only(b,31n)}) == True{} : Bool} =
    (%masked_top(31n,w) : {U32.is_zero(U32{_}) == True{} : Bool}; e)
  invert_not(b,Equal.trans(Bool,Bool.not(b),U32.is_zero(U32{I.sign_only(b,31n)}),True{},
    Equal.sym(Bool,U32.is_zero(U32{I.sign_only(b,31n)}),Bool.not(b),sign_is_zero(b)),z))

def left_transport(+x: Nat, +y: Nat, +v: Nat, +u: Nat, e: {x == y : Nat}, f: {u == v : Nat},
    h: {u == Nat.double(x) : Nat}) -> {v == Nat.double(y) : Nat}:
  %e : {v == Nat.double(_) : Nat}
  %f : {_ == Nat.double(x) : Nat}
  h

def left_exact(+a: U32, h: {U32.is_zero(U32.and(a,2147483648)) == True{} : Bool}) ->
    {U32.to_nat(U32.shl(a)) == Nat.double(U32.to_nat(a)) : Nat}:
  match a:
    case U32{+w}:
      +x = Word.to_nat(32n,w)
      +y = U32.to_nat(U32{w})
      left_transport(x,y,U32.to_nat(U32.shl(U32{w})),Word.to_nat(32n,Word.shl(32n,w)),L.u32_to_nat_word(w),
        W.shift_nat(U32{w}),word_left(31n,w,exactly_clear(w,h),Word.shl(32n,w),{==}))

def next_lo(+a: Nat, +shifted: Nat, +bits: Nat, e: {shifted == Nat.double(a) : Nat}, h: N.le(L.pow2(bits),a)) ->
    N.le(L.pow2(1n+bits),shifted):
  %Equal.sym(Nat,shifted,Nat.double(a),e) : N.le(L.pow2(1n+bits),_)
  N.double_le_double(L.pow2(bits),a,h)

def next_hi(+a: Nat, +shifted: Nat, +bits: Nat, e: {shifted == Nat.double(a) : Nat}, h: N.lt(a,L.pow2(1n+bits))) ->
    N.lt(shifted,L.pow2(2n+bits)):
  %Equal.sym(Nat,shifted,Nat.double(a),e) : N.lt(_,L.pow2(2n+bits))
  N.double_lt_double(a,L.pow2(1n+bits),h)

def count(k: Nat, c: U32) -> U32:
  match k:
    case 0n:
      c
    case 1n+p:
      count(p,U32.add(c,1))

def room(+p: Nat, +bits: Nat, +v: Nat, +limit: Nat, e: {Nat.add(p,1n+bits) == limit : Nat}, hi: N.lt(v,L.pow2(1n+bits))) ->
    N.lt(v,L.pow2(limit)):
  N.lt_of_lt_of_le(v,L.pow2(1n+bits),L.pow2(limit),hi,pow_le(1n+bits,limit,(%e : N.le(1n+bits,_); N.le_add_left(1n+bits,p))))

def go(k: Nat, +fuel: Nat, +bits: Nat, +limit: Nat, +ceiling: Nat, +mask: U32, +w: U32, +c: U32,
    +ec: {L.pow2(limit) == ceiling : Nat}, +eb: {mask == 2147483648 : U32}, +em: {U32.to_nat(mask) == ceiling : Nat},
    e: {Nat.add(k,bits) == limit : Nat}, lo: N.le(L.pow2(bits),U32.to_nat(w)), +hi: N.lt(U32.to_nat(w),L.pow2(1n+bits))) ->
    {F.clz.go(Nat.add(k,1n+fuel),U32.is_zero(U32.and(w,2147483648)),c,w) == count(k,c) : U32}:
  match k:
    case 0n:
      +h : N.le(ceiling,U32.to_nat(w)) = (%ec : N.le(_,U32.to_nat(w)); %e : N.le(L.pow2(_),U32.to_nat(w)); lo)
      +flag = Equal.trans(Bool,U32.is_zero(U32.and(w,2147483648)),Nat.is_lt(U32.to_nat(w),ceiling),False{},flag_at(w,ceiling,nat_of_equal(mask,2147483648,ceiling,eb,em)),
        N.not_lt_of_le(ceiling,U32.to_nat(w),h))
      %Equal.sym(Bool,U32.is_zero(U32.and(w,2147483648)),False{},flag) : {F.clz.go(1n+fuel,_,c,w) == c : U32}
      {==}
    case 1n+ +p:
      +es : {Nat.add(p,1n+bits) == limit : Nat} =
        Equal.trans(Nat,Nat.add(p,1n+bits),1n+Nat.add(p,bits),limit,N.add_succ(p,bits),e)
      +r : N.lt(U32.to_nat(w),ceiling) = (%ec : N.lt(U32.to_nat(w),_); room(p,bits,U32.to_nat(w),limit,es,hi))
      +flag = Equal.trans(Bool,U32.is_zero(U32.and(w,2147483648)),Nat.is_lt(U32.to_nat(w),ceiling),True{},flag_at(w,ceiling,nat_of_equal(mask,2147483648,ceiling,eb,em)),r)
      +eq = left_exact(w,flag)
      %Equal.sym(Bool,U32.is_zero(U32.and(w,2147483648)),True{},flag) :
        {F.clz.go(1n+Nat.add(p,1n+fuel),_,c,w) == count(1n+p,c) : U32}
      go(p,fuel,1n+bits,limit,ceiling,mask,U32.shl(w),U32.add(c,1),ec,eb,em,es,next_lo(U32.to_nat(w),U32.to_nat(U32.shl(w)),bits,eq,lo),
        next_hi(U32.to_nat(w),U32.to_nat(U32.shl(w)),bits,eq,hi))

def normal(+w: U32, lo: N.le(L.pow2(20n),U32.to_nat(w)), hi: N.lt(U32.to_nat(w),L.pow2(21n))) -> {F.clz(w) == 11 : U32}:
  go(11n,20n,20n,31n,L.pow2(31n),U32.shln(1,31n),w,0,{==},{==},W.shln_one_nat(31n,{==}),{==},lo,hi)
