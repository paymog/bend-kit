import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./round-field-proof.bend as J
import ./trunc-order-bits.bend as B
import ./round-rank-proof.bend as R
import ../bits/field-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def factor(+k: Nat, +n: Nat, hk: N.le(k,n)) -> {L.pow2(n) == Nat.mul(L.pow2(Nat.sub(n,k)),L.pow2(k)) : Nat}:
  %Equal.sym(Nat,n,Nat.add(Nat.sub(n,k),k),Equal.sym(Nat,Nat.add(Nat.sub(n,k),k),n,N.sub_add_cancel(n,k,hk))) :
    {L.pow2(_) == Nat.mul(L.pow2(Nat.sub(n,k)),L.pow2(k)) : Nat}
  W.pow2_add(Nat.sub(n,k),k)

def left_cancel(c: Nat, +a: Nat, +b: Nat, h: N.le(Nat.add(c,a),Nat.add(c,b))) -> N.le(a,b):
  match c:
    case 0n: h
    case 1n+p: left_cancel(p,a,b,h)

def next_le_multiple(+q: Nat, +p: Nat, +c: Nat, +unit: Nat, +f: Nat, +x: Nat,
    min: N.le(Nat.mul(q,unit),x), max: N.lt(x,Nat.mul(p,f)), +e: {f == Nat.mul(c,unit) : Nat}) ->
    N.le(Nat.mul(1n+q,unit),Nat.mul(p,f)):
  %Equal.sym(Nat,f,Nat.mul(c,unit),e) : N.le(Nat.mul(1n+q,unit),Nat.mul(p,_))
  %Equal.sym(Nat,Nat.mul(p,Nat.mul(c,unit)),Nat.mul(Nat.mul(p,c),unit),Equal.sym(Nat,Nat.mul(Nat.mul(p,c),unit),Nat.mul(p,Nat.mul(c,unit)),N.mul_assoc(p,c,unit))) :
    N.le(Nat.mul(1n+q,unit),_)
  +m = Nat.mul(p,c)
  +lt : N.lt(x,Nat.mul(m,unit)) =
    (%Equal.sym(Nat,Nat.mul(m,unit),Nat.mul(p,Nat.mul(c,unit)),N.mul_assoc(p,c,unit)) : N.lt(x,_); %e : N.lt(x,Nat.mul(p,_)); max)
  N.mul_le_mul_right(1n+q,m,unit,N.succ_le_of_lt(q,m,N.lt_of_mul_lt_mul_right(q,m,unit,
    N.lt_of_le_of_lt(Nat.mul(q,unit),x,Nat.mul(m,unit),min,lt))))

def bucket_bound(+k: Nat, +n: Nat, +p: Nat, +v: F.F64, hk: N.le(k,n),
    inside: N.lt(R.rank(v),Nat.mul(p,L.pow2(n)))) -> N.le(R.target(k,v),Nat.mul(p,L.pow2(n))):
  +w = R.packed(v)
  +q = W.high(64n,k,w)
  +u = L.pow2(k)
  +r = Word.to_nat(64n,W.low(64n,k,w))
  +x = R.rank(v)
  +low : N.le(Nat.mul(q,u),x) = (%W.low_high(64n,k,w) : N.le(Nat.mul(q,u),_); N.le_add_right(Nat.mul(q,u),r))
  next_le_multiple(q,p,L.pow2(Nat.sub(n,k)),u,L.pow2(n),x,low,inside,factor(k,n,hk))

def multiple_down(+k: Nat, +n: Nat, +q: Nat, +x: Nat, h: N.le(k,n), e: {x == Nat.mul(q,L.pow2(n)) : Nat}) ->
    {x == Nat.mul(Nat.mul(q,L.pow2(Nat.sub(n,k))),L.pow2(k)) : Nat}:
  %Equal.sym(Nat,x,Nat.mul(q,L.pow2(n)),e) : {_ == Nat.mul(Nat.mul(q,L.pow2(Nat.sub(n,k))),L.pow2(k)) : Nat}
  %Equal.sym(Nat,L.pow2(n),Nat.mul(L.pow2(Nat.sub(n,k)),L.pow2(k)),factor(k,n,h)) :
    {Nat.mul(q,_) == Nat.mul(Nat.mul(q,L.pow2(Nat.sub(n,k))),L.pow2(k)) : Nat}
  Equal.sym(Nat,Nat.mul(Nat.mul(q,L.pow2(Nat.sub(n,k))),L.pow2(k)),Nat.mul(q,Nat.mul(L.pow2(Nat.sub(n,k)),L.pow2(k))),
    N.mul_assoc(q,L.pow2(Nat.sub(n,k)),L.pow2(k)))

def low_zero(+n: Nat, +k: Nat, +q: Nat, +w: Word(n),
    e: {Word.to_nat(n,w) == Nat.mul(q,L.pow2(k)) : Nat}) -> {W.low(n,k,w) == Word.zero(n) : Word(n)}:
  +m = L.pow2(k)
  +v = Word.to_nat(n,w)
  +r = Word.to_nat(n,W.low(n,k,w))
  +h = Equal.trans(Nat,Nat.add(Nat.mul(q,m),0n),Nat.mul(q,m),v,N.add_zero(Nat.mul(q,m)),Equal.sym(Nat,v,Nat.mul(q,m),e))
  +em = L.mod_unique(q,0n,v,m,W.pow2_pos(k),h)
  L.word_to_nat_inj(n,W.low(n,k,w),Word.zero(n),
    Equal.trans(Nat,r,Nat.mod(v,m),Word.to_nat(n,Word.zero(n)),W.low_mod(n,k,w),
      Equal.trans(Nat,Nat.mod(v,m),0n,Word.to_nat(n,Word.zero(n)),Equal.sym(Nat,0n,Nat.mod(v,m),em),
        Equal.sym(Nat,Word.to_nat(n,Word.zero(n)),0n,L.word_zero_nat(n)))))

def fixed_word(+n: Nat, +k: Nat, +w: Word(n), h: {W.low(n,k,w) == Word.zero(n) : Word(n)}) ->
    {W.clear_low(n,k,w) == w : Word(n)}:
  +v = W.clear_low(n,k,w)
  %Equal.sym(Word(n),v,Word.or(n,Word.zero(n),v),Equal.sym(Word(n),Word.or(n,Word.zero(n),v),v,J.or_zero_left(n,v))) : {_ == w : Word(n)}
  %h : {Word.or(n,_,v) == w : Word(n)}
  W.low_clear(n,k,w)

def fixed_packed(+k: Nat, +q: Nat, +h: U32, +l: U32, e: {R.rank(F.F64{h,l}) == Nat.mul(q,L.pow2(k)) : Nat}) ->
    {R.packed(M.cut(k,h,l)) == R.packed(F.F64{h,l}) : Word(64n)}:
  +v = {F.F64{h,l} : F.F64}
  +w = R.packed(v)
  Equal.trans(Word(64n),R.packed(M.cut(k,h,l)),W.clear_low(64n,k,w),w,R.packed_cut(k,h,l),fixed_word(64n,k,w,low_zero(64n,k,q,w,e)))

def word_equal(+a: U32, +b: U32, eq: {W.word(a) == W.word(b) : Word(32n)}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n),U32,w => U32{w},x,y,eq)

def same_f64(+a: U32, +b: U32, +x: U32, +y: U32, p: {W.word(b) == W.word(y) : Word(32n)} & {W.word(a) == W.word(x) : Word(32n)}) ->
    {F.F64{a,b} == F.F64{x,y} : F.F64}:
  (low, high) = p
  %Equal.sym(U32,a,x,word_equal(a,x,high)) : {F.F64{_,b} == F.F64{x,y} : F.F64}
  Equal.cong(U32,F.F64,w => F.F64{x,w},b,y,word_equal(b,y,low))

def cut_fixed(+k: Nat, +q: Nat, +h: U32, +l: U32, e: {R.rank(F.F64{h,l}) == Nat.mul(q,L.pow2(k)) : Nat}) ->
    {M.cut(k,h,l) == F.F64{h,l} : F.F64}:
  +hh = B.trim_word(Nat.sub(k,32n),h)
  +ll = B.trim_word(k,l)
  same_f64(hh,ll,h,l,R.concat_same(32n,32n,W.word(ll),W.word(hh),W.word(l),W.word(h),fixed_packed(k,q,h,l,e)))
