import Base
import ./f64.bend as F
import ./round-field-proof.bend as J
import ./round-significand-proof.bend as S
import ../bits/field-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def shift_compose(+a: Nat, +b: Nat, +w: U32) -> {U32.shln(U32.shln(w,b),a) == U32.shln(w,Nat.add(a,b)) : U32}:
  match a:
    case 0n: {==}
    case 1n+ +p:
      Equal.cong(U32,U32,U32.shl,U32.shln(U32.shln(w,b),p),U32.shln(w,Nat.add(p,b)),shift_compose(p,b,w))

def prefix(s: U32, e: U32) -> U32:
  U32.or(U32.shln(s,11n),e)

def top_word(+s: U32, +e: U32) -> {U32.or(U32.shln(s,31n),U32.shln(e,20n)) == U32.shln(prefix(s,e),20n) : U32}:
  %Equal.sym(U32,U32.shln(prefix(s,e),20n),U32.or(U32.shln(U32.shln(s,11n),20n),U32.shln(e,20n)),W.shln_or(20n,U32.shln(s,11n),e)) :
    {U32.or(U32.shln(s,31n),U32.shln(e,20n)) == _ : U32}
  Equal.cong(U32,U32,w => U32.or(w,U32.shln(e,20n)),U32.shln(s,31n),U32.shln(U32.shln(s,11n),20n),
    Equal.sym(U32,U32.shln(U32.shln(s,11n),20n),U32.shln(s,31n),shift_compose(20n,11n,s)))

def clear_aligned(+n: Nat, +k: Nat, +w: Word(n)) -> {W.clear_low(n,k,W.wshl(k,n,w)) == W.wshl(k,n,w) : Word(n)}:
  +x = W.wshl(k,n,w)
  +l = W.low(n,k,x)
  +z = W.clear_low(n,k,x)
  +eq = Equal.cong(Word(n),Word(n),v => Word.or(n,v,z),l,Word.zero(n),W.low_shift_zero(n,k,w))
  Equal.trans(Word(n),z,Word.or(n,l,z),x,
    Equal.trans(Word(n),z,Word.or(n,Word.zero(n),z),Word.or(n,l,z),Equal.sym(Word(n),Word.or(n,Word.zero(n),z),z,J.or_zero_left(n,z)),
      Equal.sym(Word(n),Word.or(n,l,z),Word.or(n,Word.zero(n),z),eq)),W.low_clear(n,k,x))

def joined(+s: U32, +e: U32, +a: U32, b: U32) ->
    {W.word(F.F64.hi(F.F64.pack(s,e,a,b))) == J.join(32n,20n,W.word(a),W.wshl(20n,32n,W.word(prefix(s,e)))) : Word(32n)}:
  +v = prefix(s,e)
  +p = W.wshl(20n,32n,W.word(v))
  +l = W.low(32n,20n,W.word(a))
  %Equal.sym(U32,U32.or(U32.shln(s,31n),U32.shln(e,20n)),U32.shln(v,20n),top_word(s,e)) :
    {W.word(U32.or(_,S.fraction(a))) == J.join(32n,20n,W.word(a),p) : Word(32n)}
  %Equal.sym(U32,U32.shln(v,20n),U32{p},W.shln_word(20n,v)) :
    {W.word(U32.or(_,S.fraction(a))) == J.join(32n,20n,W.word(a),p) : Word(32n)}
  %Equal.sym(U32,S.fraction(a),U32{l},W.and_mask_word(a,20)) :
    {W.word(U32.or(U32{p},_)) == J.join(32n,20n,W.word(a),p) : Word(32n)}
  %Equal.sym(Word(32n),W.clear_low(32n,20n,p),p,clear_aligned(32n,20n,W.word(v))) :
    {Word.or(32n,p,l) == Word.or(32n,l,_) : Word(32n)}
  W.word_or_comm(32n,p,l)

def fraction(+s: U32, +e: U32, +a: U32, +b: U32) ->
    {S.fraction(F.F64.hi(F.F64.pack(s,e,a,b))) == S.fraction(a) : U32}:
  +t = F.F64.hi(F.F64.pack(s,e,a,b))
  +j = J.join(32n,20n,W.word(a),W.wshl(20n,32n,W.word(prefix(s,e))))
  %Equal.sym(U32,S.fraction(t),U32{W.low(32n,20n,W.word(t))},W.and_mask_word(t,20)) : {_ == S.fraction(a) : U32}
  %Equal.sym(U32,S.fraction(a),U32{W.low(32n,20n,W.word(a))},W.and_mask_word(a,20)) : {U32{W.low(32n,20n,W.word(t))} == _ : U32}
  %Equal.sym(Word(32n),W.word(t),j,joined(s,e,a,b)) : {U32{W.low(32n,20n,_)} == U32{W.low(32n,20n,W.word(a))} : U32}
  Equal.cong(Word(32n),U32,v => U32{v},W.low(32n,20n,j),W.low(32n,20n,W.word(a)),J.join_low(32n,20n,W.word(a),W.wshl(20n,32n,W.word(prefix(s,e)))))

def head(+s: U32, +e: U32, +a: U32, +b: U32, h: {W.low(32n,12n,W.word(prefix(s,e))) == W.word(prefix(s,e)) : Word(32n)}) ->
    {U32.to_nat(U32.shrn(F.F64.hi(F.F64.pack(s,e,a,b)),20n)) == U32.to_nat(prefix(s,e)) : Nat}:
  +t = F.F64.hi(F.F64.pack(s,e,a,b))
  +v = prefix(s,e)
  +p = W.wshl(20n,32n,W.word(v))
  +j = J.join(32n,20n,W.word(a),p)
  %Equal.sym(Nat,U32.to_nat(U32.shrn(t,20n)),W.high(32n,20n,W.word(t)),W.shrn_high(20n,t)) : {_ == U32.to_nat(v) : Nat}
  %Equal.sym(Word(32n),W.word(t),j,joined(s,e,a,b)) : {W.high(32n,20n,_) == U32.to_nat(v) : Nat}
  %Equal.sym(Nat,W.high(32n,20n,j),W.high(32n,20n,p),J.join_high(32n,20n,W.word(a),p)) : {_ == U32.to_nat(v) : Nat}
  %W.shrn_high(20n,U32{p}) : {_ == U32.to_nat(v) : Nat}
  %Equal.sym(U32,U32.shrn(U32{p},20n),U32{W.wshr(20n,32n,p)},W.shrn_word(20n,U32{p})) : {U32.to_nat(_) == U32.to_nat(v) : Nat}
  %Equal.sym(Word(32n),W.wshr(20n,32n,p),W.low(32n,12n,W.word(v)),W.shr_shl(32n,20n,12n,W.word(v),{==})) :
    {U32.to_nat(U32{_}) == U32.to_nat(v) : Nat}
  Equal.trans(Nat,U32.to_nat(U32{W.low(32n,12n,W.word(v))}),Word.to_nat(32n,W.word(v)),U32.to_nat(v),
    Equal.cong(Word(32n),Nat,w => Word.to_nat(32n,w),W.low(32n,12n,W.word(v)),W.word(v),h),W.word_nat(v))

def word_fits(+n: Nat, +k: Nat, +w: Word(n), h: N.lt(Word.to_nat(n,w),L.pow2(k))) -> {W.low(n,k,w) == w : Word(n)}:
  L.word_to_nat_inj(n,W.low(n,k,w),w,
    Equal.trans(Nat,Word.to_nat(n,W.low(n,k,w)),Nat.mod(Word.to_nat(n,w),L.pow2(k)),Word.to_nat(n,w),
      W.low_mod(n,k,w),N.mod_eq_of_lt(Word.to_nat(n,w),L.pow2(k),h)))

def fits(+k: Nat, +w: U32, h: N.lt(U32.to_nat(w),L.pow2(k))) -> {W.low(32n,k,W.word(w)) == W.word(w) : Word(32n)}:
  word_fits(32n,k,W.word(w),(%Equal.sym(Nat,Word.to_nat(32n,W.word(w)),U32.to_nat(w),W.word_nat(w)) :
    N.lt(_,L.pow2(k)); h))

def prefix_one(+v: Word(32n), +p: Nat, l: {W.low(32n,11n,v) == v : Word(32n)},
    val: {Word.to_nat(32n,Word.or(32n,W.low(32n,11n,v),W.power(32n,11n))) == Nat.add(p,Word.to_nat(32n,W.low(32n,11n,v))) : Nat}) ->
    {U32.to_nat(prefix(1,U32{v})) == Nat.add(p,U32.to_nat(U32{v})) : Nat}:
  %Equal.sym(Word(32n),Word.or(32n,W.power(32n,11n),v),Word.or(32n,v,W.power(32n,11n)),W.word_or_comm(32n,W.power(32n,11n),v)) :
    {Word.to_nat(32n,_) == Nat.add(p,Word.to_nat(32n,v)) : Nat}
  %l : {Word.to_nat(32n,Word.or(32n,_,W.power(32n,11n))) == Nat.add(p,Word.to_nat(32n,_)) : Nat}
  val

def prefix_value(s: Bool, +e: U32, h: N.lt(U32.to_nat(e),L.pow2(11n))) ->
    {U32.to_nat(prefix(F.u01(s),e)) == Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e)) : Nat}:
  match s e:
    case False{} U32{+v}:
      Equal.cong(Word(32n),Nat,w => Word.to_nat(32n,w),Word.or(32n,Word.zero(32n),v),v,J.or_zero_left(32n,v))
    case True{} U32{+v}:
      prefix_one(v,L.pow2(11n),fits(11n,U32{v},h),J.insert(32n,11n,v,{==}))

def prefix_lt(s: Bool, +x: Nat, +k: Nat, h: N.lt(x,L.pow2(k))) -> N.lt(Nat.add(L.scale(s,L.pow2(k)),x),L.pow2(1n+k)):
  match s:
    case False{}:
      N.lt_trans(x,L.pow2(k),L.pow2(1n+k),h,W.pow2_lt(k,1n+k,N.lt_succ_self(k)))
    case True{}:
      %N.double_eq_add_sym(L.pow2(k)) : N.lt(Nat.add(L.pow2(k),x),_)
      N.add_lt_add_left(x,L.pow2(k),L.pow2(k),h)

def prefix_room(+s: Bool, +e: U32, +h: N.lt(U32.to_nat(e),L.pow2(11n))) -> N.lt(U32.to_nat(prefix(F.u01(s),e)),L.pow2(12n)):
  L.lt_rw(U32.to_nat(prefix(F.u01(s),e)),Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e)),L.pow2(12n),prefix_value(s,e,h),prefix_lt(s,U32.to_nat(e),11n,h))

def exp_head(+s: Bool, +e: U32, +a: U32, +b: U32, +h: N.lt(U32.to_nat(e),L.pow2(11n))) ->
    {U32.to_nat(U32.shrn(F.F64.hi(F.F64.pack(F.u01(s),e,a,b)),20n)) == Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e)) : Nat}:
  Equal.trans(Nat,U32.to_nat(U32.shrn(F.F64.hi(F.F64.pack(F.u01(s),e,a,b)),20n)),U32.to_nat(prefix(F.u01(s),e)),
    Nat.add(L.scale(s,L.pow2(11n)),U32.to_nat(e)),head(F.u01(s),e,a,b,fits(12n,prefix(F.u01(s),e),prefix_room(s,e,h))),prefix_value(s,e,h))
