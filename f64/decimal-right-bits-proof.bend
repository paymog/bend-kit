import Base
import ./f64.bend as F
import ../bits/bits.bend as Bits
import ./decimal-bit-spill-proof.bend as Spill
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-quotient-word-proof.bend as W
import ./decimal-restoring-proof.bend as Restore
import ./decimal-limb-proof.bend as Big
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def low(+k: Nat,+v: U32) -> Nat:
  Word.to_nat(32n,Field.low(32n,k,Field.word(v)))

def high(+k: Nat,+v: U32) -> Nat:
  Field.high(32n,k,Field.word(v))

def join(+k: Nat,+j: Nat,+hi: U32,+lo: U32) -> U32:
  U32.or(U32.shrn(lo,k),U32.shln(hi,j))

def split_word(+k: Nat,+x: U32) -> {Nat.add(Nat.mul(Field.high(32n,k,Field.word(x)),L.pow2(k)),Word.to_nat(32n,Field.low(32n,k,Field.word(x)))) == U32.to_nat(x) : Nat}:
  %Field.word_nat(x) : {Nat.add(Nat.mul(Field.high(32n,k,Field.word(x)),L.pow2(k)),Word.to_nat(32n,Field.low(32n,k,Field.word(x)))) == _ : Nat}
  Field.low_high(32n,k,Field.word(x))

def spill_balance(+base: Nat,+p: Nat,+q: Nat,+h: Nat,+l: Nat,+d: Nat,+z: Nat,+v: Nat,
    factor: {Nat.mul(q,p) == base : Nat},join_eq: {z == Nat.add(Nat.mul(d,q),h) : Nat},lo_eq: {Nat.add(Nat.mul(h,p),l) == v : Nat}) ->
    {W.push(p,z,l) == W.push(base,d,v) : Nat}:
  +t = Nat.mul(Nat.mul(d,q),p)
  +a = Nat.mul(h,p)
  +b = Nat.mul(d,base)
  %Equal.sym(Nat,z,Nat.add(Nat.mul(d,q),h),join_eq) : {W.push(p,_,l) == W.push(base,d,v) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(Nat.mul(d,q),h),p),Nat.add(t,a),N.add_mul(Nat.mul(d,q),h,p)) :
    {Nat.add(_,l) == W.push(base,d,v) : Nat}
  %Equal.sym(Nat,t,Nat.mul(d,Nat.mul(q,p)),N.mul_assoc(d,q,p)) : {Nat.add(Nat.add(_,a),l) == W.push(base,d,v) : Nat}
  %Equal.sym(Nat,Nat.mul(q,p),base,factor) : {Nat.add(Nat.add(Nat.mul(d,_),a),l) == W.push(base,d,v) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(b,a),l),Nat.add(b,Nat.add(a,l)),N.add_assoc(b,a,l)) : {_ == W.push(base,d,v) : Nat}
  %Equal.sym(Nat,Nat.add(a,l),v,lo_eq) : {Nat.add(b,_) == W.push(base,d,v) : Nat}
  {==}

def extend(+base: Nat,+p: Nat,+q: Nat,+quot: Nat,+target: Nat,+old: Nat,+new: Nat,+above: Nat,+digit: Nat,+v: Nat,
    factor: {Nat.mul(q,p) == base : Nat},prior: {W.push(p,quot,old) == target : Nat},
    join_eq: {digit == Nat.add(Nat.mul(old,q),above) : Nat},lo_eq: {W.push(p,above,new) == v : Nat}) ->
    {W.push(p,W.push(base,quot,digit),new) == W.push(base,target,v) : Nat}:
  %prior : {W.push(p,W.push(base,quot,digit),new) == W.push(base,_,v) : Nat}
  Big.fold_product(quot,p,base,digit,new,old,v,spill_balance(base,p,q,above,new,old,digit,v,factor,join_eq,lo_eq))

def join_rank(+k: Nat,+j: Nat,+a: U32,+b: U32,sum: {Nat.add(j,k) == 32n : Nat}) ->
    {U32.to_nat(U32.or(U32.shrn(b,k),U32.shln(a,j))) == Nat.add(Nat.mul(low(k,a),L.pow2(j)),high(k,b)) : Nat}:
  %Equal.sym(U32,U32.or(U32.shrn(b,k),U32.shln(a,j)),U32.or(U32.shln(a,j),U32.shrn(b,k)),Field.u32_or_comm(U32.shrn(b,k),U32.shln(a,j))) :
    {U32.to_nat(_) == Nat.add(Nat.mul(low(k,a),L.pow2(j)),high(k,b)) : Nat}
  Spill.join_u32(k,j,a,b,sum)

def step(+k: Nat,+j: Nat,+base: Nat,+quot: Nat,+target: Nat,+a: U32,+b: U32,
    sum: {Nat.add(j,k) == 32n : Nat},factor: {Nat.mul(L.pow2(j),L.pow2(k)) == base : Nat},
    prior: {W.push(L.pow2(k),quot,low(k,a)) == target : Nat}) ->
    {W.push(L.pow2(k),W.push(base,quot,U32.to_nat(join(k,j,a,b))),low(k,b)) == W.push(base,target,U32.to_nat(b)) : Nat}:
  extend(base,L.pow2(k),L.pow2(j),quot,target,low(k,a),low(k,b),high(k,b),U32.to_nat(join(k,j,a,b)),U32.to_nat(b),
    factor,prior,join_rank(k,j,a,b,sum),split_word(k,b))

def first(+k: Nat,+a: U32) -> {W.push(L.pow2(k),U32.to_nat(U32.shrn(a,k)),low(k,a)) == U32.to_nat(a) : Nat}:
  %Equal.sym(Nat,U32.to_nat(U32.shrn(a,k)),Field.high(32n,k,Field.word(a)),Field.shrn_high(k,a)) :
    {W.push(L.pow2(k),_,low(k,a)) == U32.to_nat(a) : Nat}
  split_word(k,a)

def rank_exact(+k: Nat,+j: Nat,+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,
    +sum: {Nat.add(j,k) == 32n : Nat},+factor: {Nat.mul(L.pow2(j),L.pow2(k)) == base : Nat}) ->
    {W.push(L.pow2(k),W.rank(F.W4{U32.shrn(a,k),join(k,j,a,b),join(k,j,b,c),join(k,j,c,d)},base),low(k,d)) == W.rank(F.W4{a,b,c,d},base) : Nat}:
  +t1 = U32.to_nat(a)
  +t2 = W.push(base,t1,U32.to_nat(b))
  +t3 = W.push(base,t2,U32.to_nat(c))
  +q1 = U32.to_nat(U32.shrn(a,k))
  +q2 = W.push(base,q1,U32.to_nat(join(k,j,a,b)))
  +q3 = W.push(base,q2,U32.to_nat(join(k,j,b,c)))
  step(k,j,base,q3,t3,c,d,sum,factor,
    step(k,j,base,q2,t2,b,c,sum,factor,step(k,j,base,q1,t1,a,b,sum,factor,first(k,a))))

def sticky(+k: U32,+v: U32) ->
    {Bool.or(False{},Bool.not(U32.is_zero(U32.and(v,Bits.mask(k))))) == Nat.is_lt(0n,low(U32.to_nat(k),v)) : Bool}:
  +m = U32.and(v,Bits.mask(k))
  +l = Field.low(32n,U32.to_nat(k),Field.word(v))
  +n = Word.to_nat(32n,l)
  +e = Equal.cong(U32,Nat,x => U32.to_nat(x),m,U32{l},Field.and_mask_word(v,k))
  +is_positive = Nat.is_lt(0n,n)
  %Equal.sym(Bool,Bool.not(U32.is_zero(m)),Nat.is_lt(0n,U32.to_nat(m)),Whole.word_nonzero(m)) :
    {Bool.or(False{},_) == is_positive : Bool}
  %Equal.sym(Nat,U32.to_nat(m),n,e) : {Bool.or(False{},Nat.is_lt(0n,_)) == is_positive : Bool}
  {==}

def actual(+k: U32,+j: Nat,+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,
    +sum: {Nat.add(j,U32.to_nat(k)) == 32n : Nat},word: {L.pow2(32n) == base : Nat}) ->
    Restore.Restored(base,W.rank(F.W4{a,b,c,d},base),L.pow2(U32.to_nat(k)),F.W4.shr.bits.go(U32.to_nat(k),j,F.W4{a,b,c,d},False{})):
  +n = U32.to_nat(k)
  +p = L.pow2(Nat.add(j,n))
  +q = Nat.mul(L.pow2(j),L.pow2(n))
  +factor = Equal.trans(Nat,q,p,base,Equal.sym(Nat,p,q,Field.pow2_add(j,n)),
    (%Equal.sym(Nat,Nat.add(j,n),32n,sum) : {L.pow2(_) == base : Nat}; word))
  (low(n,d),(rank_exact(n,j,base,a,b,c,d,sum,factor),Field.low_lt(32n,n,Field.word(d)),sticky(k,d)))
