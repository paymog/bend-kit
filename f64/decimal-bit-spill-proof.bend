import Base
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def shifted_rank(s: Nat,+d: Nat,+w: Word(d)) ->
    {Word.to_nat(d,Field.wshr(s,d,w)) == Field.high(d,s,w) : Nat}:
  match s:
    case 0n:
      match d:
        case 0n: {==}
        case 1n+p: {==}
    case 1n+ +p:
      %Equal.sym(Word(d),Field.wshr(1n+p,d,w),Field.wshr(p,d,Word.shr(d,w)),Field.wshr_step(p,d,w)) :
        {Word.to_nat(d,_) == Field.high(d,1n+p,w) : Nat}
      Equal.trans(Nat,Word.to_nat(d,Field.wshr(p,d,Word.shr(d,w))),Field.high(d,p,Word.shr(d,w)),Field.high(d,1n+p,w),
        shifted_rank(p,d,Word.shr(d,w)),Field.high_shr(d,p,w))

def upper_spill(+n: Nat,+k: Nat,+j: Nat,+hi: Word(n),+lo: Word(n),+sum: {Nat.add(j,k) == n : Nat}) ->
    {Field.high(n,j,Word.or(n,Field.wshl(j,n,hi),Field.wshr(k,n,lo))) == Word.to_nat(n,Field.low(n,k,hi)) : Nat}:
  +z = Word.or(n,Field.wshl(j,n,hi),Field.wshr(k,n,lo))
  +a = Field.wshr(j,n,z)
  +b = Field.wshr(j,n,Field.wshl(j,n,hi))
  +c = Field.low(n,k,hi)
  +enough : N.le(n,Nat.add(j,k)) = (%Equal.sym(Nat,Nat.add(j,k),n,sum) : N.le(n,_); N.le_refl(n))
  %shifted_rank(j,n,z) :
    {_ == Word.to_nat(n,c) : Nat}
  %Equal.sym(Word(n),a,b,Field.shr_or_shift(n,j,k,Field.wshl(j,n,hi),lo,enough)) :
    {Word.to_nat(n,_) == Word.to_nat(n,c) : Nat}
  Equal.cong(Word(n),Nat,w => Word.to_nat(n,w),b,c,Field.shr_shl(n,j,k,hi,sum))

def lower_spill(+n: Nat,+k: Nat,+j: Nat,+hi: Word(n),+lo: Word(n),sum: {Nat.add(k,j) == n : Nat}) ->
    {Field.low(n,j,Word.or(n,Field.wshl(j,n,hi),Field.wshr(k,n,lo))) == Field.wshr(k,n,lo) : Word(n)}:
  +a = Field.wshl(j,n,hi)
  +b = Field.wshr(k,n,lo)
  +goal = Field.wshr(k,n,lo)
  %Equal.sym(Word(n),Word.or(n,a,b),Word.or(n,b,a),Field.word_or_comm(n,a,b)) : {Field.low(n,j,_) == goal : Word(n)}
  %Equal.sym(Word(n),Field.low(n,j,Word.or(n,b,a)),Field.low(n,j,b),Field.low_or_shift(n,j,j,b,hi,N.le_refl(j))) :
    {_ == goal : Word(n)}
  %Equal.sym(Word(n),Field.low(n,j,b),Field.wshr(k,n,Field.low(n,Nat.add(k,j),lo)),Field.low_wshr(k,n,j,lo)) :
    {_ == goal : Word(n)}
  %Equal.sym(Nat,Nat.add(k,j),n,sum) : {Field.wshr(k,n,Field.low(n,_,lo)) == goal : Word(n)}
  Equal.cong(Word(n),Word(n),w => Field.wshr(k,n,w),Field.low(n,n,lo),lo,Field.low_all(n,lo))

def join_word(+n: Nat,+k: Nat,+j: Nat,+hi: Word(n),+lo: Word(n),+sum: {Nat.add(j,k) == n : Nat}) ->
    {Word.to_nat(n,Word.or(n,Field.wshl(j,n,hi),Field.wshr(k,n,lo))) ==
      Nat.add(Nat.mul(Word.to_nat(n,Field.low(n,k,hi)),L.pow2(j)),Field.high(n,k,lo)) : Nat}:
  +w = Word.or(n,Field.wshl(j,n,hi),Field.wshr(k,n,lo))
  +h = Field.high(n,j,w)
  +l = Word.to_nat(n,Field.low(n,j,w))
  %shifted_rank(k,n,lo) : {Word.to_nat(n,w) == Nat.add(Nat.mul(Word.to_nat(n,Field.low(n,k,hi)),L.pow2(j)),_) : Nat}
  %lower_spill(n,k,j,hi,lo,Equal.trans(Nat,Nat.add(k,j),Nat.add(j,k),n,N.add_comm(k,j),sum)) :
    {Word.to_nat(n,w) == Nat.add(Nat.mul(Word.to_nat(n,Field.low(n,k,hi)),L.pow2(j)),Word.to_nat(n,_)) : Nat}
  %upper_spill(n,k,j,hi,lo,sum) : {Word.to_nat(n,w) == Nat.add(Nat.mul(_,L.pow2(j)),l) : Nat}
  Equal.sym(Nat,Nat.add(Nat.mul(h,L.pow2(j)),l),Word.to_nat(n,w),Field.low_high(n,j,w))

def join_u32(+k: Nat,+j: Nat,+hi: U32,+lo: U32,sum: {Nat.add(j,k) == 32n : Nat}) ->
    {U32.to_nat(U32.or(U32.shln(hi,j),U32.shrn(lo,k))) ==
      Nat.add(Nat.mul(Word.to_nat(32n,Field.low(32n,k,Field.word(hi))),L.pow2(j)),Field.high(32n,k,Field.word(lo))) : Nat}:
  +a = U32.shln(hi,j)
  +b = U32.shrn(lo,k)
  +wa = Field.wshl(j,32n,Field.word(hi))
  +wb = Field.wshr(k,32n,Field.word(lo))
  +r = Nat.add(Nat.mul(Word.to_nat(32n,Field.low(32n,k,Field.word(hi))),L.pow2(j)),Field.high(32n,k,Field.word(lo)))
  %Field.word_nat(U32.or(a,b)) : {_ == r : Nat}
  %Equal.sym(Word(32n),Field.word(U32.or(a,b)),Word.or(32n,Field.word(a),Field.word(b)),Field.word_or(a,b)) :
    {Word.to_nat(32n,_) == r : Nat}
  %Equal.sym(Word(32n),Field.word(a),wa,Field.word_shln(j,hi)) :
    {Word.to_nat(32n,Word.or(32n,_,Field.word(b))) == r : Nat}
  %Equal.sym(Word(32n),Field.word(b),wb,Field.word_shrn(k,lo)) :
    {Word.to_nat(32n,Word.or(32n,wa,_)) == r : Nat}
  join_word(32n,k,j,Field.word(hi),Field.word(lo),sum)
