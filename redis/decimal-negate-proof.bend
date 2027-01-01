import Base
import ./pure.bend as R
import ./decimal-div10-proof.bend as D
import ./decimal-parse-proof.bend as Parse
import ../bits/field-proof.bend as F
import ../bignum/add-proof.bend as Add
import ../bignum/add-limbs-proof.bend as Limbs
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def xor_all(a: Bool) -> {Bool.xor(a,True{}) == Bool.not(a) : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def xor_ones(n: Nat,+w: Word(n)) -> {Word.xor(n,w,Word.not(n,Word.zero(n))) == Word.not(n,w) : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+ +p WCon{+b,+t}:
      %Equal.sym(Bool,Bool.xor(b,True{}),Bool.not(b),xor_all(b)) :
        {WCon{_,Word.xor(p,t,Word.not(p,Word.zero(p)))} == WCon{Bool.not(b),Word.not(p,t)} : Word(1n+p)}
      %Equal.sym(Word(p),Word.xor(p,t,Word.not(p,Word.zero(p))),Word.not(p,t),xor_ones(p,t)) :
        {WCon{Bool.not(b),_} == WCon{Bool.not(b),Word.not(p,t)} : Word(1n+p)}
      {==}

def not_word(+x: U32) -> {U32.xor(x,4294967295) == U32{Word.not(32n,F.word(x))} : U32}:
  match x:
    case U32{+w}: Equal.cong(Word(32n),U32,z => U32{z},Word.xor(32n,w,Word.not(32n,Word.zero(32n))),Word.not(32n,w),xor_ones(32n,w))

def not_value_at(+n: Nat,+w: Word(n),+cap: Nat,width: {L.pow2(n) == cap : Nat}) ->
    {1n+Nat.add(Word.to_nat(n,Word.not(n,w)),Word.to_nat(n,w)) == cap : Nat}:
  Equal.trans(Nat,1n+Nat.add(Word.to_nat(n,Word.not(n,w)),Word.to_nat(n,w)),L.pow2(n),cap,L.word_not_nat(n,w),width)

def not_value(+x: U32,+cap: Nat,width: {L.pow2(32n) == cap : Nat}) ->
    {1n+Nat.add(U32.to_nat(U32{Word.not(32n,F.word(x))}),U32.to_nat(x)) == cap : Nat}:
  match x:
    case U32{+w}: not_value_at(32n,w,cap,width)

def complement(+x: U32,+cap: Nat,width: {L.pow2(32n) == cap : Nat}) ->
    {1n+Nat.add(U32.to_nat(U32.xor(x,4294967295)),U32.to_nat(x)) == cap : Nat}:
  %Equal.sym(U32,U32.xor(x,4294967295),U32{Word.not(32n,F.word(x))},not_word(x)) :
    {1n+Nat.add(U32.to_nat(_),U32.to_nat(x)) == cap : Nat}
  not_value(x,cap,width)

def neg_word(+x: U32,+cap: Nat,+width: {L.pow2(32n) == cap : Nat},positive: N.lt(0n,U32.to_nat(x))) ->
    {Nat.add(U32.to_nat(U32.add(U32.xor(x,4294967295),1)),U32.to_nat(x)) == cap : Nat}:
  +nx = U32.xor(x,4294967295)
  +a = U32.to_nat(nx)
  +b = U32.to_nat(x)
  +same = complement(x,cap,width)
  +bound : N.lt(1n+a,cap) = (
    %same : N.lt(1n+a,_)
    N.succ_lt_succ(a,Nat.add(a,b),
      (%N.add_zero(a) : N.lt(_,Nat.add(a,b)); N.add_lt_add_left(0n,b,a,positive))))
  +sum : {Nat.add(a,1n) == 1n+a : Nat} = N.add_comm(a,1n)
  +fits : N.lt(Nat.add(a,1n),cap) = (%Equal.sym(Nat,Nat.add(a,1n),1n+a,sum) : N.lt(_,cap); bound)
  %Equal.sym(Nat,U32.to_nat(U32.add(nx,1)),Nat.add(a,1n),Limbs.plus.exact(nx,1,cap,Equal.sym(Nat,L.pow2(32n),cap,width),fits)) : {Nat.add(_,b) == cap : Nat}
  %Equal.sym(Nat,Nat.add(a,1n),1n+a,sum) : {Nat.add(_,b) == cap : Nat}
  same

def n_hi(p: U32 & U32) -> U32:
  (a,b) = p
  a

def n_lo(p: U32 & U32) -> U32:
  (a,b) = p
  b

def rank_sum(+cap: Nat,+h: U32,+l: U32,+a: U32,+b: U32) ->
    {Nat.add(D.number(cap,a,b),D.number(cap,h,l)) == D.pair(cap,Nat.add(U32.to_nat(a),U32.to_nat(h)),Nat.add(U32.to_nat(b),U32.to_nat(l))) : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +z = U32.to_nat(h)
  +w = U32.to_nat(l)
  +lo = Nat.add(y,w)
  %Equal.sym(Nat,Nat.mul(Nat.add(x,z),cap),Nat.add(Nat.mul(x,cap),Nat.mul(z,cap)),N.add_mul(x,z,cap)) :
    {Nat.add(D.number(cap,a,b),D.number(cap,h,l)) == Nat.add(_,lo) : Nat}
  Add.mix(Nat.mul(x,cap),y,Nat.mul(z,cap),w)

def rank_lt(+cap: Nat,+h: U32,+l: U32,+width: {L.pow2(32n) == cap : Nat}) -> N.lt(D.number(cap,h,l),Nat.mul(cap,cap)):
  +x = U32.to_nat(h)
  +y = U32.to_nat(l)
  +p = Nat.mul(x,cap)
  N.lt_of_lt_of_le(Nat.add(p,y),Nat.add(p,cap),Nat.mul(cap,cap),N.add_lt_add_left(y,cap,p,Parse.word_lt(l,cap,width)),
    (%N.succ_mul(x,cap) : N.le(_,Nat.mul(cap,cap)); N.mul_le_mul_right(1n+x,cap,cap,N.succ_le_of_lt(x,cap,Parse.word_lt(h,cap,width)))))

def pos_nat(t: Nat,e: {Nat.is_eq(t,0n) == False{} : Bool}) -> N.lt(0n,t):
  match t:
    case 0n: Empty.absurd(N.lt(0n,0n),B.false_ne_true()(Equal.sym(Bool,True{},False{},e)))
    case 1n+p: {==}

def pos_word(+x: U32,e: {U32.is_eq(x,0) == False{} : Bool}) -> N.lt(0n,U32.to_nat(x)):
  pos_nat(U32.to_nat(x),(%L.u32_is_eq_nat(x,0) : {_ == False{} : Bool}; e))

def zero_word(+x: U32,e: {U32.is_eq(x,0) == True{} : Bool}) -> {x == 0 : U32}:
  L.u32_to_nat_inj(x,0,N.eq_of_is_eq(U32.to_nat(x),0n,(%L.u32_is_eq_nat(x,0) : {_ == True{} : Bool}; e)))

def hi_pos(+cap: Nat,h: Nat,pos: N.lt(0n,D.pair(cap,h,0n))) -> N.lt(0n,h):
  match h:
    case 0n:
      +eq : {D.pair(cap,0n,0n) == 0n : Nat} =
        Equal.trans(Nat,D.pair(cap,0n,0n),Nat.mul(0n,cap),0n,N.add_zero(Nat.mul(0n,cap)),N.zero_mul(cap))
      Empty.absurd(N.lt(0n,0n),N.lt_zero(0n)((%eq : N.lt(0n,_); pos)))
    case 1n+p: {==}

def add_zero(+x: U32,+cap: Nat,+width: {L.pow2(32n) == cap : Nat}) -> {U32.add(x,0) == x : U32}:
  +n = U32.to_nat(x)
  +room : N.lt(Nat.add(n,0n),cap) = (%Equal.sym(Nat,Nat.add(n,0n),n,N.add_zero(n)) : N.lt(_,cap); Parse.word_lt(x,cap,width))
  L.u32_to_nat_inj(U32.add(x,0),x,
    Equal.trans(Nat,U32.to_nat(U32.add(x,0)),Nat.add(n,0n),n,Limbs.plus.exact(x,0,cap,Equal.sym(Nat,L.pow2(32n),cap,width),room),N.add_zero(n)))

def no_lo(+cap: Nat,+h: U32,+width: {L.pow2(32n) == cap : Nat},pos: N.lt(0n,D.number(cap,h,0))) ->
    {Nat.add(D.number(cap,n_hi(R.i64.neg(h,0)),n_lo(R.i64.neg(h,0))),D.number(cap,h,0)) == Nat.mul(cap,cap) : Nat}:
  +a = U32.add(U32.xor(h,4294967295),1)
  +s = Nat.add(U32.to_nat(a),U32.to_nat(h))
  +e : {s == cap : Nat} = neg_word(h,cap,width,hi_pos(cap,U32.to_nat(h),pos))
  Equal.trans(Nat,Nat.add(D.number(cap,a,0),D.number(cap,h,0)),D.pair(cap,s,0n),Nat.mul(cap,cap),
    rank_sum(cap,h,0,a,0),
    (%Equal.sym(Nat,s,cap,e) : {D.pair(cap,_,0n) == Nat.mul(cap,cap) : Nat}; N.add_zero(Nat.mul(cap,cap))))

def carry_sum(+cap: Nat,+hs: Nat,+ls: Nat,hi: {1n+hs == cap : Nat},lo: {ls == cap : Nat}) ->
    {D.pair(cap,hs,ls) == Nat.mul(cap,cap) : Nat}:
  %Equal.sym(Nat,ls,cap,lo) : {D.pair(cap,hs,_) == Nat.mul(cap,cap) : Nat}
  Equal.trans(Nat,D.pair(cap,hs,cap),Nat.mul(1n+hs,cap),Nat.mul(cap,cap),
    Equal.sym(Nat,Nat.mul(1n+hs,cap),D.pair(cap,hs,cap),N.succ_mul(hs,cap)),
    Equal.cong(Nat,Nat,x => Nat.mul(x,cap),1n+hs,cap,hi))

type WordWidth<-cap: Nat> is Data:
  WordWidth{equal: {L.pow2(32n) == cap : Nat}}

def width_of(+cap: Nat,w: WordWidth<cap>) -> {L.pow2(32n) == cap : Nat}:
  WordWidth{equal} = w
  equal

def with_lo(+cap: Nat,+h: U32,+l: U32,+width: WordWidth<cap>,+present: {U32.is_eq(l,0) == False{} : Bool}) ->
    {Nat.add(D.number(cap,n_hi(R.i64.neg(h,l)),n_lo(R.i64.neg(h,l))),D.number(cap,h,l)) == Nat.mul(cap,cap) : Nat}:
  +a = U32.xor(h,4294967295)
  +al = U32.add(U32.xor(l,4294967295),1)
  +hs = Nat.add(U32.to_nat(a),U32.to_nat(h))
  +ls = Nat.add(U32.to_nat(al),U32.to_nat(l))
  +x = D.number(cap,h,l)
  %Equal.sym(Bool,U32.is_eq(l,0),False{},present) : {Nat.add(D.number(cap,U32.add(a,Bool.pick(U32,_,1,0)),al),x) == Nat.mul(cap,cap) : Nat}
  %Equal.sym(U32,U32.add(a,0),a,add_zero(a,cap,width_of(cap,width))) : {Nat.add(D.number(cap,_,al),x) == Nat.mul(cap,cap) : Nat}
  Equal.trans(Nat,Nat.add(D.number(cap,a,al),x),D.pair(cap,hs,ls),Nat.mul(cap,cap),rank_sum(cap,h,l,a,al),
    carry_sum(cap,hs,ls,complement(h,cap,width_of(cap,width)),neg_word(l,cap,width_of(cap,width),pos_word(l,present))))

def negates(z: Bool,+cap: Nat,+h: U32,+l: U32,width: {L.pow2(32n) == cap : Nat},pos: N.lt(0n,D.number(cap,h,l)),
    zero: {U32.is_eq(l,0) == z : Bool}) ->
    {Nat.add(D.number(cap,n_hi(R.i64.neg(h,l)),n_lo(R.i64.neg(h,l))),D.number(cap,h,l)) == Nat.mul(cap,cap) : Nat}:
  match z:
    case False{}: with_lo(cap,h,l,WordWidth{width},zero)
    case True{}:
      +e = zero_word(l,zero)
      %Equal.sym(U32,l,0,e) :
        {Nat.add(D.number(cap,n_hi(R.i64.neg(h,_)),n_lo(R.i64.neg(h,_))),D.number(cap,h,_)) == Nat.mul(cap,cap) : Nat}
      no_lo(cap,h,width,(%e : N.lt(0n,D.number(cap,h,_)); pos))

def sum_total(+cap: Nat,+h: U32,+l: U32,width: {L.pow2(32n) == cap : Nat},pos: N.lt(0n,D.number(cap,h,l))) ->
    {Nat.add(D.number(cap,n_hi(R.i64.neg(h,l)),n_lo(R.i64.neg(h,l))),D.number(cap,h,l)) == Nat.mul(cap,cap) : Nat}:
  negates(U32.is_eq(l,0),cap,h,l,width,pos,{==})
