import Base
import ./pure.bend as T
import ./epoch-bias-proof.bend as B
import ./epoch-interval-proof.bend as R
import bend-kit-int@0.3.0.0/int.bend as I
import ../int/word-model.bend as M
import ./word64-proof.bend as B64
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def accepts(+d: I.I64,+lo: I.I64,+hi: I.I64) -> Bool:
  Bool.and(I.I64.is_ge(d,lo),I.I64.is_le(d,hi))

def rank(+n: Nat,w: Word(n)) -> Nat:
  Word.to_nat(n,B.bias(n,w))

def order(+n: Nat,+d: Word(n),+lo: Word(n),+hi: Word(n)) ->
  {Bool.and(Cmp.is_ge(M.Int.cmp(n,True{},d,lo)),Cmp.is_le(M.Int.cmp(n,True{},d,hi))) == R.inside(rank(n,d),rank(n,lo),rank(n,hi)) : Bool}:
  %Equal.sym(Cmp,Word.cmp(n,B.bias(n,d),B.bias(n,lo)),Nat.cmp(rank(n,d),rank(n,lo)),L.word_cmp_nat(n,B.bias(n,d),B.bias(n,lo))) :
    {Bool.and(Cmp.is_ge(_),Cmp.is_le(M.Int.cmp(n,True{},d,hi))) == R.inside(rank(n,d),rank(n,lo),rank(n,hi)) : Bool}
  %Equal.sym(Cmp,Word.cmp(n,B.bias(n,d),B.bias(n,hi)),Nat.cmp(rank(n,d),rank(n,hi)),L.word_cmp_nat(n,B.bias(n,d),B.bias(n,hi))) :
    {Bool.and(Nat.is_ge(rank(n,d),rank(n,lo)),Cmp.is_le(_)) == R.inside(rank(n,d),rank(n,lo),rank(n,hi)) : Bool}
  Equal.cong(Bool,Bool,v => Bool.and(v,Nat.is_le(rank(n,d),rank(n,hi))),Nat.is_ge(rank(n,d),rank(n,lo)),Nat.is_le(rank(n,lo),rank(n,d)),N.is_ge_eq_is_le(rank(n,d),rank(n,lo)))

def rank_add(+n: Nat,+a: Word(n),+p: Word(n)) ->
  {rank(n,Word.add(n,a,p)) == Nat.mod(Nat.add(rank(n,a),Word.to_nat(n,p)),L.pow2(n)) : Nat}:
  +x = B.bias(n,Word.add(n,a,p))
  +y = Word.add(n,B.bias(n,a),p)
  Equal.trans(Nat,Word.to_nat(n,x),Word.to_nat(n,y),Nat.mod(Nat.add(rank(n,a),Word.to_nat(n,p)),L.pow2(n)),
    Equal.cong(Word(n),Nat,w => Word.to_nat(n,w),x,y,B.add(n,a,p)),L.word_add_mod(n,B.bias(n,a),p))

def sub_shift(+n: Nat,+a: Word(n),+p: Word(n),+b: Word(n),
  sum: {Word.add(n,a,p) == b : Word(n)},nc: {L.carry(n,a,p,False{}) == False{} : Bool}) ->
  {Nat.sub(Word.to_nat(n,b),Word.to_nat(n,p)) == Word.to_nat(n,a) : Nat}:
  +r = Word.to_nat(n,b)
  +x = Word.to_nat(n,a)
  +y = Word.to_nat(n,p)
  +plus : {r == Nat.add(x,y) : Nat} =
    (%sum : {Word.to_nat(n,_) == Nat.add(x,y) : Nat};
     %N.add_zero(Word.to_nat(n,Word.add(n,a,p))) : {_ == Nat.add(x,y) : Nat};
     %nc : {Nat.add(Word.to_nat(n,Word.add(n,a,p)),L.scale(_,L.pow2(n))) == Nat.add(x,y) : Nat};
     L.word_adc_nat(n,a,p,False{}))
  Equal.trans(Nat,Nat.sub(r,y),Nat.sub(Nat.add(x,y),y),x,
    Equal.cong(Nat,Nat,v => Nat.sub(v,y),r,Nat.add(x,y),plus),N.add_sub_cancel(x,y))

def ordered(+n: Nat,+a: Word(n),+b: Word(n),h: {Cmp.is_le(Word.cmp(n,a,b)) == True{} : Bool}) ->
  N.le(Word.to_nat(n,a),Word.to_nat(n,b)):
  %L.word_cmp_nat(n,a,b) : {Cmp.is_le(_) == True{} : Bool}
  h

def interval(+x: Nat,+s: Nat,+p: Nat,+lo: Nat,+hi: Nat,+l: Nat,+h: Nat,+cap: Nat,
  sum: {s == Nat.mod(Nat.add(x,p),cap) : Nat},elo: {Nat.sub(lo,p) == l : Nat},ehi: {Nat.sub(hi,p) == h : Nat},
  fit: N.lt(x,cap),shift: N.le(p,lo),top: N.lt(hi,cap),ord: N.le(lo,hi)) ->
  {R.inside(s,lo,hi) == R.inside(x,l,h) : Bool}:
  %Equal.sym(Nat,s,Nat.mod(Nat.add(x,p),cap),sum) : {R.inside(_,lo,hi) == R.inside(x,l,h) : Bool}
  %elo : {R.inside(Nat.mod(Nat.add(x,p),cap),lo,hi) == R.inside(x,_,h) : Bool}
  %ehi : {R.inside(Nat.mod(Nat.add(x,p),cap),lo,hi) == R.inside(x,Nat.sub(lo,p),_) : Bool}
  R.translate(Nat.is_lt(Nat.add(x,p),cap),x,p,lo,hi,cap,{==},fit,shift,top,ord)

def words(+n: Nat,+a: Word(n),+p: Word(n),+lo: Word(n),+hi: Word(n),+l: Word(n),+h: Word(n),
  elo: {Word.add(n,B.bias(n,l),p) == B.bias(n,lo) : Word(n)},ehi: {Word.add(n,B.bias(n,h),p) == B.bias(n,hi) : Word(n)},
  clo: {L.carry(n,B.bias(n,l),p,False{}) == False{} : Bool},chi: {L.carry(n,B.bias(n,h),p,False{}) == False{} : Bool},
  shift: {Cmp.is_le(Word.cmp(n,p,B.bias(n,lo))) == True{} : Bool},ord: {Cmp.is_le(Word.cmp(n,B.bias(n,lo),B.bias(n,hi))) == True{} : Bool}) ->
  {Bool.and(Cmp.is_ge(M.Int.cmp(n,True{},Word.add(n,a,p),lo)),Cmp.is_le(M.Int.cmp(n,True{},Word.add(n,a,p),hi))) ==
   Bool.and(Cmp.is_ge(M.Int.cmp(n,True{},a,l)),Cmp.is_le(M.Int.cmp(n,True{},a,h))) : Bool}:
  +s = Word.add(n,a,p)
  +lhs = R.inside(rank(n,s),rank(n,lo),rank(n,hi))
  +rhs = R.inside(rank(n,a),rank(n,l),rank(n,h))
  +o = Bool.and(Cmp.is_ge(M.Int.cmp(n,True{},a,l)),Cmp.is_le(M.Int.cmp(n,True{},a,h)))
  %Equal.sym(Bool,Bool.and(Cmp.is_ge(M.Int.cmp(n,True{},s,lo)),Cmp.is_le(M.Int.cmp(n,True{},s,hi))),lhs,order(n,s,lo,hi)) : {_ == o : Bool}
  Equal.trans(Bool,lhs,rhs,o,
    interval(rank(n,a),rank(n,s),Word.to_nat(n,p),rank(n,lo),rank(n,hi),rank(n,l),rank(n,h),L.pow2(n),rank_add(n,a,p),
      sub_shift(n,B.bias(n,l),p,B.bias(n,lo),elo,clo),sub_shift(n,B.bias(n,h),p,B.bias(n,hi),ehi,chi),
      L.word_to_nat_lt(n,B.bias(n,a)),ordered(n,p,B.bias(n,lo),shift),L.word_to_nat_lt(n,B.bias(n,hi)),ordered(n,B.bias(n,lo),B.bias(n,hi),ord)),
    Equal.sym(Bool,o,rhs,order(n,a,l,h)))

def bits(v: I.I64) -> Word(64n): B64.bits(v)

def lower() -> I.I64:
  I.I64.neg(T.i64(719528))

def upper() -> I.I64:
  T.i64(2932896)

def ordered.bits(+d: I.I64,+lo: I.I64,+hi: I.I64) ->
  {accepts(d,lo,hi) == Bool.and(Cmp.is_ge(M.Int.cmp(64n,True{},bits(d),bits(lo))),Cmp.is_le(M.Int.cmp(64n,True{},bits(d),bits(hi)))) : Bool}:
  %B64.cmp(d,lo) : {accepts(d,lo,hi) == Bool.and(Cmp.is_ge(_),Cmp.is_le(M.Int.cmp(64n,True{},bits(d),bits(hi)))) : Bool}
  %B64.cmp(d,hi) : {accepts(d,lo,hi) == Bool.and(Cmp.is_ge(I.I64.cmp(d,lo)),Cmp.is_le(_)) : Bool}
  {==}

def signed.guard(+days: I.I64) ->
  {accepts(I.I64.add(days,T.i64(T.Z.EPOCH())),T.i64(146037),T.i64(3798461)) == accepts(days,lower(),upper()) : Bool}:
  +a = bits(days)
  +p = bits(T.i64(T.Z.EPOCH()))
  +lo = bits(T.i64(146037))
  +hi = bits(T.i64(3798461))
  +l = bits(lower())
  +h = bits(upper())
  +s = I.I64.add(days,T.i64(T.Z.EPOCH()))
  %Equal.sym(Bool,accepts(s,T.i64(146037),T.i64(3798461)),Bool.and(Cmp.is_ge(M.Int.cmp(64n,True{},bits(s),lo)),Cmp.is_le(M.Int.cmp(64n,True{},bits(s),hi))),
    ordered.bits(s,T.i64(146037),T.i64(3798461))) : {_ == accepts(days,lower(),upper()) : Bool}
  %Equal.sym(Word(64n),bits(s),Word.add(64n,a,p),B64.add(days,T.i64(T.Z.EPOCH()))) :
    {Bool.and(Cmp.is_ge(M.Int.cmp(64n,True{},_,lo)),Cmp.is_le(M.Int.cmp(64n,True{},_,hi))) == accepts(days,lower(),upper()) : Bool}
  %Equal.sym(Bool,accepts(days,lower(),upper()),Bool.and(Cmp.is_ge(M.Int.cmp(64n,True{},a,l)),Cmp.is_le(M.Int.cmp(64n,True{},a,h))),
    ordered.bits(days,lower(),upper())) :
    {Bool.and(Cmp.is_ge(M.Int.cmp(64n,True{},Word.add(64n,a,p),lo)),Cmp.is_le(M.Int.cmp(64n,True{},Word.add(64n,a,p),hi))) == _ : Bool}
  words(64n,a,p,lo,hi,l,h,{==},{==},{==},{==},{==},{==})

def present(d: Maybe<&2,T.Date>) -> Bool:
  match d:
    case None{}: False{}
    case Some{_}: True{}

def check(ok: Bool,z: U32) -> {present(T.Date.of_z.if(ok,z)) == ok : Bool}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def admission(+days: I.I64) -> {present(T.Date.of_days(days)) == accepts(days,lower(),upper()) : Bool}:
  +z = I.I64.add(days,T.i64(T.Z.EPOCH()))
  +ok = accepts(z,T.i64(146037),T.i64(3798461))
  Equal.trans(Bool,present(T.Date.of_days(days)),ok,accepts(days,lower(),upper()),check(ok,I.I64.to_u32(z)),signed.guard(days))
