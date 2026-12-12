import Base
import ./timestamp-floor-word-proof.bend as F
import ./timestamp-signed-word-proof.bend as R
import ./timestamp-word-value-proof.bend as V
import ./timestamp-word-division-proof.bend as D
import ./timestamp-clock-pack-proof.bend as P
import ./civil-capacity-proof.bend as C
import bend-kit-int@0.2.0.0/int.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def pack_nat(+n: Nat,+q: Word(n),+b: Word(n),+r: Word(n),+a: Nat,+p: Nat,+c: Nat,+cap: Nat,+ec: {cap == L.pow2(n) : Nat},
  eq: {Word.to_nat(n,q) == a : Nat},eb: {Word.to_nat(n,b) == p : Nat},er: {Word.to_nat(n,r) == c : Nat},+fit: N.lt(P.natural(a,c,p),cap)) ->
  {Word.to_nat(n,F.packed(n,q,b,r)) == P.natural(a,c,p) : Nat}:
  +u = Nat.mul(a,p)
  +m = V.mul(n,q,b,a,p,cap,ec,eq,eb,N.lt_of_le_of_lt(u,Nat.add(u,c),cap,N.le_add_right(u,c),fit))
  V.add(n,Word.mul(n,q,b),r,u,c,cap,ec,m,er,fit)

def widened_cap(+n: Nat,+h: Nat,e: {h == L.pow2(n) : Nat}) -> {Nat.double(h) == L.pow2(1n+n) : Nat}:
  Equal.cong(Nat,Nat,Nat.double,h,L.pow2(n),e)

def below_cap(+x: Nat,+h: Nat,+fit: N.lt(x,h)) -> N.lt(x,Nat.double(h)):
  N.lt_trans(x,h,Nat.double(h),fit,C.twice.more(h,N.lt_of_le_of_lt(0n,x,h,N.zero_le(x),fit)))

def pos_abs(+n: Nat,+w: Word(n),e: {I.Int.msb(n,w) == False{} : Bool}) -> {I.Int.abs(n,w) == w : Word(n)}:
  %Equal.sym(Bool,I.Int.msb(n,w),False{},e) : {I.Int.neg_if(n,_,w) == w : Word(n)}
  {==}

def neg_abs(+n: Nat,+w: Word(n),e: {I.Int.msb(n,R.neg(n,w)) == True{} : Bool}) ->
  {I.Int.abs(n,R.neg(n,w)) == w : Word(n)}:
  %Equal.sym(Bool,I.Int.msb(n,R.neg(n,w)),True{},e) : {I.Int.neg_if(n,_,R.neg(n,w)) == w : Word(n)}
  R.neg_twice(n,w)

def positive(+n: Nat,+q: Word(1n+n),+b: Word(1n+n),+r: Word(1n+n),+a: Nat,+p: Nat,+c: Nat,+h: Nat,+ec: {h == L.pow2(n) : Nat},
  +eq: {Word.to_nat(1n+n,q) == a : Nat},+eb: {Word.to_nat(1n+n,b) == p : Nat},+er: {Word.to_nat(1n+n,r) == c : Nat},
  hp: N.lt(0n,p),hr: N.lt(c,p),+fit: N.lt(P.natural(a,c,p),h),
  z: {I.Int.is_zero(1n+n,b) == False{} : Bool},bp: {I.Int.msb(1n+n,b) == False{} : Bool}) ->
  {I.Int.divmod(1n+n,True{},F.packed(1n+n,q,b,r),b) == (q,r) : Word(1n+n) & Word(1n+n)}:
  +m : Nat = 1n+n
  +w = F.packed(m,q,b,r)
  +x = P.natural(a,c,p)
  +e = pack_nat(m,q,b,r,a,p,c,Nat.double(h),widened_cap(n,h,ec),eq,eb,er,below_cap(x,h,fit))
  +s = V.nonnegative(n,w,h,ec,(%Equal.sym(Nat,Word.to_nat(m,w),x,e) : N.lt(_,h); fit))
  D.signed(m,w,b,w,q,r,False{},z,s,bp,pos_abs(m,w,s),D.packed(m,w,b,q,r,x,a,c,p,e,eb,eq,er,hp,hr,{==}))

def negative(+n: Nat,+q: Word(1n+n),+b: Word(1n+n),+r: Word(1n+n),+a: Nat,+p: Nat,+c: Nat,+h: Nat,+ec: {h == L.pow2(n) : Nat},
  +eq: {Word.to_nat(1n+n,q) == a : Nat},+eb: {Word.to_nat(1n+n,b) == p : Nat},+er: {Word.to_nat(1n+n,r) == c : Nat},
  hp: N.lt(0n,p),hr: N.lt(c,p),+fit: N.lt(P.natural(a,c,p),h),pos: N.lt(0n,P.natural(a,c,p)),
  z: {I.Int.is_zero(1n+n,b) == False{} : Bool},bp: {I.Int.msb(1n+n,b) == False{} : Bool}) ->
  {I.Int.divmod(1n+n,True{},R.neg(1n+n,F.packed(1n+n,q,b,r)),b) == (R.neg(1n+n,q),R.neg(1n+n,r)) : Word(1n+n) & Word(1n+n)}:
  +m : Nat = 1n+n
  +w = F.packed(m,q,b,r)
  +x = P.natural(a,c,p)
  +e = pack_nat(m,q,b,r,a,p,c,Nat.double(h),widened_cap(n,h,ec),eq,eb,er,below_cap(x,h,fit))
  +s = V.negative(n,w,h,x,ec,e,pos,N.le_of_lt(x,h,fit))
  D.signed(m,R.neg(m,w),b,w,q,r,True{},z,s,bp,neg_abs(m,w,s),D.packed(m,w,b,q,r,x,a,c,p,e,eb,eq,er,hp,hr,{==}))
