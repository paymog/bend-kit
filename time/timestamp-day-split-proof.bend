import Base
import ../lemmas/word-arithmetic-proof.bend as Ring
import ./pure.bend as T
import ./timestamp-floor-apply-proof.bend as F
import ./timestamp-floor-word-proof.bend as WordFloor
import ./timestamp-signed-word-proof.bend as S
import ./timestamp-word-value-proof.bend as W
import ./timestamp-clock-pack-proof.bend as P
import ./timestamp-day-budget-proof.bend as B
import ./timestamp-packed-division-proof.bend as Divide
import bend-kit-int@0.3.0.0/int.bend as I
import ../int/word-model.bend as M
import ./word64-proof.bend as B64
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Bounds<-p: Nat,-h: Nat> is Data:
  Bounds{half: {h == L.pow2(63n) : Nat}, day: {Word.to_nat(64n,F.day_word()) == p : Nat},
    ppos: N.lt(0n,p), psign: N.lt(p,h), pack: N.le(Nat.mul(L.pow2(32n),p),h)}

def packed(+q: Word(64n),+s: U32) -> Word(64n):
  WordFloor.packed(64n,q,F.day_word(),W.bits(T.i64(s)))

def after_epoch(+a: Word(64n),+s: U32,+n: U32,+q: Nat,+v: Nat,+p: Nat,+h: Nat,
  ea: {Word.to_nat(64n,a) == q : Nat},+ev: {U32.to_nat(s) == v : Nat},qh: N.lt(q,L.pow2(32n)),+vr: N.lt(v,p),args: Bounds<p,h>) ->
  {F.run(packed(a,s),F.day_word(),n) == T.DateTime.at(T.Date.of_days(B64.of(a)),s,n) : Maybe<&2,T.DateTime>}:
  Bounds{+half,eb,bpos,sign,cap} = args
  +b = F.day_word()
  +r = W.bits(T.i64(s))
  +x = packed(a,s)
  +er = Equal.trans(Nat,Word.to_nat(64n,r),U32.to_nat(s),v,W.i32(s),ev)
  +e = Divide.positive(63n,a,b,r,q,p,v,h,half,ea,eb,er,bpos,vr,B.limit(q,v,p,L.pow2(32n),h,qh,vr,cap),{==},{==})
  +sr = W.nonnegative(63n,r,h,half,(%Equal.sym(Nat,Word.to_nat(64n,r),v,er) : N.lt(_,h); N.lt_trans(v,p,h,vr,sign)))
  F.positive(x,a,s,n,e,sr)

def times_positive(+a: Nat,+b: Nat,ha: N.lt(0n,a),hb: N.lt(0n,b)) -> N.lt(0n,Nat.mul(a,b)):
  N.lt_of_succ_le(0n,Nat.mul(a,b),N.mul_le_mul(1n,1n,a,b,N.succ_le_of_lt(0n,a,ha),N.succ_le_of_lt(0n,b,hb)))

def zero_neg() -> {S.neg(64n,Word.zero(64n)) == Word.zero(64n) : Word(64n)}: {==}

def midnight(+a: Word(64n),+n: U32,+q: Nat,+p: Nat,+h: Nat,ea: {Word.to_nat(64n,a) == q : Nat},
  qh: N.lt(q,L.pow2(32n)),qp: N.lt(0n,q),args: Bounds<p,h>) ->
  {F.run(packed(S.neg(64n,a),0),F.day_word(),n) == T.DateTime.at(T.Date.of_days(B64.of(S.neg(64n,a))),0,n) : Maybe<&2,T.DateTime>}:
  Bounds{half,eb,+bp,_,cap} = args
  +b = F.day_word()
  +z = Word.zero(64n)
  +d = S.neg(64n,a)
  +x = packed(d,0)
  +u = P.natural(q,0n,p)
  +pos = N.lt_of_lt_of_le(0n,Nat.mul(q,p),u,times_positive(q,p,qp,bp),N.le_add_right(Nat.mul(q,p),0n))
  +fit = B.limit(q,0n,p,L.pow2(32n),h,qh,bp,cap)
  +div : {M.Int.divmod(64n,True{},x,b) == (d,z) : Word(64n) & Word(64n)} =
    (%Equal.sym(Word(64n),x,S.neg(64n,WordFloor.packed(64n,a,b,z)),WordFloor.midnight(64n,a,b)) : {M.Int.divmod(64n,True{},_,b) == (d,z) : Word(64n) & Word(64n)};
     %zero_neg() : {M.Int.divmod(64n,True{},S.neg(64n,WordFloor.packed(64n,a,b,z)),b) == (d,_) : Word(64n) & Word(64n)};
     Divide.negative(63n,a,b,z,q,p,0n,h,half,ea,eb,L.word_zero_nat(64n),bp,bp,fit,pos,{==},{==}))
  F.positive(x,d,0,n,div,{==})

def before_subday(+a: Word(64n),+s: U32,+n: U32,+q: Nat,+v: Nat,+p: Nat,+h: Nat,
  ea: {Word.to_nat(64n,a) == q : Nat},ev: {U32.to_nat(s) == v : Nat},qh: N.lt(q,L.pow2(32n)),qp: N.lt(0n,q),+vp: N.lt(0n,v),
  +vr: N.lt(v,p),args: Bounds<p,h>) ->
  {F.run(packed(S.neg(64n,a),s),F.day_word(),n) == T.DateTime.at(T.Date.of_days(B64.of(S.neg(64n,a))),s,n) : Maybe<&2,T.DateTime>}:
  Bounds{+half,+eb,bpos,sign,cap} = args
  +b = F.day_word()
  +one = F.one_word()
  +s64 = W.bits(T.i64(s))
  +aq = Word.sub(64n,a,one)
  +ar = Word.sub(64n,b,s64)
  +d = S.neg(64n,a)
  +qq = S.neg(64n,aq)
  +rr = S.neg(64n,ar)
  +x = packed(d,s)
  +ma = Nat.sub(q,1n)
  +mb = Nat.sub(p,v)
  +l = P.natural(ma,mb,p)
  +vq = W.sub(64n,a,one,q,1n,ea,{==},N.succ_le_of_lt(0n,q,qp))
  +vs = Equal.trans(Nat,Word.to_nat(64n,s64),U32.to_nat(s),v,W.i32(s),ev)
  +vr_eq = W.sub(64n,b,s64,p,v,eb,vs,N.le_of_lt(v,p,vr))
  +rh = B.sub_strict(p,v,vp,N.le_of_lt(v,p,vr))
  +rp = B.sub_positive(p,v,vr)
  +pos = N.lt_of_lt_of_le(0n,mb,l,rp,N.le_add_left(mb,Nat.mul(ma,p)))
  +lh = B.limit(ma,mb,p,L.pow2(32n),h,N.lt_of_le_of_lt(ma,q,L.pow2(32n),N.sub_le(q,1n),qh),rh,cap)
  +qa = Ring.restore.plus(64n,a,one,True{})
  +rb = Ring.restore.plus(64n,b,s64,True{})
  +ux = WordFloor.before_epoch(64n,a,aq,b,ar,s64,one,qa,rb,{==})
  +div : {M.Int.divmod(64n,True{},x,b) == (qq,rr) : Word(64n) & Word(64n)} =
    (%Equal.sym(Word(64n),x,S.neg(64n,WordFloor.packed(64n,aq,b,ar)),ux) : {M.Int.divmod(64n,True{},_,b) == (qq,rr) : Word(64n) & Word(64n)};
     Divide.negative(63n,aq,b,ar,ma,p,mb,h,half,vq,eb,vr_eq,bpos,rh,lh,pos,{==},{==}))
  +ns = W.negative(63n,ar,h,mb,half,vr_eq,rp,N.le_of_lt(mb,h,N.lt_trans(mb,p,h,rh,sign)))
  F.negative(x,qq,rr,d,s,n,div,ns,WordFloor.subtract_one(64n,aq,one,a,qa),WordFloor.complement(64n,ar,s64,b,rb))

def before_epoch(v: Nat,+a: Word(64n),+s: U32,+n: U32,+q: Nat,+p: Nat,+h: Nat,
  ea: {Word.to_nat(64n,a) == q : Nat},ev: {U32.to_nat(s) == v : Nat},qh: N.lt(q,L.pow2(32n)),qp: N.lt(0n,q),
  vr: N.lt(v,p),args: Bounds<p,h>) ->
  {F.run(packed(S.neg(64n,a),s),F.day_word(),n) == T.DateTime.at(T.Date.of_days(B64.of(S.neg(64n,a))),s,n) : Maybe<&2,T.DateTime>}:
  match v:
    case 0n:
      +e = L.u32_to_nat_inj(s,0,ev)
      %Equal.sym(U32,s,0,e) : {F.run(packed(S.neg(64n,a),_),F.day_word(),n) == T.DateTime.at(T.Date.of_days(B64.of(S.neg(64n,a))),_,n) : Maybe<&2,T.DateTime>}
      midnight(a,n,q,p,h,ea,qh,qp,args)
    case 1n+v0: before_subday(a,s,n,q,1n+v0,p,h,ea,ev,qh,qp,{==},vr,args)

def split(early: Bool,+z: U32,+epoch: U32,+s: U32,+n: U32,+p: Nat,+h: Nat,
  +order: {Nat.is_lt(U32.to_nat(z),U32.to_nat(epoch)) == early : Bool},rest: N.lt(U32.to_nat(s),p),args: Bounds<p,h>) ->
  {F.run(packed(Word.sub(64n,W.bits(T.i64(z)),W.bits(T.i64(epoch))),s),F.day_word(),n) ==
   T.DateTime.at(T.Date.of_days(B64.of(Word.sub(64n,W.bits(T.i64(z)),W.bits(T.i64(epoch))))),s,n) : Maybe<&2,T.DateTime>}:
  match early:
    case False{}:
      +d = Word.sub(64n,W.bits(T.i64(z)),W.bits(T.i64(epoch)))
      +e = N.le_of_not_lt(U32.to_nat(z),U32.to_nat(epoch),order)
      after_epoch(d,s,n,Nat.sub(U32.to_nat(z),U32.to_nat(epoch)),U32.to_nat(s),p,h,B.difference(z,epoch,e),{==},B.difference_bound(z,epoch),rest,args)
    case True{}:
      +a = W.bits(T.i64(z))
      +b = W.bits(T.i64(epoch))
      +d = Word.sub(64n,a,b)
      +x = U32.to_nat(z)
      +y = U32.to_nat(epoch)
      +m = Word.sub(64n,b,a)
      %Equal.sym(Word(64n),d,S.neg(64n,m),S.swap_diff(64n,a,b)) :
        {F.run(packed(_,s),F.day_word(),n) == T.DateTime.at(T.Date.of_days(B64.of(_)),s,n) : Maybe<&2,T.DateTime>}
      before_epoch(U32.to_nat(s),m,s,n,Nat.sub(y,x),p,h,B.difference(epoch,z,N.le_of_lt(x,y,order)),{==},B.difference_bound(epoch,z),B.sub_positive(y,x,order),rest,args)
