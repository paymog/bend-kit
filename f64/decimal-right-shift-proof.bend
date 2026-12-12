import Base
import ./f64.bend as F
import ./decimal-small-shift-proof.bend as Small
import ./decimal-reader-left-proof.bend as Left
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-large-shift-proof.bend as Large
import ./decimal-shift-compose-proof.bend as Compose
import ./decimal-quotient-word-proof.bend as W
import ./decimal-restoring-proof.bend as Restore
import ./decimal-limb-proof.bend as Big
import ./decimal-div-proof.bend as Digit
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def identity(+base: Nat,+w: F.W4) -> Restore.Restored(base,W.rank(w,base),1n,(w,False{})):
  +x = W.rank(w,base)
  (0n,((%Equal.sym(Nat,Nat.mul(x,1n),x,N.mul_one(x)) : {Nat.add(_,0n) == x : Nat}; N.add_zero(x)),{==},{==}))

def residual_case(z: Bool,+base: Nat,+k: U32,+a: U32,+b: U32,+c: U32,+d: U32,
    +fit: N.lt(U32.to_nat(k),32n),test: {U32.is_zero(k) == z : Bool},word: {L.pow2(32n) == base : Nat}) ->
    Restore.Restored(base,W.rank(F.W4{a,b,c,d},base),L.pow2(U32.to_nat(k)),F.W4.shr.bits(k,F.W4{a,b,c,d},False{})):
  match z:
    case True{}:
      +w : F.W4 = F.W4{a,b,c,d}
      +n = W.rank(w,base)
      %Equal.sym(U32,k,0,Left.zero_word(k,test)) : Restore.Restored(base,n,L.pow2(U32.to_nat(_)),F.W4.shr.bits(_,w,False{}))
      identity(base,w)
    case False{}:
      +w : F.W4 = F.W4{a,b,c,d}
      +n = W.rank(w,base)
      %Small.small_right(k,w,fit) : Restore.Restored(base,n,L.pow2(U32.to_nat(k)),_)
      Small.nonzero_right(k,base,a,b,c,d,fit,test,word)

def residual(+base: Nat,+k: U32,w: F.W4,fit: N.lt(U32.to_nat(k),32n),word: {L.pow2(32n) == base : Nat}) ->
    Restore.Restored(base,W.rank(w,base),L.pow2(U32.to_nat(k)),F.W4.shr.bits(k,w,False{})):
  match w:
    case F.W4{a,b,c,d}: residual_case(U32.is_zero(k),base,k,a,b,c,d,fit,{==},word)

def staged_pair(+base: Nat,+n: Nat,+p: Nat,+q: Nat,+w: F.W4,+lost: Bool,final: F.W4 & Bool,
    pos: N.lt(0n,p),fst: Restore.Restored(base,n,p,(w,lost)),snd: Restore.Restored(base,W.rank(w,base),q,final)) ->
    Restore.Restored(base,n,Nat.mul(q,p),Compose.keeping(lost,final)):
  (v,more) = final
  Compose.compose_at(base,n,p,q,w,v,lost,more,pos,fst,snd)

def staged_at(+base: Nat,+n: Nat,+p: Nat,+q: Nat,+k: U32,+w: F.W4,+lost: Bool,plain: F.W4 & Bool,
    same: {F.W4.shr.bits(k,w,lost) == Compose.keeping(lost,plain) : F.W4 & Bool},
    pos: N.lt(0n,p),first: Restore.Restored(base,n,p,(w,lost)),next: Restore.Restored(base,W.rank(w,base),q,plain)) ->
    Restore.Restored(base,n,Nat.mul(q,p),F.W4.shr.pair(k,(w,lost))):
  %Equal.sym(F.W4 & Bool,F.W4.shr.bits(k,w,lost),Compose.keeping(lost,plain),same) : Restore.Restored(base,n,Nat.mul(q,p),_)
  staged_pair(base,n,p,q,w,lost,plain,pos,first,next)

def staged(+base: Nat,+n: Nat,+p: Nat,+k: U32,whole: F.W4 & Bool,word: {L.pow2(32n) == base : Nat},fit: N.lt(U32.to_nat(k),32n),
    pos: N.lt(0n,p),first: Restore.Restored(base,n,p,whole)) ->
    Restore.Restored(base,n,Nat.mul(L.pow2(U32.to_nat(k)),p),F.W4.shr.pair(k,whole)):
  (+w,+lost) = whole
  staged_at(base,n,p,L.pow2(U32.to_nat(k)),k,w,lost,F.W4.shr.bits(k,w,False{}),
    Compose.after_bits(k,w,lost,F.W4.shr.bits(k,w,False{}),{==}),pos,first,residual(base,k,w,fit,word))

def count(+k: U32) -> {Nat.add(Nat.mul(U32.to_nat(U32.shrn(k,5n)),32n),U32.to_nat(U32.and(k,31))) == U32.to_nat(k) : Nat}:
  Big.mask_split(k,5,5n,31,{==},{==})

def limb_count(+k: U32,small: N.lt(U32.to_nat(k),128n)) -> N.lt(U32.to_nat(U32.shrn(k,5n)),4n):
  +a = U32.to_nat(U32.shrn(k,5n))
  +b = U32.to_nat(U32.and(k,31))
  +next : N.le(Nat.mul(a,32n),U32.to_nat(k)) = (%count(k) : N.le(Nat.mul(a,32n),_); N.le_add_right(Nat.mul(a,32n),b))
  N.lt_of_mul_lt_mul_right(a,4n,32n,N.lt_of_le_of_lt(Nat.mul(a,32n),U32.to_nat(k),128n,next,small))

def power_two(+width: Nat,+base: Nat,word: {L.pow2(width) == base : Nat}) ->
    {L.pow2(Nat.add(width,width)) == Nat.mul(base,base) : Nat}:
  %word : {L.pow2(Nat.add(width,width)) == Nat.mul(_ ,_) : Nat}
  Field.pow2_add(width,width)

def power_three(+width: Nat,+base: Nat,+word: {L.pow2(width) == base : Nat}) ->
    {L.pow2(Nat.add(Nat.add(width,width),width)) == Nat.mul(Nat.mul(base,base),base) : Nat}:
  %power_two(width,base,word) : {L.pow2(Nat.add(Nat.add(width,width),width)) == Nat.mul(_,base) : Nat}
  %word : {L.pow2(Nat.add(Nat.add(width,width),width)) == Nat.mul(L.pow2(Nat.add(width,width)),_) : Nat}
  Field.pow2_add(Nat.add(width,width),width)

def power_four(+width: Nat,+base: Nat,word: {L.pow2(width) == base : Nat}) ->
    {L.pow2(Nat.add(Nat.add(width,width),Nat.add(width,width))) == Nat.mul(Nat.mul(base,base),Nat.mul(base,base)) : Nat}:
  %power_two(width,base,word) : {L.pow2(Nat.add(Nat.add(width,width),Nat.add(width,width))) == Nat.mul(_ ,_) : Nat}
  Field.pow2_add(Nat.add(width,width),Nat.add(width,width))

def shifted_power(+whole: Nat,+rest: Nat,+n: Nat,+part: Nat,p: {L.pow2(whole) == part : Nat},count: {Nat.add(whole,rest) == n : Nat}) ->
    {L.pow2(n) == Nat.mul(L.pow2(rest),part) : Nat}:
  %count : {L.pow2(_) == Nat.mul(L.pow2(rest),part) : Nat}
  %p : {L.pow2(Nat.add(whole,rest)) == Nat.mul(L.pow2(rest),_) : Nat}
  Equal.trans(Nat,L.pow2(Nat.add(whole,rest)),Nat.mul(L.pow2(whole),L.pow2(rest)),Nat.mul(L.pow2(rest),L.pow2(whole)),
    Field.pow2_add(whole,rest),N.mul_comm(L.pow2(whole),L.pow2(rest)))

def residual_count(+base: Nat,+n: Nat,+scale: Nat,+k: U32,+w: F.W4,span: {U32.to_nat(k) == n : Nat},
    power: {L.pow2(n) == scale : Nat},
    step: Restore.Restored(base,W.rank(w,base),L.pow2(U32.to_nat(k)),F.W4.shr.bits(k,w,False{}))) ->
    Restore.Restored(base,W.rank(w,base),scale,F.W4.shr.bits(k,w,False{})):
  %power : Restore.Restored(base,W.rank(w,base),_,F.W4.shr.bits(k,w,False{}))
  %span : Restore.Restored(base,W.rank(w,base),L.pow2(_),F.W4.shr.bits(k,w,False{}))
  step

def staged_count(+base: Nat,+n: Nat,+scale: Nat,+whole: Nat,+p: Nat,+k: U32,+rank: Nat,-parts: F.W4 & Bool,
    power: {L.pow2(whole) == p : Nat},span: {Nat.add(whole,U32.to_nat(k)) == n : Nat},total: {L.pow2(n) == scale : Nat},
    step: Restore.Restored(base,rank,Nat.mul(L.pow2(U32.to_nat(k)),p),F.W4.shr.pair(k,parts))) ->
    Restore.Restored(base,rank,scale,F.W4.shr.pair(k,parts)):
  %total : Restore.Restored(base,rank,_,F.W4.shr.pair(k,parts))
  %Equal.sym(Nat,L.pow2(n),Nat.mul(L.pow2(U32.to_nat(k)),p),shifted_power(whole,U32.to_nat(k),n,p,power,span)) :
    Restore.Restored(base,rank,_,F.W4.shr.pair(k,parts))
  step

def drop_case(+base: Nat,+n: Nat,+scale: Nat,+whole: Nat,+p: Nat,+k: U32,+rank: Nat,parts: F.W4 & Bool,
    word: {L.pow2(32n) == base : Nat},power: {L.pow2(whole) == p : Nat},span: {Nat.add(whole,U32.to_nat(k)) == n : Nat},
    total: {L.pow2(n) == scale : Nat},fit: N.lt(U32.to_nat(k),32n),pos: N.lt(0n,p),cert: Restore.Restored(base,rank,p,parts)) ->
    Restore.Restored(base,rank,scale,F.W4.shr.pair(k,parts)):
  staged_count(base,n,scale,whole,p,k,rank,parts,power,span,total,staged(base,rank,p,k,parts,word,fit,pos,cert))

def limbs_case(q: Nat,+k: U32,+base: Nat,+n: Nat,+scale: Nat,+a: U32,+b: U32,+c: U32,+d: U32,
    +word: {L.pow2(32n) == base : Nat},fit: N.lt(U32.to_nat(k),32n),+pos: N.lt(0n,base),
    span: {Nat.add(Nat.mul(q,32n),U32.to_nat(k)) == n : Nat},total: {L.pow2(n) == scale : Nat},small: N.lt(q,4n)) ->
    Restore.Restored(base,W.rank(F.W4{a,b,c,d},base),scale,F.W4.shr.limbs(q,k,F.W4{a,b,c,d})):
  match q:
    case 0n:
      +w : F.W4 = F.W4{a,b,c,d}
      residual_count(base,n,scale,k,w,span,total,residual(base,k,w,fit,word))
    case 1n:
      +w : F.W4 = F.W4{a,b,c,d}
      drop_case(base,n,scale,32n,base,k,W.rank(w,base),F.W4.drop1(w),word,word,span,total,fit,pos,Whole.drop_one(base,a,b,c,d,word))
    case 2n:
      +w : F.W4 = F.W4{a,b,c,d}
      +p = Nat.mul(base,base)
      # Keep the exponent expression identical to power_two (bendlang/bend#1071).
      drop_case(base,n,scale,Nat.add(32n,32n),p,k,W.rank(w,base),F.W4.drop2(w),word,power_two(32n,base,word),span,total,fit,
        Large.product_positive(base,base,pos,pos),Whole.drop_two(base,a,b,c,d,word,pos))
    case 3n:
      +w : F.W4 = F.W4{a,b,c,d}
      +p = Nat.mul(Nat.mul(base,base),base)
      drop_case(base,n,scale,Nat.add(Nat.add(32n,32n),32n),p,k,W.rank(w,base),F.W4.drop3(w),word,power_three(32n,base,word),span,total,fit,
        Large.product_positive(Nat.mul(base,base),base,Large.product_positive(base,base,pos,pos),pos),
        Large.drop_three(base,a,b,c,d,word,pos))
    case 4n+t:
      Empty.absurd(Restore.Restored(base,W.rank(F.W4{a,b,c,d},base),scale,F.W4.shr.limbs(4n+t,k,F.W4{a,b,c,d})),N.lt_zero(t)(small))

def limit_le(+width: Nat,+n: Nat,+cap: Nat,+scale: Nat,limit: {L.pow2(width) == cap : Nat},total: {L.pow2(n) == scale : Nat},
    count: N.le(width,n)) -> N.le(cap,scale):
  %limit : N.le(_,scale)
  %total : N.le(L.pow2(width),_)
  Left.power_le(Nat.is_lt(width,n),width,n,{==},count)

def wide_case(wide: Bool,+base: Nat,+k: U32,+n: Nat,+scale: Nat,+a: U32,+b: U32,+c: U32,+d: U32,
    +word: {L.pow2(32n) == base : Nat},pos: N.lt(0n,base),+size: {U32.to_nat(k) == n : Nat},total: {L.pow2(n) == scale : Nat},
    test: {U32.is_ge(k,128) == wide : Bool}) ->
    Restore.Restored(base,W.rank(F.W4{a,b,c,d},base),scale,F.W4.shr.wide(wide,k,F.W4{a,b,c,d})):
  match wide:
    case True{}:
      +v = W.rank(F.W4{a,b,c,d},base)
      +width = Nat.add(Nat.add(32n,32n),Nat.add(32n,32n))
      +bound : N.le(width,n) = (%size : N.le(width,_); %L.u32_ge_le(k,128) : {_ == True{} : Bool}; test)
      +p = Nat.mul(Nat.mul(base,base),Nat.mul(base,base))
      +to_pow = limit_le(width,n,p,scale,power_four(32n,base,word),total,bound)
      Large.whole_zero(base,scale,a,b,c,d,N.lt_of_lt_of_le(v,p,scale,Large.rank_bound(base,a,b,c,d,word),to_pow),pos)
    case False{}:
      +small : N.lt(U32.to_nat(k),128n) = (%L.u32_is_lt_nat(k,128) : {_ == True{} : Bool}; Digit.lt_case(U32.cmp(k,128),test))
      +q = U32.to_nat(U32.shrn(k,5n))
      +r = U32.and(k,31)
      +span = Equal.trans(Nat,Nat.add(Nat.mul(q,32n),U32.to_nat(r)),U32.to_nat(k),n,count(k),size)
      limbs_case(q,r,base,n,scale,a,b,c,d,word,Big.low_bound(k,5,5n,31,{==},{==}),pos,span,total,limb_count(k,small))

def exact(+base: Nat,+k: U32,w: F.W4,word: {L.pow2(32n) == base : Nat},pos: N.lt(0n,base)) ->
    Restore.Restored(base,W.rank(w,base),L.pow2(U32.to_nat(k)),F.W4.shr(w,k)):
  match w:
    case F.W4{a,b,c,d}: wide_case(U32.is_ge(k,128),base,k,U32.to_nat(k),L.pow2(U32.to_nat(k)),a,b,c,d,word,pos,{==},{==},{==})
