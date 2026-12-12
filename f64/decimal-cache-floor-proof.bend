import Base
import ./f64.bend as F
import ./decimal-read-proof.bend as Read
import ../bytes/append-proof.bend as Packed
import ./trunc-proof.bend as Trunc
import ./decimal-quotient-word-proof.bend as W
import ./decimal-restoring-proof.bend as Restore
import ./decimal-right-shift-proof.bend as Shift
import ./round-remainder-proof.bend as Rem
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def four(+a: U32,+b: U32,+c: U32,+d: U32,+e: U32,+f: U32,+g: U32,+h: U32,
    low: {U32.is_eq(a,e) == True{} : Bool} & {U32.is_eq(b,f) == True{} : Bool},
    high: {U32.is_eq(c,g) == True{} : Bool} & {U32.is_eq(d,h) == True{} : Bool}) -> {F.W4{a,b,c,d} == F.W4{e,f,g,h} : F.W4}:
  (ae,bf) = low
  (cg,dh) = high
  %Packed.u32_eq_true(a,e,ae) : {F.W4{a,b,c,d} == F.W4{_,f,g,h} : F.W4}
  %Packed.u32_eq_true(b,f,bf) : {F.W4{a,b,c,d} == F.W4{a,_,g,h} : F.W4}
  %Packed.u32_eq_true(c,g,cg) : {F.W4{a,b,c,d} == F.W4{a,b,_,h} : F.W4}
  %Packed.u32_eq_true(d,h,dh) : {F.W4{a,b,c,d} == F.W4{a,b,c,_} : F.W4}
  {==}

def eq4_pair(+a: U32,+b: U32,+c: U32,+d: U32,+e: U32,+f: U32,+g: U32,+h: U32,
    parts: {Bool.and(U32.is_eq(a,e),U32.is_eq(b,f)) == True{} : Bool} & {Bool.and(U32.is_eq(c,g),U32.is_eq(d,h)) == True{} : Bool}) ->
    {F.W4{a,b,c,d} == F.W4{e,f,g,h} : F.W4}:
  (l,r) = parts
  four(a,b,c,d,e,f,g,h,Read.inside(U32.is_eq(a,e),U32.is_eq(b,f),l),Read.inside(U32.is_eq(c,g),U32.is_eq(d,h),r))

def exact_eq(x: F.W4,y: F.W4,h: {F.Fast.eq4(x,y) == True{} : Bool}) -> {x == y : F.W4}:
  match x y:
    case F.W4{+a,+b,+c,+d} F.W4{+e,+f,+g,+i}:
      eq4_pair(a,b,c,d,e,f,g,i,Read.inside(Bool.and(U32.is_eq(a,e),U32.is_eq(b,f)),Bool.and(U32.is_eq(c,g),U32.is_eq(d,i)),h))

type Certified<-base: Nat,-scale: Nat,-lo: Nat,-hi: Nat,-cached: Bool,-out: Maybe<&2,F.Floor>> is Type:
  Ambiguous{fallback: {out == None{} : Maybe<&2,F.Floor>}}
  Accepted{q: F.W4,exact: Bool,choice: {out == Some{F.Floor{q,exact}} : Maybe<&2,F.Floor>},
    lower: N.le(Nat.mul(W.rank(q,base),scale),lo),upper: N.lt(hi,Nat.mul(1n+W.rank(q,base),scale)),
    rem: Nat,lost: Bool,split: {Nat.add(Nat.mul(W.rank(q,base),scale),rem) == lo : Nat},
    loss: {lost == Nat.is_lt(0n,rem) : Bool},
    exact_flag: {exact == Bool.and(cached,Bool.not(lost)) : Bool}}

def endpoint_loss(lost: Bool,+s: Nat,+lo: Nat,+x: Nat,+rem: Nat,flag: {lost == Nat.is_lt(0n,rem) : Bool},
    value: {Nat.add(Nat.mul(x,s),rem) == lo : Nat},test: {Bool.not(lost) == True{} : Bool}) -> {lo == Nat.mul(x,s) : Nat}:
  match lost:
    case True{}: Empty.absurd({lo == Nat.mul(x,s) : Nat},Trunc.false_true(test))
    case False{}:
      +z = N.le_of_not_lt(0n,rem,Equal.sym(Bool,False{},Nat.is_lt(0n,rem),flag))
      +eq = N.le_antisymm(rem,0n,z,N.zero_le(rem))
      %value : {_ == Nat.mul(x,s) : Nat}
      %Equal.sym(Nat,rem,0n,eq) : {Nat.add(Nat.mul(x,s),_) == Nat.mul(x,s) : Nat}
      N.add_zero(Nat.mul(x,s))

def endpoint_pair(+cached: Bool,+lost: Bool,+s: Nat,+lo: Nat,+x: Nat,+rem: Nat,flag: {lost == Nat.is_lt(0n,rem) : Bool},
    value: {Nat.add(Nat.mul(x,s),rem) == lo : Nat},checks: {cached == True{} : Bool} & {Bool.not(lost) == True{} : Bool}) ->
    {lo == Nat.mul(x,s) : Nat}:
  (cached_ok,lost_ok) = checks
  endpoint_loss(lost,s,lo,x,rem,flag,value,lost_ok)

def endpoint(+cached: Bool,+lost: Bool,+s: Nat,+lo: Nat,+x: Nat,+rem: Nat,flag: {lost == Nat.is_lt(0n,rem) : Bool},
    value: {Nat.add(Nat.mul(x,s),rem) == lo : Nat},test: {Bool.and(cached,Bool.not(lost)) == True{} : Bool}) -> {lo == Nat.mul(x,s) : Nat}:
  endpoint_pair(cached,lost,s,lo,x,rem,flag,value,Read.inside(cached,Bool.not(lost),test))

def bounds(+base: Nat,+s: Nat,+lo: Nat,+hi: Nat,+q: F.W4,+r: F.W4,+lost: Bool,+cached: Bool,
    eq: {q == r : F.W4},choice: {F.Fast.floor.same(F.Fast.eq4(q,r),q,Bool.and(cached,Bool.not(lost))) == Some{F.Floor{q,Bool.and(cached,Bool.not(lost))}} : Maybe<&2,F.Floor>},
    +ra: Nat,+rb: Nat,+a_exact: {Nat.add(Nat.mul(W.rank(q,base),s),ra) == lo : Nat},b_exact: {Nat.add(Nat.mul(W.rank(r,base),s),rb) == hi : Nat},
    b_fit: N.lt(rb,s),flag: {lost == Nat.is_lt(0n,ra) : Bool}) ->
    Certified<base,s,lo,hi,cached,F.Fast.floor.same(F.Fast.eq4(q,r),q,Bool.and(cached,Bool.not(lost)))>:
  +x = W.rank(q,base)
  +y = W.rank(r,base)
  +t = Nat.mul(x,s)
  +min : N.le(t,lo) = (%a_exact : N.le(t,_); N.le_add_right(t,ra))
  +max : N.lt(hi,Nat.mul(1n+x,s)) = (%Equal.sym(F.W4,q,r,eq) : N.lt(hi,Nat.mul(1n+W.rank(_,base),s));
    %b_exact : N.lt(_,Nat.mul(1n+y,s))
    Rem.rem_lt(s,y,rb,1n+y,N.lt_succ_self(y),b_fit))
  Accepted{q,Bool.and(cached,Bool.not(lost)),choice,min,max,ra,lost,a_exact,flag,{==}}

def sound(same: Bool,+base: Nat,+s: Nat,+lo: Nat,+hi: Nat,+q: F.W4,+r: F.W4,+lost: Bool,more: Bool,+cached: Bool,+test: {F.Fast.eq4(q,r) == same : Bool},
    lower: Restore.Restored(base,lo,s,(q,lost)),upper: Restore.Restored(base,hi,s,(r,more))) ->
    Certified<base,s,lo,hi,cached,F.Fast.floor.same(F.Fast.eq4(q,r),q,Bool.and(cached,Bool.not(lost)))>:
  match same:
    case False{}:
      Ambiguous{(%Equal.sym(Bool,F.Fast.eq4(q,r),False{},test) : {F.Fast.floor.same(_,q,Bool.and(cached,Bool.not(lost))) == None{} : Maybe<&2,F.Floor>}; {==})}
    case True{}:
      (ra,(a_exact,a_fit,loss)) = lower
      (rb,(b_exact,b_fit,unused)) = upper
      bounds(base,s,lo,hi,q,r,lost,cached,exact_eq(q,r,test),
        (%Equal.sym(Bool,F.Fast.eq4(q,r),True{},test) : {F.Fast.floor.same(_,q,Bool.and(cached,Bool.not(lost))) == Some{F.Floor{q,Bool.and(cached,Bool.not(lost))}} : Maybe<&2,F.Floor>}; {==}),
        ra,rb,a_exact,b_exact,b_fit,loss)

def outputs(+base: Nat,+s: Nat,+lo: Nat,+hi: Nat,l: F.W4 & Bool,r: F.W4 & Bool,+cached: Bool,
    lower: Restore.Restored(base,lo,s,l),upper: Restore.Restored(base,hi,s,r)) -> Certified<base,s,lo,hi,cached,F.Fast.floor.ends(l,r,cached)>:
  (+q,+lost) = l
  (+v,more) = r
  sound(F.Fast.eq4(q,v),base,s,lo,hi,q,v,lost,more,cached,{==},lower,upper)

def floor(+base: Nat,+shift: U32,+w: F.W4,+exact: Bool,+scale: Nat,
    lower: Restore.Restored(base,W.rank(w,base),scale,F.W4.shr(w,shift)),
    upper: Restore.Restored(base,W.rank(F.W4.add(w,F.W4{0,0,0,2}),base),scale,F.W4.shr(F.W4.add(w,F.W4{0,0,0,2}),shift))) ->
    Certified<base,scale,W.rank(w,base),W.rank(F.W4.add(w,F.W4{0,0,0,2}),base),exact,F.Fast.floor(shift,F.Cached{w,exact})>:
  +hi = F.W4.add(w,F.W4{0,0,0,2})
  outputs(base,scale,W.rank(w,base),W.rank(hi,base),F.W4.shr(w,shift),F.W4.shr(hi,shift),exact,lower,upper)

def certified(+base: Nat,+shift: U32,+w: F.W4,+exact: Bool,+word: {L.pow2(32n) == base : Nat},+pos: N.lt(0n,base)) ->
    Certified<base,L.pow2(U32.to_nat(shift)),W.rank(w,base),W.rank(F.W4.add(w,F.W4{0,0,0,2}),base),exact,F.Fast.floor(shift,F.Cached{w,exact})>:
  floor(base,shift,w,exact,L.pow2(U32.to_nat(shift)),Shift.exact(base,shift,w,word,pos),
    Shift.exact(base,shift,F.W4.add(w,F.W4{0,0,0,2}),word,pos))
