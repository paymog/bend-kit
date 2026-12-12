import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-quotient-word-proof.bend as W
import ./decimal-shift-compose-proof.bend as Shift
import ./decimal-whole-shift-proof.bend as Whole
import ./trunc-proof.bend as Trunc
import ./decimal-large-shift-proof.bend as Large
import ./decimal-pack-limbs-proof.bend as Packed
import ./round-remainder-proof.bend as Rem
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def count(xs: List<&2,U32>) -> Nat:
  List.length(&2,U32,xs)

def front(xs: List<&2,U32>,k: Nat) -> List<&2,U32>:
  List.take(&2,U32,xs,k)

def back(xs: List<&2,U32>,k: Nat) -> List<&2,U32>:
  List.drop(&2,U32,xs,k)

def word_nonzero(+x: U32) -> {Bool.not(U32.is_zero(x)) == Nat.is_lt(0n,U32.to_nat(x)) : Bool}:
  %Equal.sym(Bool,U32.is_zero(x),Nat.is_eq(U32.to_nat(x),0n),L.u32_is_eq_nat(x,0)) :
    {Bool.not(_) == Nat.is_lt(0n,U32.to_nat(x)) : Bool}
  Whole.nonzero(U32.to_nat(x))

def limb_sticky(+base: Nat,+x: U32,+t: List<&2,U32>,pos: N.lt(0n,base),tail: {F.Big.any(t) == Nat.is_lt(0n,Big.value(base,t)) : Bool}) ->
    {F.Big.any(Con{x,t}) == Nat.is_lt(0n,Big.value(base,Con{x,t})) : Bool}:
  +h = Big.value(base,t)
  +n = U32.to_nat(x)
  %Equal.sym(Bool,F.Big.any(t),Nat.is_lt(0n,h),tail) : {Bool.or(Bool.not(U32.is_zero(x)),_) == Nat.is_lt(0n,W.push(base,h,n)) : Bool}
  %Equal.sym(Bool,Bool.not(U32.is_zero(x)),Nat.is_lt(0n,n),word_nonzero(x)) : {Bool.or(_,Nat.is_lt(0n,h)) == Nat.is_lt(0n,W.push(base,h,n)) : Bool}
  Shift.positive(h,n,base,pos)

def any(xs: List<&2,U32>,+base: Nat,+pos: N.lt(0n,base)) -> {F.Big.any(xs) == Nat.is_lt(0n,Big.value(base,xs)) : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}: limb_sticky(base,x,t,pos,any(t,base,pos))

type Split<-base: Nat,-xs: List<&2,U32>,-k: Nat> is Type:
  Split{kept: Big.limbs(back(xs,k),base),
    length: {Nat.add(count(back(xs,k)),k) == count(xs) : Nat},
    value: {W.push(Nat.pow(base,k),Big.value(base,back(xs,k)),Big.value(base,front(xs,k))) == Big.value(base,xs) : Nat},
    residue: N.lt(Big.value(base,front(xs,k)),Nat.pow(base,k))}

def extend(+base: Nat,+x: U32,+t: List<&2,U32>,+k: Nat,limb: N.lt(U32.to_nat(x),base),p: Split<base,t,k>) -> Split<base,Con{x,t},1n+k>:
  Split{kept,length,value,fit} = p
  +n = count(back(t,k))
  +q = Big.value(base,back(t,k))
  +r = Big.value(base,front(t,k))
  +xv = U32.to_nat(x)
  +scale = Nat.pow(base,k)
  +lo = W.push(base,r,xv)
  +count_eq = Equal.trans(Nat,Nat.add(n,1n+k),1n+Nat.add(n,k),1n+count(t),N.add_succ(n,k),
    Equal.cong(Nat,Nat,z => 1n+z,Nat.add(n,k),count(t),length))
  +split : {W.push(Nat.mul(base,scale),q,lo) == Big.value(base,Con{x,t}) : Nat} =
    (%N.mul_comm(scale,base) : {W.push(_,q,lo) == Big.value(base,Con{x,t}) : Nat};
     Shift.folded(base,scale,q,Big.value(base,t),xv,r,Big.value(base,Con{x,t}),{==},value))
  +bound : N.lt(lo,Nat.mul(base,scale)) =
    (%N.mul_comm(scale,base) : N.lt(lo,_); Rem.rem_lt(base,r,xv,scale,fit,limb))
  Split{kept,count_eq,split,bound}
def zero_value(+v: Nat) -> {W.push(1n,v,0n) == v : Nat}:
  Equal.trans(Nat,Nat.add(Nat.mul(v,1n),0n),Nat.add(v,0n),v,
    Equal.cong(Nat,Nat,u => Nat.add(u,0n),Nat.mul(v,1n),v,N.mul_one(v)),N.add_zero(v))

def split(k: Nat,xs: List<&2,U32>,+base: Nat,limbs: Big.limbs(xs,base),valid: N.le(k,count(xs))) -> Split<base,xs,k>:
  match k xs:
    case 0n Nil{}: Split{limbs,{==},{==},{==}}
    case 0n Con{+x,+t}:
      +xs : List<&2,U32> = Con{x,t}
      Split{limbs,N.add_zero(count(xs)),zero_value(Big.value(base,xs)),{==}}
    case 1n+ n Nil{}:
      Empty.absurd(Split<base,Nil{},1n+n>,Trunc.false_true(valid))
    case 1n+ +n Con{+x,+t}:
      (h,rest) = limbs
      extend(base,x,t,n,h,split(n,t,base,rest,valid))

def bound(xs: List<&2,U32>,+base: Nat,limbs: Big.limbs(xs,base)) -> N.lt(Big.value(base,xs),Nat.pow(base,count(xs))):
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}:
      (h,rest) = limbs
      +p = Nat.pow(base,count(t))
      %N.mul_comm(p,base) : N.lt(Big.value(base,Con{x,t}),_)
      Rem.rem_lt(base,Big.value(base,t),U32.to_nat(x),p,bound(t,base,rest),h)

def power_pos(k: Nat,+base: Nat,+pos: N.lt(0n,base)) -> N.lt(0n,Nat.pow(base,k)):
  match k:
    case 0n: {==}
    case 1n+ +n: Large.product_positive(base,Nat.pow(base,n),pos,power_pos(n,base,pos))

def power_mono(a: Nat,b: Nat,+base: Nat,+pos: N.lt(0n,base),order: N.le(a,b)) -> N.le(Nat.pow(base,a),Nat.pow(base,b)):
  match a b:
    case 0n +n: N.succ_le_of_lt(0n,Nat.pow(base,n),power_pos(n,base,pos))
    case 1n+n 0n: Empty.absurd(N.le(Nat.pow(base,1n+n),1n),Trunc.false_true(order))
    case 1n+ +n 1n+ +m: N.mul_le_mul_left(Nat.pow(base,n),Nat.pow(base,m),base,power_mono(n,m,base,pos,order))

def square_power(k: Nat,+half: Nat,+base: Nat,+square: {Nat.mul(half,half) == base : Nat}) ->
    {Nat.pow(half,Nat.double(k)) == Nat.pow(base,k) : Nat}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +p = Nat.pow(half,Nat.double(n))
      +q = Nat.pow(base,n)
      %Equal.sym(Nat,p,q,square_power(n,half,base,square)) : {Nat.mul(half,Nat.mul(half,_)) == Nat.mul(base,q) : Nat}
      %square : {Nat.mul(half,Nat.mul(half,q)) == Nat.mul(_,q) : Nat}
      Equal.sym(Nat,Nat.mul(Nat.mul(half,half),q),Nat.mul(half,Nat.mul(half,q)),N.mul_assoc(half,half,q))

def fourth(+base: Nat) -> {Nat.pow(base,4n) == Packed.capacity(base) : Nat}:
  %Equal.sym(Nat,Nat.mul(base,1n),base,N.mul_one(base)) :
    {Nat.mul(base,Nat.mul(base,Nat.mul(base,_))) == Packed.capacity(base) : Nat}
  Equal.cong(Nat,Nat,n => Nat.mul(base,n),Nat.mul(base,Nat.mul(base,base)),Nat.mul(Nat.mul(base,base),base),
    Equal.sym(Nat,Nat.mul(Nat.mul(base,base),base),Nat.mul(base,Nat.mul(base,base)),N.mul_assoc(base,base,base)))

def capacity(+half: Nat,+base: Nat,square: {Nat.mul(half,half) == base : Nat}) -> {Nat.pow(half,8n) == Packed.capacity(base) : Nat}:
  Equal.trans(Nat,Nat.pow(half,8n),Nat.pow(base,4n),Packed.capacity(base),square_power(4n,half,base,square),fourth(base))

type Cut<-base: Nat,-half: Nat,-s: U32,-e: U32,-dr: U32,-xs: List<&2,U32>,-source: F.F64> is Type:
  Cut{rank: {W.push(Nat.pow(half,U32.to_nat(dr)),W.rank(F.Big.w4(back(xs,U32.to_nat(dr))),base),
      Big.value(half,front(xs,U32.to_nat(dr)))) == Big.value(half,xs) : Nat},
    remainder: N.lt(Big.value(half,front(xs,U32.to_nat(dr))),Nat.pow(half,U32.to_nat(dr))),
    sticky: {F.Big.any(front(xs,U32.to_nat(dr))) == Nat.is_lt(0n,Big.value(half,front(xs,U32.to_nat(dr)))) : Bool},
    actual: {source == F.under(s,U32.add(U32.add(e,U32.mul(dr,16)),5235),F.Big.w4(back(xs,U32.to_nat(dr))),F.Big.any(front(xs,U32.to_nat(dr)))) : F.F64}}

def duplicate_step(+base: Nat,+x: U32,+t: List<&2,U32>,+h: N.lt(U32.to_nat(x),base),pair: Big.limbs(t,base) & Big.limbs(t,base)) ->
    Big.limbs(Con{x,t},base) & Big.limbs(Con{x,t},base):
  (l,r) = pair
  ((h,l),(h,r))

def duplicate(xs: List<&2,U32>,+base: Nat,limbs: Big.limbs(xs,base)) -> Big.limbs(xs,base) & Big.limbs(xs,base):
  match xs:
    case Nil{}: (Unit{},Unit{})
    case Con{x,+t}:
      (h,rest) = limbs
      duplicate_step(base,x,t,h,duplicate(t,base,rest))

def kept_rank(+base: Nat,+half: Nat,+t: List<&2,U32>,word: {L.pow2(32n) == base : Nat},power: {L.pow2(U32.to_nat(16)) == half : Nat},
    +square: {Nat.mul(half,half) == base : Nat},+pos: N.lt(0n,half),keep: N.le(count(t),8n),
    data: Big.limbs(t,half) & Big.limbs(t,half)) -> {W.rank(F.Big.w4(t),base) == Big.value(half,t) : Nat}:
  (rank_limbs,bound_limbs) = data
  +v = Big.value(half,t)
  +enough : N.lt(v,Packed.capacity(base)) =
    (%capacity(half,base,square) : N.lt(v,_);
     N.lt_of_lt_of_le(v,Nat.pow(half,count(t)),Nat.pow(half,8n),bound(t,half,bound_limbs),power_mono(count(t),8n,half,pos,keep)))
  Packed.exact(t,base,half,word,power,square,pos,rank_limbs,enough)

def cut_at(+base: Nat,+half: Nat,+sign: U32,+e: U32,+dr: U32,+xs: List<&2,U32>,
    +word: {L.pow2(32n) == base : Nat},power: {L.pow2(U32.to_nat(16)) == half : Nat},+square: {Nat.mul(half,half) == base : Nat},+pos: N.lt(0n,half),
    keep: N.le(count(back(xs,U32.to_nat(dr))),8n),decomp: Split<half,xs,U32.to_nat(dr)>) ->
    Cut<base,half,sign,e,dr,xs,F.Rd.pos.cut(sign,xs,e,dr)>:
  Split{limbs,length,value,residue} = decomp
  +k = U32.to_nat(dr)
  +t = back(xs,k)
  +l = front(xs,k)
  +q = W.rank(F.Big.w4(t),base)
  +v = Big.value(half,t)
  +p = Nat.pow(half,k)
  +eq = kept_rank(base,half,t,word,power,square,pos,keep,duplicate(t,half,limbs))
  Cut{(%Equal.sym(Nat,q,v,eq) : {W.push(p,_,Big.value(half,l)) == Big.value(half,xs) : Nat}; value),residue,any(l,half,pos),{==}}

def cut_count(+len: U32) -> U32:
  U32.sub(len,U32.min(len,8))

type DropSize<-len: U32,-dr: U32> is Data:
  DropSize{kept: Nat,small: N.le(kept,8n),exact: {Nat.add(U32.to_nat(dr),kept) == U32.to_nat(len) : Nat}}

def keep_at(+len: U32,+kept: U32,+available: N.le(U32.to_nat(kept),U32.to_nat(len)),small: N.le(U32.to_nat(kept),8n)) ->
    DropSize<len,U32.sub(len,kept)>:
  +n = U32.to_nat(len)
  +k = U32.to_nat(kept)
  +d = U32.to_nat(U32.sub(len,kept))
  +eq = L.u32_sub_nat(len,kept,available)
  DropSize{k,small,(%Equal.sym(Nat,d,Nat.sub(n,k),eq) : {Nat.add(_,k) == n : Nat}; N.sub_add_cancel(n,k,available))}

def min_pick(a: U32,b: U32) -> {U32.min(a,b) == Bool.pick(U32,U32.is_lt(a,b),a,b) : U32}:
  match a b:
    case U32{x} U32{y}: {==}

def cut_at_min(small: Bool,+len: U32,test: {U32.is_lt(len,8) == small : Bool}) ->
    DropSize<len,U32.sub(len,Bool.pick(U32,small,len,8))>:
  match small:
    case True{}:
      +n = U32.to_nat(len)
      +lt : N.lt(n,8n) = (%L.u32_is_lt_nat(len,8) : {_ == True{} : Bool}; test)
      keep_at(len,len,N.le_refl(n),N.le_of_lt(n,8n,lt))
    case False{}:
      keep_at(len,8,N.le_of_not_lt(U32.to_nat(len),8n,(%L.u32_is_lt_nat(len,8) : {_ == False{} : Bool}; test)),{==})

def count_cut(+len: U32) -> DropSize<len,cut_count(len)>:
  %Equal.sym(U32,U32.min(len,8),Bool.pick(U32,U32.is_lt(len,8),len,8),min_pick(len,8)) : DropSize<len,U32.sub(len,_)>
  cut_at_min(U32.is_lt(len,8),len,{==})

def sum_flip(+a: Nat,+b: Nat,+n: Nat,eq: {Nat.add(a,b) == n : Nat}) -> {Nat.add(b,a) == n : Nat}:
  Equal.trans(Nat,Nat.add(b,a),Nat.add(a,b),n,N.add_comm(b,a),eq)

def cancel_length(+a: Nat,+b: Nat,+k: Nat,+n: Nat,ae: {Nat.add(a,k) == n : Nat},be: {Nat.add(b,k) == n : Nat}) -> {a == b : Nat}:
  +z = Nat.sub(n,k)
  +left : {z == a : Nat} = (%ae : {Nat.sub(_,k) == a : Nat}; N.add_sub_cancel(a,k))
  +right : {z == b : Nat} = (%be : {Nat.sub(_,k) == b : Nat}; N.add_sub_cancel(b,k))
  Equal.trans(Nat,a,z,b,Equal.sym(Nat,z,a,left),right)

def sized_cut(+base: Nat,+half: Nat,+sign: U32,+e: U32,+xs: List<&2,U32>,+dr: U32,+kept: Nat,
    word: {L.pow2(32n) == base : Nat},power: {L.pow2(U32.to_nat(16)) == half : Nat},square: {Nat.mul(half,half) == base : Nat},pos: N.lt(0n,half),
    small: N.le(kept,8n),count_eq: {Nat.add(kept,U32.to_nat(dr)) == count(xs) : Nat},decomp: Split<half,xs,U32.to_nat(dr)>) ->
    Cut<base,half,sign,e,dr,xs,F.Rd.pos.cut(sign,xs,e,dr)>:
  Split{limbs,+length,value,residue} = decomp
  +n = count(back(xs,U32.to_nat(dr)))
  +eq = cancel_length(n,kept,U32.to_nat(dr),count(xs),length,count_eq)
  cut_at(base,half,sign,e,dr,xs,word,power,square,pos,
    (%Equal.sym(Nat,n,kept,eq) : N.le(_,8n); small),Split{limbs,length,value,residue})

def through_len(+base: Nat,+half: Nat,+sign: U32,+e: U32,+xs: List<&2,U32>,+len: U32,
    word: {L.pow2(32n) == base : Nat},power: {L.pow2(U32.to_nat(16)) == half : Nat},square: {Nat.mul(half,half) == base : Nat},pos: N.lt(0n,half),
    limbs: Big.limbs(xs,half),len_eq: {U32.to_nat(len) == count(xs) : Nat},drop: DropSize<len,cut_count(len)>) ->
    Cut<base,half,sign,e,cut_count(len),xs,F.Rd.pos.cut(sign,xs,e,cut_count(len))>:
  DropSize{+k,small,exact} = drop
  +dr = cut_count(len)
  +n = U32.to_nat(dr)
  +sum : {Nat.add(n,k) == count(xs) : Nat} = Equal.trans(Nat,Nat.add(n,k),U32.to_nat(len),count(xs),exact,len_eq)
  +ok : N.le(n,count(xs)) = (%sum : N.le(n,_); N.le_add_right(n,k))
  sized_cut(base,half,sign,e,xs,dr,k,word,power,square,pos,small,sum_flip(n,k,count(xs),sum),split(n,xs,half,limbs,ok))

def reader(+base: Nat,+half: Nat,+sign: U32,+e: U32,+xs: List<&2,U32>,
    +word: {L.pow2(32n) == base : Nat},power: {L.pow2(U32.to_nat(16)) == half : Nat},square: {Nat.mul(half,half) == base : Nat},pos: N.lt(0n,half),
    limbs: Big.limbs(xs,half),room: N.lt(count(xs),base)) ->
    Cut<base,half,sign,e,cut_count(U32.from_nat(count(xs))),xs,F.Rd.pos(sign,xs,e)>:
  +len = U32.from_nat(count(xs))
  +eq = L.u32_to_from_nat(count(xs),Big.below_word(count(xs),base,word,room))
  through_len(base,half,sign,e,xs,len,word,power,square,pos,limbs,eq,count_cut(len))
