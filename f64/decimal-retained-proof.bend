import Base
import ./f64.bend as F
import ./decimal-large-shift-proof.bend as Large
import ./decimal-quotient-word-proof.bend as W
import ./decimal-quotient-top-proof.bend as Q
import ./decimal-nearest-proof.bend as Near
import ./decimal-norm-route-proof.bend as Route
import ./decimal-norm-exponent-proof.bend as Exp
import ./decimal-reader-left-proof.bend as Shift
import ./round-adjust-compose-proof.bend as Constants
import ./round-remainder-proof.bend as Rem
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as Field
import ../lemmas/lemmas.bend as Local
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def High(+limit: Nat,w: F.W4) -> Type:
  match w:
    case F.W4{a,b,c,d}: N.lt(U32.to_nat(a),limit)

def from_rank(+base: Nat,+limit: Nat,w: F.W4,
    bound: N.lt(W.rank(w,base),Nat.mul(limit,Nat.mul(Nat.mul(base,base),base)))) -> High(limit,w):
  match w:
    case F.W4{+a,+b,+c,+d}:
      +p = Nat.mul(Nat.mul(base,base),base)
      +tail = W.push(base,W.push(base,U32.to_nat(b),U32.to_nat(c)),U32.to_nat(d))
      +h = Nat.mul(U32.to_nat(a),p)
      +w : F.W4 = F.W4{a,b,c,d}
      +low : N.le(h,W.rank(w,base)) =
        (%Equal.sym(Nat,W.rank(w,base),Nat.add(h,tail),Large.group_three(base,U32.to_nat(a),U32.to_nat(b),U32.to_nat(c),U32.to_nat(d))) :
          N.le(h,_); N.le_add_right(h,tail))
      N.lt_of_mul_lt_mul_right(U32.to_nat(a),limit,p,N.lt_of_le_of_lt(h,W.rank(w,base),Nat.mul(limit,p),low,bound))

def mask_at(+a: U32,+width: U32,+limit: Nat,+bits: U32,power: {L.pow2(U32.to_nat(width)) == limit : Nat},
    cut: {Bits.mask(width) == bits : U32},fit: N.le(U32.to_nat(width),32n),high: N.lt(U32.to_nat(a),limit)) ->
    {U32.and(a,bits) == a : U32}:
  %cut : {U32.and(a,_) == a : U32}
  Field.and_mask_small(a,width,fit,(%Equal.sym(Nat,L.pow2(U32.to_nat(width)),limit,power) : N.lt(U32.to_nat(a),_); high))

def mask(+a: U32,+limit: Nat,power: {L.pow2(U32.to_nat(21)) == limit : Nat},high: N.lt(U32.to_nat(a),limit)) ->
    {U32.and(a,2097151) == a : U32}:
  mask_at(a,21,limit,2097151,power,{==},{==},high)

def same_power(n: Nat) -> {Local.pow2(n) == L.pow2(n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p: Equal.cong(Nat,Nat,Nat.double,Local.pow2(p),L.pow2(p),same_power(p))

def local_width(+n: Nat,+base: Nat,word: {L.pow2(n) == base : Nat}) -> {Local.pow2(n) == base : Nat}:
  Equal.trans(Nat,Local.pow2(n),L.pow2(n),base,same_power(n),word)

def nearest_at(+sign: U32,+exp: U32,+sticky: Bool,+base: Nat,+limit: Nat,+a: U32,+b: U32,+c: U32,+d: U32,
    word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(2097152) == limit : Nat},power: {L.pow2(U32.to_nat(21)) == limit : Nat},
    +top: N.lt(U32.to_nat(a),limit),room: N.lt(limit,base)) -> Near.Replay<sign,exp,a,b,c,d,sticky,base,limit>:
  Near.aligned_round(sign,exp,a,b,c,d,sticky,base,limit,local_width(32n,base,word),cut,mask(a,limit,power,top),top,room)

def Rounded(+sign: U32,+exp: U32,+sticky: Bool,+base: Nat,+limit: Nat,w: F.W4) -> Type:
  match w:
    case F.W4{a,b,c,d}: Near.Replay<sign,exp,a,b,c,d,sticky,base,limit>

def nearest(+sign: U32,+exp: U32,+sticky: Bool,+base: Nat,+limit: Nat,w: F.W4,
    word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(2097152) == limit : Nat},power: {L.pow2(U32.to_nat(21)) == limit : Nat},
    top: High(limit,w),room: N.lt(limit,base)) -> Rounded(sign,exp,sticky,base,limit,w):
  match w:
    case F.W4{a,b,c,d}: nearest_at(sign,exp,sticky,base,limit,a,b,c,d,word,cut,power,top,room)

def round_from_rank(+sign: U32,+exp: U32,+sticky: Bool,+base: Nat,+limit: Nat,+w: F.W4,
    word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(2097152) == limit : Nat},power: {L.pow2(U32.to_nat(21)) == limit : Nat},
    bound: N.lt(W.rank(w,base),Nat.mul(limit,Nat.mul(Nat.mul(base,base),base))),room: N.lt(limit,base)) ->
    Rounded(sign,exp,sticky,base,limit,w):
  nearest(sign,exp,sticky,base,limit,w,word,cut,power,from_rank(base,limit,w,bound),room)

def scale_strict(+a: Nat,+b: Nat,+k: Nat,pos: N.lt(0n,k),lt: N.lt(a,b)) -> N.lt(Nat.mul(a,k),Nat.mul(b,k)):
  %N.add_zero(Nat.mul(a,k)) : N.lt(_,Nat.mul(b,k))
  Rem.rem_lt(k,a,0n,b,lt,pos)

def scaled_product(+a: Nat,+b: Nat,+c: Nat) ->
    {Nat.mul(Nat.mul(a,b),c) == Nat.mul(Nat.mul(c,a),b) : Nat}:
  %N.mul_comm(c,Nat.mul(a,b)) : {_ == Nat.mul(Nat.mul(c,a),b) : Nat}
  Equal.sym(Nat,Nat.mul(Nat.mul(c,a),b),Nat.mul(c,Nat.mul(a,b)),N.mul_assoc(c,a,b))

def bound_scaled(+input: Nat,+cap: Nat,+width: Nat,+n: Nat,+radix2: Nat,+lim: Nat,
    range: N.lt(input,Nat.mul(L.pow2(width),radix2)),budget: N.le(Nat.add(n,width),cap),limit: {L.pow2(cap) == lim : Nat}) ->
    N.lt(Nat.mul(input,L.pow2(n)),Nat.mul(lim,radix2)):
  +p = L.pow2(n)
  +q = L.pow2(width)
  +before = Nat.mul(Nat.mul(q,radix2),p)
  +after = Nat.mul(lim,radix2)
  +below = scale_strict(input,Nat.mul(q,radix2),p,Field.pow2_pos(n),range)
  +le : N.le(before,after) =
    (%Equal.sym(Nat,before,Nat.mul(Nat.mul(p,q),radix2),scaled_product(q,radix2,p)) : N.le(_,after)
     %Field.pow2_add(n,width) : N.le(Nat.mul(_,radix2),after)
     %limit : N.le(Nat.mul(L.pow2(Nat.add(n,width)),radix2),Nat.mul(_,radix2))
     N.mul_le_mul_right(L.pow2(Nat.add(n,width)),L.pow2(cap),radix2,
       Shift.power_le(Nat.is_lt(Nat.add(n,width),cap),Nat.add(n,width),cap,{==},budget)))
  N.lt_of_lt_of_le(Nat.mul(input,p),before,after,below,le)

def bound_aligned(+w: F.W4,+base: Nat,+limit: Nat,+k: U32,+width: Nat,+cap: Nat,
    span: N.le(Nat.add(U32.to_nat(k),width),cap),input: N.lt(W.rank(w,base),Nat.mul(L.pow2(width),Nat.mul(base,base))),
    rank: {W.rank(F.W4.shl(w,k),base) == Nat.mul(W.rank(w,base),L.pow2(U32.to_nat(k))) : Nat},
    power: {L.pow2(cap) == Nat.mul(limit,base) : Nat}) ->
    N.lt(W.rank(F.W4.shl(w,k),base),Nat.mul(limit,Nat.mul(Nat.mul(base,base),base))):
  +r = W.rank(w,base)
  +p = Nat.mul(base,base)
  +n = U32.to_nat(k)
  +x = W.rank(F.W4.shl(w,k),base)
  +scale = Nat.mul(limit,base)
  +end = Nat.mul(limit,Nat.mul(p,base))
  +last = Equal.trans(Nat,Nat.mul(scale,p),Nat.mul(limit,Nat.mul(base,p)),end,N.mul_assoc(limit,base,p),
    Equal.cong(Nat,Nat,u => Nat.mul(limit,u),Nat.mul(base,p),Nat.mul(p,base),N.mul_comm(base,p)))
  %Equal.sym(Nat,x,Nat.mul(r,L.pow2(n)),rank) : N.lt(_,end)
  %last : N.lt(Nat.mul(r,L.pow2(n)),_)
  bound_scaled(r,cap,width,n,p,scale,input,span,power)

type Normalized<-base: Nat,-limit: Nat,-source: F.F64,-sign: U32,-w: F.W4,-sticky: Bool,-original: U32> is Type:
  Normalized{exp: U32,shift: U32,
    exponent_fit: Exp.Fits(original,shift,exp),
    step: {source == F.round.go(sign,exp,F.W4.shl(w,shift),sticky) : F.F64},
    exact: Rounded(sign,exp,sticky,base,limit,F.W4.shl(w,shift))}

def product_power(+n: Nat,+m: Nat,+x: Nat,+y: Nat,px: {L.pow2(n) == x : Nat},py: {L.pow2(m) == y : Nat}) ->
    {L.pow2(Nat.add(n,m)) == Nat.mul(x,y) : Nat}:
  %px : {L.pow2(Nat.add(n,m)) == Nat.mul(_,y) : Nat}
  %py : {L.pow2(Nat.add(n,m)) == Nat.mul(L.pow2(n),_) : Nat}
  Field.pow2_add(n,m)

def from_route(+base: Nat,+limit: Nat,+source: F.F64,+sign: U32,+w: F.W4,+sticky: Bool,+original: U32,
    +word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(2097152) == limit : Nat},+power: {L.pow2(U32.to_nat(21)) == limit : Nat},
    room: N.lt(limit,base),route: Route.Aligned<base,source,sign,w,sticky,original>) ->
    Normalized<base,limit,source,sign,w,sticky,original>:
  Route.Aligned{+exp,+k,count,width,input,span,exp_fit,rank,step} = route
  Normalized{exp,k,exp_fit,step,round_from_rank(sign,exp,sticky,base,limit,F.W4.shl(w,k),word,cut,power,
    bound_aligned(w,base,limit,k,width,Nat.add(U32.to_nat(21),32n),span,input,rank,
      product_power(U32.to_nat(21),32n,limit,base,power,word)),room)}

def cut_at(+from: Nat,+to: Nat,eq: {from == to : Nat},cut: {U32.to_nat(2097152) == L.pow2(from) : Nat}) ->
    {U32.to_nat(2097152) == L.pow2(to) : Nat}:
  %eq : {U32.to_nat(2097152) == L.pow2(_) : Nat}
  cut

def radix_room(+lo: Nat,+hi: Nat,+base: Nat,word: {L.pow2(hi) == base : Nat},less: N.lt(lo,hi)) ->
    N.lt(L.pow2(lo),base):
  %word : N.lt(L.pow2(lo),_)
  Field.pow2_lt(lo,hi,less)

def reader_under(+base: Nat,+sign: U32,+exp: U32,+w: F.W4,+sticky: Bool,+word: {L.pow2(32n) == base : Nat},
    head: Q.Top<w>,high: {U32.is_lt(exp,4097) == False{} : Bool}) ->
    Normalized<base,L.pow2(U32.to_nat(21)),F.under(sign,exp,w,sticky),sign,w,sticky,exp>:
  from_route(base,L.pow2(U32.to_nat(21)),F.under(sign,exp,w,sticky),sign,w,sticky,exp,word,
    cut_at(21n,U32.to_nat(21),{==},Constants.upper_word_pow()),{==},radix_room(U32.to_nat(21),32n,base,word,{==}),
    Route.reader_under(base,sign,exp,w,sticky,word,head,high))
