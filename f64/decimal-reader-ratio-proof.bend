import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-sub-proof.bend as Sub
import ./decimal-scale-proof.bend as Scale
import ./decimal-quotient-word-proof.bend as Word
import ./decimal-restoring-proof.bend as Restore
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def room_power(+half: Nat,+width: Nat) ->
    {Word.room(L.pow2(half),L.pow2(width)) == L.pow2(Nat.add(Nat.add(Nat.add(half,width),width),width)) : Nat}:
  +w = L.pow2(width)
  +a = Nat.add(half,width)
  +b = Nat.add(a,width)
  +c = Nat.add(b,width)
  %Field.pow2_add(half,width) : {Nat.mul(Nat.mul(_,w),w) == L.pow2(c) : Nat}
  %Field.pow2_add(a,width) : {Nat.mul(_,w) == L.pow2(c) : Nat}
  Equal.sym(Nat,L.pow2(c),Nat.mul(L.pow2(b),w),Field.pow2_add(b,width))

def bounded_room(+steps: Nat,+w: Nat,+h: Nat,+wb: Nat,+half: Nat,word: {L.pow2(w) == wb : Nat},half_word: {L.pow2(h) == half : Nat},
    fit: N.lt(steps,Nat.add(Nat.add(Nat.add(h,w),w),w))) -> N.le(L.pow2(steps),Word.room(half,wb)):
  +max = Nat.add(Nat.add(Nat.add(h,w),w),w)
  %word : N.le(L.pow2(steps),Word.room(half,_))
  %half_word : N.le(L.pow2(steps),Word.room(_,L.pow2(w)))
  %Equal.sym(Nat,Word.room(L.pow2(h),L.pow2(w)),L.pow2(max),room_power(h,w)) : N.le(L.pow2(steps),_)
  N.le_of_lt(L.pow2(steps),L.pow2(max),Field.pow2_lt(steps,max,fit))

def reader_room(+wb: Nat,+half: Nat,word: {L.pow2(32n) == wb : Nat},half_word: {L.pow2(31n) == half : Nat}) ->
    N.le(L.pow2(68n),Word.room(half,wb)):
  bounded_room(68n,32n,31n,wb,half,word,half_word,{==})

def zero_rank(+wb: Nat) -> {Word.rank(F.W4{0,0,0,0},wb) == 0n : Nat}:
  +z : {Word.push(wb,0n,0n) == 0n : Nat} = N.zero_mul(wb)
  %Equal.sym(Nat,Word.push(wb,0n,0n),0n,z) : {Word.push(wb,Word.push(wb,_,0n),0n) == 0n : Nat}
  %Equal.sym(Nat,Word.push(wb,0n,0n),0n,z) : {Word.push(wb,_,0n) == 0n : Nat}
  z

def zero_state(+base: Nat,+wb: Nat,+v: List<&2,U32>,+u: List<&2,U32>) ->
    {Restore.State(base,wb,v,u,F.W4{0,0,0,0}) == Big.value(base,u) : Nat}:
  +d = Nat.double(Big.value(base,v))
  %Equal.sym(Nat,Word.rank(F.W4{0,0,0,0},wb),0n,zero_rank(wb)) : {Nat.add(Nat.mul(_,d),Big.value(base,u)) == Big.value(base,u) : Nat}
  %Equal.sym(Nat,Nat.mul(0n,d),0n,N.zero_mul(d)) : {Nat.add(_,Big.value(base,u)) == Big.value(base,u) : Nat}
  {==}

def initial(+f: Nat,+v: List<&2,U32>,+u: List<&2,U32>,+base: Nat,+wb: Nat,+half: Nat,radix: Sub.Radix<base,wb>,
    width: {L.pow2(32n) == wb : Nat},half_word: {L.pow2(31n) == half : Nat},room: N.le(L.pow2(f),Word.room(half,wb)),
    u_fit: N.lt(Big.value(base,u),Nat.double(Big.value(base,v))),cu: Canon.canonical(u,base),cv: Canon.canonical(v,base)) ->
    Restore.Restored(wb,Nat.mul(L.pow2(f),Big.value(base,u)),Nat.double(Big.value(base,v)),F.Div.go(f,v,u,F.W4{0,0,0,0})):
  +q : F.W4 = F.W4{0,0,0,0}
  +w = Restore.State(base,wb,v,u,q)
  +zt : N.lt(Word.rank(q,wb),L.pow2(0n)) = (%Equal.sym(Nat,Word.rank(q,wb),0n,zero_rank(wb)) : N.lt(_,L.pow2(0n)); {==})
  Restore.retarget(wb,Nat.mul(L.pow2(f),w),Nat.mul(L.pow2(f),Big.value(base,u)),Nat.double(Big.value(base,v)),F.Div.go(f,v,u,q),
    Equal.cong(Nat,Nat,n => Nat.mul(L.pow2(f),n),w,Big.value(base,u),zero_state(base,wb,v,u)),
    Restore.restoring(f,0n,v,u,q,base,wb,wb,half,radix,width,half_word,zt,room,u_fit,cu,cv))

def raw_ratio(+v: List<&2,U32>,+u: List<&2,U32>,+base: Nat,+wb: Nat,+half: Nat,radix: Sub.Radix<base,wb>,
    +width: {L.pow2(32n) == wb : Nat},+half_word: {L.pow2(31n) == half : Nat},
    u_fit: N.lt(Big.value(base,u),Nat.double(Big.value(base,v))),cu: Canon.canonical(u,base),cv: Canon.canonical(v,base)) ->
    Restore.Restored(wb,Nat.mul(L.pow2(68n),Big.value(base,u)),Nat.double(Big.value(base,v)),F.Div.go(68n,v,u,F.W4{0,0,0,0})):
  initial(68n,v,u,base,wb,half,radix,width,half_word,reader_room(wb,half,width,half_word),u_fit,cu,cv)

def scaled_denominator(+v: Nat,+d: Nat,+f: Nat,e: {v == Nat.mul(d,L.pow2(f)) : Nat}) ->
    {Nat.double(v) == Nat.mul(d,L.pow2(1n+f)) : Nat}:
  +p = L.pow2(f)
  Equal.trans(Nat,Nat.double(v),Nat.double(Nat.mul(d,p)),Nat.mul(d,Nat.double(p)),
    Equal.cong(Nat,Nat,Nat.double,v,Nat.mul(d,p),e),N.mul_double_sym(d,p))

def quotient_ready(+d: List<&2,U32>,+u: List<&2,U32>,+base: Nat,+wb: Nat,+half: Nat,radix: Sub.Radix<base,wb>,
    width: {L.pow2(32n) == wb : Nat},half_word: {L.pow2(31n) == half : Nat},
    u_fit: N.lt(Big.value(base,u),Nat.mul(Big.value(base,d),L.pow2(68n))),
    +shifted: {Big.value(base,F.Big.shl(d,67)) == Nat.mul(Big.value(base,d),L.pow2(67n)) : Nat},
    cu: Canon.canonical(u,base),cv: Canon.canonical(F.Big.shl(d,67),base)) ->
    Restore.Restored(wb,Nat.mul(L.pow2(68n),Big.value(base,u)),Nat.mul(Big.value(base,d),L.pow2(68n)),
      F.Div.go(68n,F.Big.shl(d,67),u,F.W4{0,0,0,0})):
  +v = F.Big.shl(d,67)
  +den = Nat.mul(Big.value(base,d),L.pow2(68n))
  -r = F.Div.go(68n,v,u,F.W4{0,0,0,0})
  +n = Nat.mul(L.pow2(68n),Big.value(base,u))
  +eq = scaled_denominator(Big.value(base,v),Big.value(base,d),67n,shifted)
  %eq : Restore.Restored(wb,n,_,r)
  raw_ratio(v,u,base,wb,half,radix,width,half_word,
    (%Equal.sym(Nat,Nat.double(Big.value(base,v)),den,eq) : N.lt(Big.value(base,u),_); u_fit),cu,cv)

def shift_value(+d: List<&2,U32>,+base: Nat,+k: U32,+f: Nat,as_nat: {U32.to_nat(k) == f : Nat},
    shifted: {Big.value(base,F.Big.shl(d,k)) == Nat.mul(Big.value(base,d),L.pow2(U32.to_nat(k))) : Nat} & Big.limbs(F.Big.shl(d,k),base)) ->
    {Big.value(base,F.Big.shl(d,k)) == Nat.mul(Big.value(base,d),L.pow2(f)) : Nat}:
  (exact,unused) = shifted
  %as_nat : {Big.value(base,F.Big.shl(d,k)) == Nat.mul(Big.value(base,d),L.pow2(_)) : Nat}
  exact

def denominator(+d: List<&2,U32>,+u: List<&2,U32>,+base: Nat,+wb: Nat,+half: Nat,+radix: Sub.Radix<base,wb>,
    +width: {L.pow2(32n) == wb : Nat},half_word: {L.pow2(31n) == half : Nat},
    +base_width: {L.pow2(16n) == base : Nat},+square: {wb == Nat.mul(base,base) : Nat},
    +pos: N.lt(0n,base),u_fit: N.lt(Big.value(base,u),Nat.mul(Big.value(base,d),L.pow2(68n))),
    cu: Canon.canonical(u,base),cd: Canon.canonical(d,base),dl: Big.limbs(d,base)) ->
    Restore.Restored(wb,Nat.mul(L.pow2(68n),Big.value(base,u)),Nat.mul(Big.value(base,d),L.pow2(68n)),
      F.Div.go(68n,F.Big.shl(d,67),u,F.W4{0,0,0,0})):
  quotient_ready(d,u,base,wb,half,radix,width,half_word,u_fit,
    shift_value(d,base,67,67n,{==},Big.shl(d,67,base,wb,base_width,width,square,pos,dl)),
    cu,Scale.shl(d,67,base,wb,base_width,width,square,pos,cd))
