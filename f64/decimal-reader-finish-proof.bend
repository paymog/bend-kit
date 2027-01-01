import Base
import ./f64.bend as F
import ./decimal-reader-round-cell-proof.bend as Cell
import ./decimal-retained-proof.bend as Normal
import ./decimal-nearest-proof.bend as Near
import ./round-increment-proof.bend as Inc
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def limb_bound(+base: Nat,+x: U32,word: {L.pow2(32n) == base : Nat}) -> N.lt(U32.to_nat(x),base):
  %word : N.lt(U32.to_nat(x),_)
  L.u32_to_nat_lt(x)

def pair_from(+a: U32,+b: U32,+c: U32,+d: U32,hi: {U32.to_nat(a) == U32.to_nat(c) : Nat},lo: {U32.to_nat(b) == U32.to_nat(d) : Nat}) ->
    {F.W2{a,b} == F.W2{c,d} : F.W2}:
  %L.u32_to_nat_inj(a,c,hi) : {F.W2{a,b} == F.W2{_,d} : F.W2}
  Equal.cong(U32,F.W2,x => F.W2{a,x},b,d,L.u32_to_nat_inj(b,d,lo))

def rank_inj(+base: Nat,x: F.W2,y: F.W2,+word: {L.pow2(32n) == base : Nat},+rank: {Inc.decode(base,x) == Inc.decode(base,y) : Nat}) -> {x == y : F.W2}:
  match x y:
    case F.W2{+a,+b} F.W2{+c,+d}:
      +v = Inc.decode(base,F.W2{c,d})
      +xp = limb_bound(base,b,word)
      +yp = limb_bound(base,d,word)
      +pos : N.lt(0n,base) = (%word : N.lt(0n,_); Field.pow2_pos(32n))
      +hi = Nat.div(v,base)
      +lo = Nat.mod(v,base)
      pair_from(a,b,c,d,
        Equal.trans(Nat,U32.to_nat(a),hi,U32.to_nat(c),L.div_unique(base,U32.to_nat(a),U32.to_nat(b),v,pos,xp,rank),
          Equal.sym(Nat,U32.to_nat(c),hi,L.div_unique(base,U32.to_nat(c),U32.to_nat(d),v,pos,yp,{==}))),
        Equal.trans(Nat,U32.to_nat(b),lo,U32.to_nat(d),L.mod_unique(U32.to_nat(a),U32.to_nat(b),v,base,xp,rank),
          Equal.sym(Nat,U32.to_nat(d),lo,L.mod_unique(U32.to_nat(c),U32.to_nat(d),v,base,yp,{==}))))

def packed(+base: Nat,+lim: Nat,+s: U32,+e: U32,+target: F.W2,+w: F.W4,+sticky: Bool,word: {L.pow2(32n) == base : Nat},
    selected: Cell.Resolved<base,lim,s,e,w,sticky,Inc.decode(base,target)>) ->
    {F.round.go(s,e,w,sticky) == Near.carry_of(s,e,target,Nat.is_lt(Inc.decode(base,target),Nat.mul(lim,base))) : F.F64}:
  Cell.Resolved{+whole,eq,done} = selected
  %rank_inj(base,whole,target,word,eq) : {F.round.go(s,e,w,sticky) == Near.carry_of(s,e,_,Nat.is_lt(Inc.decode(base,target),Nat.mul(lim,base))) : F.F64}
  done

def exact(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+target: F.W2,w: F.W4,+sticky: Bool,
    +den: Nat,+rem: Nat,+word: {L.pow2(32n) == base : Nat},+radix: {Nat.double(half) == base : Nat},
    half_word: Cell.Half<half>,half_pos: N.lt(0n,half),den_pos: N.lt(0n,den),fit: N.lt(rem,den),
    loss: {sticky == Nat.is_lt(0n,rem) : Bool},inside: Cell.Input(base,w,den,rem,Inc.decode(base,target)),
    rounded: Normal.Rounded(s,e,sticky,base,lim,w)) ->
    {F.round.go(s,e,w,sticky) == Near.carry_of(s,e,target,Nat.is_lt(Inc.decode(base,target),Nat.mul(lim,base))) : F.F64}:
  match w:
    case F.W4{+a,+b,+c,+d}:
      packed(base,lim,s,e,target,w,sticky,word,
        Cell.from_replay(base,half,lim,s,e,a,b,c,d,sticky,Inc.decode(base,target),den,rem,word,radix,half_word,half_pos,den_pos,fit,loss,inside,rounded))
