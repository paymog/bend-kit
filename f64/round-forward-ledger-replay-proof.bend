import Base
import ./f64.bend as F
import ./decimal-retained-proof.bend as Retained
import ./decimal-quotient-word-proof.bend as W
import ./decimal-reader-round-cell-proof.bend as Replay
import ./round-forward-replay-proof.bend as Choose
import ./decimal-fast-floor-proof.bend as Strict
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def join(+base: Nat,+half: Nat,+limit: Nat,+s: U32,+e: U32,w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,
    word: {L.pow2(32n) == base : Nat},radix: {Nat.double(half) == base : Nat},half_word: Replay.Half<half>,
    bp: N.lt(0n,base),hp: N.lt(0n,half),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    steps: Retained.Rounded(s,e,sticky,base,limit,w)) -> Choose.Chosen<base,limit,s,e,w,sticky,d,r>:
  match w:
    case F.W4{a,b,c,l}: Choose.at(base,half,limit,s,e,a,b,c,l,sticky,d,r,word,radix,half_word,bp,hp,dp,fit,loss,steps)

def exact(+base: Nat,+half: Nat,+limit: Nat,+cap: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,
    +word: {L.pow2(32n) == base : Nat},radix: {Nat.double(half) == base : Nat},half_word: Replay.Half<half>,
    cut: {U32.to_nat(2097152) == limit : Nat},power: {L.pow2(U32.to_nat(21)) == limit : Nat},
    upper: {cap == Nat.mul(limit,Nat.mul(Nat.mul(base,base),base)) : Nat},room: N.lt(limit,base),bound: N.lt(W.rank(w,base),cap),
    bp: N.lt(0n,base),hp: N.lt(0n,half),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool}) ->
    Choose.Chosen<base,limit,s,e,w,sticky,d,r>:
  +ceiling = Nat.mul(limit,Nat.mul(Nat.mul(base,base),base))
  join(base,half,limit,s,e,w,sticky,d,r,word,radix,half_word,bp,hp,dp,fit,loss,
    Retained.round_from_rank(s,e,sticky,base,limit,w,word,cut,power,Strict.lt_right_at(W.rank(w,base),cap,ceiling,upper,bound),room))
