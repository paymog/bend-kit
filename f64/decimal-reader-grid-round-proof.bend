import Base
import ./f64.bend as F
import ./decimal-reader-right-midpoint-proof.bend as Mid
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-reader-grid-index-proof.bend as Index
import ./decimal-reader-binade-proof.bend as Band
import ./decimal-reader-normalized-proof.bend as Normal
import ./decimal-reader-right-proof.bend as Right
import ./decimal-retained-proof.bend as Round
import ./decimal-norm-exponent-proof.bend as Exp
import ./decimal-quotient-word-proof.bend as Word
import ./round-increment-proof.bend as Inc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cell(+base: Nat,+e: U32,+out: U32,+target: F.W2,+n: Nat,+d: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+be: Nat,+k: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},
    index: {U32.to_nat(out) == Nat.add(4096n,be) : Nat},stride: {Nat.add(k,U32.to_nat(e)) == Nat.add(64n,U32.to_nat(out)) : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    proof: Mid.NormalCell(Grid.even(base,target),Inc.decode(base,target),C,D,a,q)) -> Grid.cell_at(base,target,n,Band.edge(d,k)):
  +x = U32.to_nat(e)
  Mid.with_rank(base,Inc.decode(base,target),C,D,a,q,5235n,x,k,n,d,target,{==},dp,Dp,ratio,
    Mid.scale_eq(a,q,x,k,be,U32.to_nat(out),center,index,stride),proof)

def right_expected(+base: Nat,+lim: Nat,+s: U32,+e: U32,+out: U32,+k: U32,+w: F.W4,+target: F.W2,+n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+be: Nat,+goal: F.F64,
    word: {L.pow2(32n) == base : Nat},square: {L.pow2(64n) == Nat.mul(base,base) : Nat},dp: N.lt(0n,d),Dp: N.lt(0n,D),
    room: N.lt(Nat.add(U32.to_nat(e),U32.to_nat(k)),base),center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},
    index: {U32.to_nat(out) == Nat.add(4096n,be) : Nat},step: {U32.add(e,k) == out : U32},
    balance: {Nat.add(Nat.mul(Word.rank(w,base),d),r) == n : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    inside: Mid.NormalCell(Grid.even(base,target),Inc.decode(base,target),C,D,a,q),
    emit: {Grid.packed(base,lim,s,out,target) == goal : F.F64}) -> Right.Expected<base,lim,s,out,L.pow2(U32.to_nat(k)),Word.rank(w,base),d,r,goal>:
  +g = Nat.add(64n,U32.to_nat(k))
  +stride : {Nat.add(g,U32.to_nat(e)) == Nat.add(64n,U32.to_nat(out)) : Nat} = (
    %step : {Nat.add(g,U32.to_nat(e)) == Nat.add(64n,U32.to_nat(_)) : Nat}; Index.right(e,k,base,word,room))
  Grid.right(base,lim,s,out,U32.to_nat(k),Word.rank(w,base),d,r,goal,n,target,square,balance,
    cell(base,e,out,target,n,d,C,D,a,q,be,g,dp,Dp,center,index,stride,ratio,inside),emit)

def left(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+out: U32,+k: U32,+w: F.W4,+sticky: Bool,+target: F.W2,
    +n: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+be: Nat,+goal: F.F64,
    constants: Normal.Constants<base,half,lim>,+dp: N.lt(0n,d),Dp: N.lt(0n,D),+count: N.le(U32.to_nat(k),63n),
    fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},native: Exp.Fits(e,k,out),
    shift: {Word.rank(F.W4.shl(w,k),base) == Nat.mul(Word.rank(w,base),L.pow2(U32.to_nat(k))) : Nat},
    rounded: Round.Rounded(s,out,sticky,base,lim,F.W4.shl(w,k)),
    center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},index: {U32.to_nat(out) == Nat.add(4096n,be) : Nat},
    balance: {Nat.add(Nat.mul(Word.rank(w,base),d),r) == n : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    inside: Mid.NormalCell(Grid.even(base,target),Inc.decode(base,target),C,D,a,q),
    emit: {Grid.packed(base,lim,s,out,target) == goal : F.F64}) -> {F.round.go(s,out,F.W4.shl(w,k),sticky) == goal : F.F64}:
  +p : Nat = 1n+Normal.remaining(k)
  Normal.rank_of(base,half,lim,s,out,k,w,sticky,d,r,goal,constants,count,dp,fit,loss,shift,rounded,
    Grid.left(base,lim,s,out,k,Word.rank(w,base),d,r,goal,n,target,balance,
      cell(base,e,out,target,n,d,C,D,a,q,be,p,dp,Dp,center,index,Index.left(e,k,out,count,native),ratio,inside),emit))
