import Base
import ./f64.bend as F
import ./decimal-under-proof.bend as Under
import ./decimal-reader-residue-proof.bend as Residue
import ./decimal-large-shift-proof.bend as Large
import ./decimal-reader-under-ratio-proof.bend as Ratio
import ./decimal-reader-round-cell-proof.bend as Replay
import ./decimal-reader-word-band-proof.bend as Band
import ./decimal-quotient-word-proof.bend as W
import ./div-quotient-band-proof.bend as Bounds
import ./round-forward-ledger-proof.bend as Ledger
import ./round-forward-under-proof.bend as Floor
import ./decimal-cache-product-interval-proof.bend as Order
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def preserve(+e: Nat,+k: Nat,+floor: Nat,+n: Nat,+d: Nat,+C: Nat,+D: Nat,+bias: Nat,
    align: {Nat.add(e,k) == floor : Nat},cross: Ledger.Exact(n,d,e,C,D,bias)) ->
    Ledger.Exact(n,Nat.mul(L.pow2(k),d),floor,C,D,bias):
  Ratio.preserve(e,k,floor,n,d,C,D,bias,align,cross)

def before(+d: Nat,+r: Nat,+x: Nat,+lim: Nat,fit: N.lt(r,d),hi: N.lt(x,lim)) -> N.lt(Nat.add(Nat.mul(x,d),r),Nat.mul(lim,d)):
  +n = Nat.add(Nat.mul(x,d),r)
  +next = Nat.mul(1n+x,d)
  N.lt_of_lt_of_le(n,next,Nat.mul(lim,d),Bounds.before(x,r,d,n,{==},fit),N.mul_le_mul_right(1n+x,lim,d,N.succ_le_of_lt(x,lim,hi)))

def grow(+n: Nat,+d: Nat,+lim: Nat,+f: Nat,floor: N.le(1n,f),bound: N.lt(n,Nat.mul(lim,d))) -> N.lt(n,Nat.mul(lim,Nat.mul(f,d))):
  +p = Nat.mul(f,d)
  +one = Nat.mul(1n,d)
  +low = Order.le_left_at(d,one,p,Equal.sym(Nat,one,d,N.one_mul(d)),N.mul_le_mul_right(1n,f,d,floor))
  N.lt_of_lt_of_le(n,Nat.mul(lim,d),Nat.mul(lim,p),bound,N.mul_le_mul_left(d,p,lim,low))

def finish(+base: Nat,+lim: Nat,+s: U32,+source: F.F64,+q: F.W4,+sticky: Bool,+lost: Bool,+x: Nat,+d: Nat,+r: Nat,+f: Nat,+C: Nat,+D: Nat,+bias: Nat,
    +word: {L.pow2(32n) == base : Nat},square: {L.pow2(64n) == Nat.mul(base,base) : Nat},cube: {L.pow2(96n) == Nat.mul(Nat.mul(base,base),base) : Nat},
    cap: {L.pow2(117n) == lim : Nat},bp: N.lt(0n,base),min_room: N.lt(1n+U32.to_nat(4097),base),
    dp: N.lt(0n,d),fp: N.lt(0n,f),lo: N.le(1n,f),bound: N.lt(Nat.add(Nat.mul(x,d),r),Nat.mul(lim,d)),
    proof: Ledger.Exact(Nat.add(Nat.mul(x,d),r),Nat.mul(f,d),U32.to_nat(4097),C,D,bias),
    step: {source == F.norm.go(F.Norm{s,4097,q,Bool.or(sticky,lost)}) : F.F64},residue: Residue.Shift<W.rank(q,base),x,f,d,r,sticky,lost>) ->
    Ledger.Normalized<base,lim,s,source,C,D,bias>:
  Residue.Shift{+rem,+balance,fit,loss} = residue
  +n = Nat.add(Nat.mul(x,d),r)
  +den = Nat.mul(f,d)
  +hi = Bounds.upper(W.rank(q,base),rem,den,n,lim,balance,grow(n,d,lim,f,lo,bound))
  Floor.at_band(base,lim,s,source,q,Bool.or(sticky,lost),n,den,rem,C,D,bias,cap,bp,Large.product_positive(f,d,fp,dp),fit,loss,hi,
    proof,balance,min_room,step,Band.exact(base,q,word,square,cube))

def from_ranks(+base: Nat,+lim: Nat,+s: U32,+source: F.F64,+e: Nat,+k: Nat,+q: F.W4,+x: Nat,
    +sticky: Bool,+lost: Bool,+j: Nat,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    word: {L.pow2(32n) == base : Nat},square: {L.pow2(64n) == Nat.mul(base,base) : Nat},cube: {L.pow2(96n) == Nat.mul(Nat.mul(base,base),base) : Nat},
    cap: {L.pow2(117n) == lim : Nat},bp: N.lt(0n,base),+dp: N.lt(0n,d),+fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    align: {Nat.add(e,k) == U32.to_nat(4097) : Nat},min_room: N.lt(1n+U32.to_nat(4097),base),hi: N.lt(x,lim),
    cross: Ledger.Exact(Nat.add(Nat.mul(x,d),r),d,e,C,D,bias),
    split: {Nat.add(Nat.mul(W.rank(q,base),L.pow2(k)),j) == x : Nat},j_fit: N.lt(j,L.pow2(k)),j_loss: {lost == Nat.is_lt(0n,j) : Bool},
    step: {source == F.norm.go(F.Norm{s,4097,q,Bool.or(sticky,lost)}) : F.F64}) -> Ledger.Normalized<base,lim,s,source,C,D,bias>:
  +span = L.pow2(k)
  +n = Nat.add(Nat.mul(x,d),r)
  +fp = Field.pow2_pos(k)
  finish(base,lim,s,source,q,sticky,lost,x,d,r,span,C,D,bias,word,square,cube,cap,bp,min_room,dp,fp,N.succ_le_of_lt(0n,span,fp),
    before(d,r,x,lim,fit,hi),preserve(e,k,U32.to_nat(4097),n,d,C,D,bias,align,cross),step,
    Residue.shifted(W.rank(q,base),x,span,d,r,j,sticky,lost,split,j_fit,fit,dp,j_loss,loss))

def from_shift(+base: Nat,+lim: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    word: {L.pow2(32n) == base : Nat},square: {L.pow2(64n) == Nat.mul(base,base) : Nat},cube: {L.pow2(96n) == Nat.mul(Nat.mul(base,base),base) : Nat},
    cap: {L.pow2(117n) == lim : Nat},bp: N.lt(0n,base),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    align: {Nat.add(U32.to_nat(e),U32.to_nat(U32.sub(4097,e))) == U32.to_nat(4097) : Nat},
    min_room: N.lt(1n+U32.to_nat(4097),base),hi: N.lt(W.rank(w,base),lim),
    cross: Ledger.Exact(Replay.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),shift: Under.Shifted<base,s,e,w,sticky>) ->
    Ledger.Normalized<base,lim,s,F.under(s,e,w,sticky),C,D,bias>:
  Under.Shifted{q,lost,j,split,j_fit,j_loss,step} = shift
  from_ranks(base,lim,s,F.under(s,e,w,sticky),U32.to_nat(e),U32.to_nat(U32.sub(4097,e)),q,W.rank(w,base),sticky,lost,j,d,r,C,D,bias,
    word,square,cube,cap,bp,dp,fit,loss,align,min_room,hi,cross,split,j_fit,j_loss,step)

def exact(+base: Nat,+lim: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    +word: {L.pow2(32n) == base : Nat},square: {L.pow2(64n) == Nat.mul(base,base) : Nat},cube: {L.pow2(96n) == Nat.mul(Nat.mul(base,base),base) : Nat},
    cap: {L.pow2(117n) == lim : Nat},+bp: N.lt(0n,base),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    +test: {U32.is_lt(e,4097) == True{} : Bool},min_room: N.lt(1n+U32.to_nat(4097),base),hi: N.lt(W.rank(w,base),lim),
    cross: Ledger.Exact(Replay.source(base,w,d,r),d,U32.to_nat(e),C,D,bias)) ->
    Ledger.Normalized<base,lim,s,F.under(s,e,w,sticky),C,D,bias>:
  +x = U32.to_nat(e)
  +f = U32.to_nat(4097)
  +lt : N.lt(x,f) = (%L.u32_is_lt_nat(e,4097) : {_ == True{} : Bool}; test)
  +align = L.u32_sub_prefix(4097,e,f,N.le_of_lt(x,f,lt),{==})
  from_shift(base,lim,s,e,w,sticky,d,r,C,D,bias,word,square,cube,cap,bp,dp,fit,loss,align,min_room,hi,cross,
    Under.shifted(base,s,e,w,sticky,test,word,bp))
