import Base
import ./f64.bend as F
import ./decimal-fast-width-proof.bend as Width
import ./decimal-fast-short-index-proof.bend as Short
import ./decimal-render-cursor-proof.bend as Cursor
import ./decimal-printer-band-proof.bend as Index
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-estimate-word-proof.bend as Word
import ./decimal-nearest-proof.bend as W
import ./decimal-cache-product-interval-proof.bend as Cell
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def input(+be: U32,+f: F.W2) -> U32: U32.add(be,Width.bits(f))
def key(+be: U32,+f: F.W2) -> U32: Word.estimate(78913,input(be,f))
def index(+be: U32,+f: F.W2) -> U32: U32.sub(768,key(be,f))

type Selected<-cap: Nat,-be: U32,-f: F.W2> is Data:
  Selected{width: Nat,rank: {U32.to_nat(Width.bits(f)) == width : Nat},limit: N.le(width,53n),
    mantissa: N.lt(W.rank(cap,f),L.pow2(width)),x_rank: {U32.to_nat(input(be,f)) == Nat.add(U32.to_nat(be),width) : Nat},
    x_fit: N.le(U32.to_nat(input(be,f)),2099n),key_rank: {Nat.add(U32.to_nat(index(be,f)),U32.to_nat(key(be,f))) == 768n : Nat},
    i_min: N.le(58n,U32.to_nat(index(be,f))),i_max: N.le(U32.to_nat(index(be,f)),698n)}

def balanced(+cap: Nat,+be: U32,+f: F.W2,+w: Nat,+wr: {U32.to_nat(Width.bits(f)) == w : Nat},+w_fit: N.le(w,53n),
    top: N.lt(W.rank(cap,f),L.pow2(w)),+rank: {U32.to_nat(input(be,f)) == Nat.add(U32.to_nat(be),w) : Nat},
    fit: N.le(Nat.add(U32.to_nat(be),w),2099n),+key_fit: N.le(U32.to_nat(key(be,f)),710n),
    span: N.le(58n,U32.to_nat(index(be,f))) & N.le(U32.to_nat(index(be,f)),698n)) -> Selected<cap,be,f>:
  (lo,hi) = span
  +x = U32.to_nat(input(be,f))
  +k = U32.to_nat(key(be,f))
  Selected{w,wr,w_fit,top,rank,Cell.le_left_at(x,Nat.add(U32.to_nat(be),w),2099n,rank,fit),
    Offset.difference(768,key(be,f),N.le_trans(k,710n,768n,key_fit,{==})),lo,hi}

def with_key(+cap: Nat,+be: U32,+f: F.W2,+w: Nat,wr: {U32.to_nat(Width.bits(f)) == w : Nat},w_fit: N.le(w,53n),
    top: N.lt(W.rank(cap,f),L.pow2(w)),rank: {U32.to_nat(input(be,f)) == Nat.add(U32.to_nat(be),w) : Nat},
    fit: N.le(Nat.add(U32.to_nat(be),w),2099n),k_fit: N.le(70n,U32.to_nat(key(be,f))) & N.le(U32.to_nat(key(be,f)),710n)) -> Selected<cap,be,f>:
  (lo,+hi) = k_fit
  balanced(cap,be,f,w,wr,w_fit,top,rank,fit,hi,Short.initial_at(key(be,f),lo,hi))

def at(+cap: Nat,+be: U32,+f: F.W2,+word: {L.pow2(32n) == cap : Nat},+be_fit: N.le(U32.to_nat(be),2046n),width: Width.Width<cap,f>) -> Selected<cap,be,f>:
  Width.Width{+floor,+rank,+fit,_,high} = width
  +b : Nat = 1n+floor
  +e = U32.to_nat(be)
  +w = Width.bits(f)
  +range = Index.x_fit(e,b,be_fit,fit)
  +bits = Cell.le_left_at(U32.to_nat(w),b,53n,rank,fit)
  with_key(cap,be,f,b,rank,fit,high,Word.add_rank(be,w,b,cap,word,rank,Index.word_fit(Nat.add(e,b),cap,word,range)),range,
    Cursor.initial(be,w,cap,word,be_fit,bits))
