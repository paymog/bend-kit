import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./encode-value-proof.bend as Word
import ./encode-lanes-proof.bend as E
import ./encode-image-proof.bend as I
import ./feed-proof.bend as F
import ./feed-view-proof.bend as V
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def header(+n: U32) -> String: E.m32(U32.add(n,4))
def tagged(+tag: U32,+n: U32,+s: String) -> String: Word.one(tag) ++ (header(n) ++ s)
def packet(+n: U32,+s: String) -> String: header(n) ++ s

def plus_width(+prefix: Nat,+s: Nat,+extra: Nat) -> {Nat.add(Nat.add(prefix,s),extra) == Nat.add(s,Nat.add(prefix,extra)) : Nat}:
  %Equal.sym(Nat,Nat.add(prefix,s),Nat.add(s,prefix),N.add_comm(prefix,s)) : {Nat.add(_,extra) == Nat.add(s,Nat.add(prefix,extra)) : Nat}
  N.add_assoc(s,prefix,extra)

def small(+n: Nat,+want: Nat,+w: Nat,+lim: Nat,le: N.le(want,w),room: N.lt(Nat.add(n,w),lim)) -> N.lt(want,lim):
  N.lt_of_le_of_lt(want,Nat.add(n,w),lim,N.le_trans(want,w,Nat.add(n,w),le,N.le_add_left(w,n)),room)

def packet_image(+n: U32,+t: T.Tree<U32>,+lim: Nat,store: K.Store<n,t,lim>,+room: N.lt(Nat.add(U32.to_nat(n),7n),lim),cap: N.le(lim,L.pow2(32n))) ->
  I.Encoded<C.packet(K.bytes(n,t)),packet(n,F.octets(n,t)),lim>:
  +size = U32.add(n,4)
  +s = F.octets(n,t)
  +width : N.lt(Nat.add(String.length(packet(n,s)),3n),lim) = (
    %Equal.sym(Nat,String.length(s),U32.to_nat(n),V.size(n,t)) : N.lt(Nat.add(Nat.add(4n,_),3n),lim);
    %Equal.sym(Nat,Nat.add(Nat.add(4n,U32.to_nat(n)),3n),Nat.add(U32.to_nat(n),7n),plus_width(4n,U32.to_nat(n),3n)) : N.lt(_,lim);
    room)
  I.append(C.be32(size),K.bytes(n,t),header(n),s,lim,I.be32(size,lim,small(U32.to_nat(n),7n,7n,lim,{==},room),cap),I.pure(n,t,lim,store),width)

def frame_image(+tag: U32,+n: U32,+t: T.Tree<U32>,+lim: Nat,store: K.Store<n,t,lim>,+room: N.lt(Nat.add(U32.to_nat(n),8n),lim),+cap: N.le(lim,L.pow2(32n))) ->
  I.Encoded<C.frame(tag,K.bytes(n,t)),tagged(tag,n,F.octets(n,t)),lim>:
  +size = U32.add(n,4)
  +s = F.octets(n,t)
  +width : N.lt(Nat.add(String.length(tagged(tag,n,s)),3n),lim) = (
    %Equal.sym(Nat,String.length(s),U32.to_nat(n),V.size(n,t)) : N.lt(Nat.add(Nat.add(5n,_),3n),lim);
    %Equal.sym(Nat,Nat.add(Nat.add(5n,U32.to_nat(n)),3n),Nat.add(U32.to_nat(n),8n),plus_width(5n,U32.to_nat(n),3n)) : N.lt(_,lim);
    room)
  -tail : List<&1,B.Bytes> = [C.be32(size),K.bytes(n,t)]
  -pieces : List<&1,B.Bytes> = C.byte1(tag) <> tail
  I.concat(pieces,tagged(tag,n,s),lim,I.cons(C.byte1(tag),tail,Word.one(tag),packet(n,s),lim,I.byte(tag,lim,small(U32.to_nat(n),4n,8n,lim,{==},room),cap),
    I.cons(C.be32(size),[K.bytes(n,t)],header(n),s,lim,I.be32(size,lim,small(U32.to_nat(n),7n,8n,lim,{==},room),cap),
      I.singleton(K.bytes(n,t),s,lim,I.pure(n,t,lim,store)))),width,cap)
