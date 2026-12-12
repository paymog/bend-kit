import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./encode-image-proof.bend as I
import ./encode-frame-proof.bend as Frame
import ./encode-lanes-proof.bend as E
import ./feed-proof.bend as F
import ./feed-view-proof.bend as View
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cstr(+n: U32,+t: T.Tree<U32>,+lim: Nat,store: K.Store<n,t,lim>,+room: N.lt(Nat.add(U32.to_nat(n),4n),lim),cap: N.le(lim,L.pow2(32n))) ->
  I.Encoded<C.cstr.enc(K.bytes(n,t)),F.octets(n,t) ++ C.nul(),lim>:
  +s = F.octets(n,t)
  +fit : N.lt(Nat.add(String.length(s ++ C.nul()),3n),lim) = (
    %Equal.sym(Nat,String.length(s ++ C.nul()),Nat.add(String.length(s),1n),P.length_append(s,C.nul())) : N.lt(Nat.add(_,3n),lim);
    %Equal.sym(Nat,String.length(s),U32.to_nat(n),View.size(n,t)) : N.lt(Nat.add(Nat.add(_,1n),3n),lim);
    %Equal.sym(Nat,Nat.add(Nat.add(U32.to_nat(n),1n),3n),Nat.add(U32.to_nat(n),4n),N.add_assoc(U32.to_nat(n),1n,3n)) : N.lt(_,lim);
    room)
  I.append(K.bytes(n,t),B.new(1),s,C.nul(),lim,I.pure(n,t,lim,store),I.byte(0,lim,Frame.small(U32.to_nat(n),4n,4n,lim,{==},room),cap),fit)

def null(+lim: Nat,room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> I.Encoded<C.value(None{}),E.m32(4294967295),lim>:
  I.be32(4294967295,lim,room,cap)

def some(+n: U32,+t: T.Tree<U32>,+lim: Nat,store: K.Store<n,t,lim>,+room: N.lt(Nat.add(U32.to_nat(n),7n),lim),cap: N.le(lim,L.pow2(32n))) ->
  I.Encoded<C.value(Some{K.bytes(n,t)}),E.m32(n) ++ F.octets(n,t),lim>:
  +s = F.octets(n,t)
  +fit : N.lt(Nat.add(String.length(E.m32(n) ++ s),3n),lim) = (
    %Equal.sym(Nat,String.length(s),U32.to_nat(n),View.size(n,t)) : N.lt(Nat.add(Nat.add(4n,_),3n),lim);
    %Equal.sym(Nat,Nat.add(Nat.add(4n,U32.to_nat(n)),3n),Nat.add(U32.to_nat(n),7n),Frame.plus_width(4n,U32.to_nat(n),3n)) : N.lt(_,lim);
    room)
  I.append(C.be32(n),K.bytes(n,t),E.m32(n),s,lim,I.be32(n,lim,Frame.small(U32.to_nat(n),7n,7n,lim,{==},room),cap),I.pure(n,t,lim,store),fit)
