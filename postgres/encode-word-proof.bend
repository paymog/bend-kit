import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./feed-proof.bend as F
import ../bytes/append-proof.bend as P
import ../bytes/hub-proof.bend as Hub
import ../bytes/put-proof.bend as Put
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def seed() -> T.Tree<U32>: T.Leaf{0}
def byte_tree(+v: U32) -> T.Tree<U32>: P.poke(seed(),0,v)
def big_tree(+n: U32,+v: U32) -> T.Tree<U32>: Put.put_t(True{},seed(),0,n,True{},v)

def byte(+v: U32) -> {C.byte1(v) == K.bytes(1,byte_tree(v)) : Bytes.Bytes}:
  %Hub.poke(seed(),0,v) : {Bytes.Bytes{1,_} == K.bytes(1,byte_tree(v)) : Bytes.Bytes}
  {==}

def big16(+v: U32) -> {C.be16(v) == K.bytes(2,big_tree(2,v)) : Bytes.Bytes}:
  %Hub.put(2n,seed(),1,False{},v) : {Bytes.Bytes{2,_} == K.bytes(2,big_tree(2,v)) : Bytes.Bytes}
  {==}

def big32(+v: U32) -> {C.be32(v) == K.bytes(4,big_tree(4,v)) : Bytes.Bytes}:
  %Hub.put(4n,seed(),3,False{},v) : {Bytes.Bytes{4,_} == K.bytes(4,big_tree(4,v)) : Bytes.Bytes}
  {==}

def fits_same(+n: U32) -> {Bytes.fits(n,0,n) == True{} : Bool}:
  %Equal.sym(Bool,Bytes.fits(n,0,n),Nat.is_le(Nat.add(U32.to_nat(0),U32.to_nat(n)),U32.to_nat(n)),L.u32_fits_nat(n,0,n)) : {_ == True{} : Bool}
  N.le_refl(U32.to_nat(n))

def big_store(+n: U32,+v: U32,+lim: Nat,zero: F.Canon(n,seed()),+width: N.lt(Nat.add(U32.to_nat(n),3n),lim),+cap: N.le(lim,L.pow2(32n))) ->
  K.Store<n,big_tree(n,v),lim>:
  K.Store{Put.put_canon(True{},n,seed(),0,n,True{},v,zero,fits_same(n),lim,width,cap),width,cap}

def store16(+v: U32,+lim: Nat,width: N.lt(5n,lim),cap: N.le(lim,L.pow2(32n))) -> K.Store<2,big_tree(2,v),lim>:
  big_store(2,v,lim,{==},width,cap)

def store32(+v: U32,+lim: Nat,width: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> K.Store<4,big_tree(4,v),lim>:
  big_store(4,v,lim,{==},width,cap)
