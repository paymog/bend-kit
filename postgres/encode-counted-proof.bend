import Base
import ./codec.bend as C
import ./encode-image-proof.bend as I
import ./encode-lanes-proof.bend as E
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def count(xs: List<&1,B.Bytes>) -> U32:
  match xs:
    case Nil{}: 0
    case Con{_,rest}: U32.add(count(rest),1)

def header(xs: List<&1,B.Bytes>) -> {C.n16.count(xs) == (xs,count(xs)) : List<&1,B.Bytes> & U32}:
  match xs:
    case Nil{}: {==}
    case Con{x,rest}:
      %Equal.sym(List<&1,B.Bytes> & U32,C.n16.count(rest),(rest,count(rest)),header(rest)) :
        {C.n16.con(x,_) == (Con{x,rest},U32.add(count(rest),1)) : List<&1,B.Bytes> & U32}
      {==}

def image(-xs: List<&1,B.Bytes>,+n: U32,+p: String,+lim: Nat,
  eq: {count(xs) == n : U32},counted: {C.n16.count(xs) == (xs,count(xs)) : List<&1,B.Bytes> & U32},pieces: I.Pieces<xs,p,lim>,
  headroom: N.lt(5n,lim),room: N.lt(Nat.add(String.length(E.m16(n) ++ p),3n),lim),+cap: N.le(lim,L.pow2(32n))) ->
  I.Encoded<C.n16(xs),E.m16(n) ++ p,lim>:
  %Equal.sym(List<&1,B.Bytes> & U32,C.n16.count(xs),(xs,count(xs)),counted) : I.Encoded<C.n16.of(_),E.m16(n) ++ p,lim>
  %Equal.sym(U32,count(xs),n,eq) : I.Encoded<B.concat(Con{C.be16(_),xs}),E.m16(n) ++ p,lim>
  I.concat(Con{C.be16(n),xs},E.m16(n) ++ p,lim,I.cons(C.be16(n),xs,E.m16(n),p,lim,I.be16(n,lim,headroom,cap),pieces),room,cap)
