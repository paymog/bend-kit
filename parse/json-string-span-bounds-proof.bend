import Base
import ./parse.bend as P
import ./json-hex-proof.bend as Cursor
import ./json-string-spans-proof.bend as Spans
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def reassociate(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(Nat.add(a,b),c) == Nat.add(b,Nat.add(a,c)) : Nat}:
  %N.add_comm(b,a) : {Nat.add(_,c) == Nat.add(b,Nat.add(a,c)) : Nat}
  N.add_assoc(b,a,c)

def advance(+c: U32,+w: String,+tail: String,+o: U32,+n: Nat,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    +end: N.lt(Nat.add(1n+String.length(w ++ tail),U32.to_nat(o)),limit)) ->
    {U32.is_lt(o,P.off(Spans.skip(c,w,o,n))) == True{} : Bool} &
      N.lt(Nat.add(String.length(tail),U32.to_nat(P.off(Spans.skip(c,w,o,n)))),limit):
  +p : String = SCon{Chr{c},w}
  +m : Nat = 1n+String.length(w)
  +k = String.length(tail)
  +x = U32.to_nat(o)
  +y = U32.to_nat(P.off(Spans.skip(c,w,o,n)))
  +len : {1n+String.length(w ++ tail) == Nat.add(m,k) : Nat} =
    Equal.cong(Nat,Nat,l => 1n+l,String.length(w ++ tail),Nat.add(String.length(w),k),Packed.length_append(w,tail))
  +whole : N.lt(Nat.add(Nat.add(m,k),x),limit) = (%len : N.lt(Nat.add(_,x),limit); end)
  +safe = N.lt_of_le_of_lt(Nat.add(m,x),Nat.add(Nat.add(m,k),x),limit,N.add_le_add_right(m,Nat.add(m,k),x,N.le_add_right(m,k)),whole)
  +exact : {y == Nat.add(m,x) : Nat} = Cursor.advance_nat(p,SNil{},o,n,limit,fit,safe)
  +near : N.lt(x,y) = (
    %Equal.sym(Nat,y,Nat.add(m,x),exact) : N.lt(x,_)
    N.lt_of_succ_le(x,1n+Nat.add(String.length(w),x),N.succ_le_succ(x,Nat.add(String.length(w),x),Packed.le_add_left(x,String.length(w)))))
  +j = P.off(Spans.skip(c,w,o,n))
  ((%Equal.sym(Bool,U32.is_lt(o,j),Nat.is_lt(x,y),L.u32_is_lt_nat(o,j)) : {_ == True{} : Bool}; near),
    (%Equal.sym(Nat,y,Nat.add(m,x),exact) : N.lt(Nat.add(k,_),limit);
     %reassociate(m,k,x) : N.lt(_,limit);
     whole))
