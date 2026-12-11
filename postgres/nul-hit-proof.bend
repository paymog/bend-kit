import Base
import ./cursor-nul-proof.bend as C
import ../bytes/append-proof.bend as P
import ../bytes/copy-model.bend as Copy
import ../lemmas/perfect.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def word_lt(+a: U32,+b: U32,h: N.lt(U32.to_nat(a),U32.to_nat(b))) -> {U32.is_lt(a,b) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(a,b),Nat.is_lt(U32.to_nat(a),U32.to_nat(b)),L.u32_is_lt_nat(a,b)) : {_ == True{} : Bool}
  h

def word_ge(+a: U32,+b: U32,h: N.le(U32.to_nat(a),U32.to_nat(b))) -> {U32.is_lt(b,a) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(b,a),Nat.is_lt(U32.to_nat(b),U32.to_nat(a)),L.u32_is_lt_nat(b,a)) : {_ == False{} : Bool}
  N.not_lt_of_le(U32.to_nat(a),U32.to_nat(b),h)

def length_succ(+i: Nat,+n: Nat,+len: Nat,h: N.lt(Nat.add(i,n),len)) -> N.le(Nat.add(i,1n+n),len):
  %Equal.sym(Nat,Nat.add(i,1n+n),1n+Nat.add(i,n),N.add_succ(i,n)) : N.le(_,len)
  N.succ_le_of_lt(Nat.add(i,n),len,h)

def min_need(+i: Nat,+n: Nat,+len: Nat,h: N.lt(Nat.add(i,n),len)) -> N.le(1n,len):
  N.succ_le_of_lt(0n,len,N.lt_of_le_of_lt(0n,Nat.add(i,n),len,N.zero_le(Nat.add(i,n)),h))

type SearchRoom<-n: Nat,-i: U32,-len: U32> is Data:
  SearchRoom{gate: {Bool.or(U32.is_lt(len,1),U32.is_lt(U32.sub(len,1),i)) == False{} : Bool},
    fuel: N.le(n,U32.to_nat(U32.sub(U32.sub(len,1),i)))}

def search_room(+n: Nat,+i: U32,+len: U32,+h: N.lt(Nat.add(U32.to_nat(i),n),U32.to_nat(len))) -> SearchRoom<n,i,len>:
  +a = U32.to_nat(i)
  +l = U32.to_nat(len)
  +last = U32.sub(len,1)
  +has_byte = min_need(a,n,l,h)
  +after_last = L.u32_sub_nat(len,1,has_byte)
  +hi : N.le(Nat.add(a,n),U32.to_nat(last)) = (
    %Equal.sym(Nat,U32.to_nat(last),Nat.sub(l,1n),after_last) : N.le(Nat.add(a,n),_)
    Copy.le_sub_of_add_le(1n,Nat.add(a,n),l,N.succ_le_of_lt(Nat.add(a,n),l,h)))
  +ends = N.le_trans(a,Nat.add(a,n),U32.to_nat(last),N.le_add_right(a,n),hi)
  SearchRoom{
    (%Equal.sym(Bool,U32.is_lt(len,1),False{},word_ge(1,len,has_byte)) : {Bool.or(_,U32.is_lt(last,i)) == False{} : Bool}; word_ge(i,last,ends)),
    (%Equal.sym(Nat,U32.to_nat(U32.sub(last,i)),Nat.sub(U32.to_nat(last),a),L.u32_sub_nat(last,i,ends)) : N.le(n,_);
      Copy.le_sub_of_add_le(a,n,U32.to_nat(last),hi))}

def width(+i: U32,+j: U32,+n: Nat,+at: {U32.to_nat(j) == Nat.add(U32.to_nat(i),n) : Nat}) -> {U32.to_nat(U32.sub(j,i)) == n : Nat}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(j)
  +le : N.le(a,b) = (%Equal.sym(Nat,b,Nat.add(a,n),at) : N.le(a,_); N.le_add_right(a,n))
  %Equal.sym(Nat,U32.to_nat(U32.sub(j,i)),Nat.sub(b,a),L.u32_sub_nat(j,i,le)) : {_ == n : Nat}
  %Equal.sym(Nat,b,Nat.add(a,n),at) : {Nat.sub(_,a) == n : Nat}
  N.add_sub_cancel_left(a,n)
