import Base
import ./codec.bend as C
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def take(+t: Tree.Tree<U32>, +len: U32, +i: U32, +end: U32, +n: U32, +ok: Bool, room: {Bytes.fits(end,i,n) == True{} : Bool}) ->
    {C.take(C.Cur{Bytes.Bytes{len,Tree.reify(U32,t)},i,end,ok},n) ==
      (C.Cur{Bytes.Bytes{len,Tree.reify(U32,t)},U32.add(i,n),end,ok},
        Bytes.Bytes{Slice.slice_count(i,n,len),Tree.reify(U32,Slice.slice_tree(i,n,len,t))}) : C.Cur & Bytes.Bytes}:
  -a = Tree.reify(U32,t)
  +m = Slice.slice_count(i,n,len)
  -b = Tree.reify(U32,Slice.slice_tree(i,n,len,t))
  %Equal.sym(Bool,Bytes.fits(end,i,n),True{},room) :
    {C.take.at(_,Bytes.Bytes{len,a},i,n,end,ok) ==
      (C.Cur{Bytes.Bytes{len,a},U32.add(i,n),end,ok},Bytes.Bytes{m,b}) : C.Cur & Bytes.Bytes}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(Bytes.Bytes{len,a},i,n),(Bytes.Bytes{len,a},Bytes.Bytes{m,b}),Hub.slice_bridge(len,t,i,n)) :
    {C.take.got(U32.add(i,n),end,ok,_) ==
      (C.Cur{Bytes.Bytes{len,a},U32.add(i,n),end,ok},Bytes.Bytes{m,b}) : C.Cur & Bytes.Bytes}
  {==}

def observed(out: C.Cur & Bytes.Bytes) -> String:
  (c,s) = out
  Bytes.to_string(s)

def take_octets(+t: Tree.Tree<U32>, +len: U32, +i: U32, +end: U32, +n: U32, +ok: Bool,
    room: {Bytes.fits(end,i,n) == True{} : Bool}, canon: {Local.canonical(Local.Bytes{len,Tree.reify(U32,t)}) == True{} : Bool},
    +limit: Nat, bound: N.lt(Nat.add(U32.to_nat(len),3n),limit), cap: N.le(limit,L.pow2(32n))) ->
    {observed(C.take(C.Cur{Bytes.Bytes{len,Tree.reify(U32,t)},i,end,ok},n)) ==
      String.take(String.drop(Bytes.to_string(Bytes.Bytes{len,Tree.reify(U32,t)}),U32.to_nat(i)),U32.to_nat(n)) : String}:
  -a = Tree.reify(U32,t)
  %Equal.sym(C.Cur & Bytes.Bytes,C.take(C.Cur{Bytes.Bytes{len,a},i,end,ok},n),
      (C.Cur{Bytes.Bytes{len,a},U32.add(i,n),end,ok},Bytes.Bytes{Slice.slice_count(i,n,len),Tree.reify(U32,Slice.slice_tree(i,n,len,t))}),
      take(t,len,i,end,n,ok,room)) :
    {observed(_) == String.take(String.drop(Bytes.to_string(Bytes.Bytes{len,a}),U32.to_nat(i)),U32.to_nat(n)) : String}
  Hub.slice.string(len,t,i,n,canon,limit,bound,cap)
