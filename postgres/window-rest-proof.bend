import Base
import ./cursor-proof.bend as K
import ./cursor-shift-proof.bend as Shift
import ./feed-proof.bend as F
import ./window-proof.bend as W
import ../bytes/append-proof.bend as P
import ../bytes/canonical-model.bend as M
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N

def drop_prefix(+p: String,+q: String) -> {String.drop(p ++ q,String.length(p)) == q : String}:
  %Equal.sym(String,String.drop(p ++ q,String.length(p)),Lane.drop_s(String.length(p),p ++ q),Slice.drop_bridge(p ++ q,String.length(p))) : {_ == q : String}
  M.drop_append_len(p,q)

def take_prefix(+p: String,+q: String) -> {String.take(p ++ q,String.length(p)) == p : String}:
  %Equal.sym(String,String.take(p ++ q,String.length(p)),M.take_s(String.length(p),p ++ q),Slice.take_bridge(p ++ q,String.length(p))) : {_ == p : String}
  M.take_append_len(p,q)

def endpoint(+i: U32,+j: U32,+end: U32,+p: String,+q: String,
  advance: {U32.to_nat(j) == Nat.add(U32.to_nat(i),String.length(p)) : Nat},
  edge: {U32.to_nat(end) == Nat.add(U32.to_nat(i),String.length(p ++ q)) : Nat}) ->
  {U32.to_nat(end) == Nat.add(U32.to_nat(j),String.length(q)) : Nat}:
  +a = U32.to_nat(i)
  +n = String.length(p)
  +m = String.length(q)
  %Equal.sym(Nat,U32.to_nat(j),Nat.add(a,n),advance) : {U32.to_nat(end) == Nat.add(_,m) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(a,n),m),Nat.add(a,Nat.add(n,m)),N.add_assoc(a,n,m)) : {U32.to_nat(end) == _ : Nat}
  %P.length_append(p,q) : {U32.to_nat(end) == Nat.add(a,_) : Nat}
  edge

def remainder(+wire: String,+i: U32,+j: U32,+p: String,+q: String,
  advance: {U32.to_nat(j) == Nat.add(U32.to_nat(i),String.length(p)) : Nat},
  view: {W.after(wire,i,String.length(p ++ q)) == p ++ q : String}) ->
  {W.after(wire,j,String.length(q)) == q : String}:
  +a = U32.to_nat(i)
  +n = String.length(p)
  +m = String.length(q)
  %Equal.sym(Nat,U32.to_nat(j),Nat.add(a,n),advance) : {String.take(String.drop(wire,_),m) == q : String}
  %Shift.window(wire,a,n,m) : {_ == q : String}
  %P.length_append(p,q) : {String.drop(String.take(String.drop(wire,a),_),n) == q : String}
  %Equal.sym(String,W.after(wire,i,String.length(p ++ q)),p ++ q,view) : {String.drop(_,n) == q : String}
  drop_prefix(p,q)

def advance(+len: U32,+t: Tree.Tree<U32>,+i: U32,+j: U32,+end: U32,+p: String,+q: String,
  +step: {U32.to_nat(j) == Nat.add(U32.to_nat(i),String.length(p)) : Nat},span: K.Span<len,t,i,end,p ++ q>) -> K.Span<len,t,j,end,q>:
  K.Span{edge,loaded,view} = span
  K.Span{endpoint(i,j,end,p,q,step,edge),loaded,remainder(F.octets(len,t),i,j,p,q,step,view)}
