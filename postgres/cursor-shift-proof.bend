import Base
import ./feed-proof.bend as F
import ./feed-view-proof.bend as V
import ./cursor-proof.bend as C
import ./window-proof.bend as W
import ../bytes/canonical-model.bend as M
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../lemmas/perfect.bend as P
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def take_nil(n: Nat) -> {M.take_s(n,SNil{}) == SNil{} : String}:
  match n:
    case 0n: {==}
    case 1n+p: {==}

def drop_take(n: Nat,+m: Nat,+s: String) -> {Lane.drop_s(n,M.take_s(Nat.add(n,m),s)) == M.take_s(m,Lane.drop_s(n,s)) : String}:
  match n s:
    case 0n _: {==}
    case 1n+p SNil{}:
      Equal.sym(String,M.take_s(m,SNil{}),SNil{},take_nil(m))
    case 1n+p SCon{_,t}: drop_take(p,m,t)

def window(+wire: String,+pos: Nat,+n: Nat,+m: Nat) ->
  {String.drop(String.take(String.drop(wire,pos),Nat.add(n,m)),n) == String.take(String.drop(wire,Nat.add(pos,n)),m) : String}:
  +left = String.drop(wire,pos)
  +right = String.drop(wire,Nat.add(pos,n))
  +take = String.take(left,Nat.add(n,m))
  %Equal.sym(String,String.drop(take,n),Lane.drop_s(n,take),Slice.drop_bridge(take,n)) : {_ == String.take(right,m) : String}
  %Equal.sym(String,take,M.take_s(Nat.add(n,m),left),Slice.take_bridge(left,Nat.add(n,m))) : {Lane.drop_s(n,_) == String.take(right,m) : String}
  %Equal.sym(String,String.take(right,m),M.take_s(m,right),Slice.take_bridge(right,m)) : {Lane.drop_s(n,M.take_s(Nat.add(n,m),left)) == _ : String}
  %Equal.sym(String,right,Lane.drop_s(Nat.add(pos,n),wire),Slice.drop_bridge(wire,Nat.add(pos,n))) : {Lane.drop_s(n,M.take_s(Nat.add(n,m),left)) == M.take_s(m,_) : String}
  %Equal.sym(String,Lane.drop_s(Nat.add(pos,n),wire),Lane.drop_s(n,Lane.drop_s(pos,wire)),Pad.drop_add(pos,n,wire)) :
    {Lane.drop_s(n,M.take_s(Nat.add(n,m),left)) == M.take_s(m,_) : String}
  %Equal.sym(String,left,Lane.drop_s(pos,wire),Slice.drop_bridge(wire,pos)) : {Lane.drop_s(n,M.take_s(Nat.add(n,m),_)) == M.take_s(m,Lane.drop_s(n,Lane.drop_s(pos,wire))) : String}
  drop_take(n,m,Lane.drop_s(pos,wire))

def finish(+i: U32,+n: U32,+nd: Nat,+k: Nat,+end: U32,start: {U32.to_nat(U32.add(i,n)) == Nat.add(U32.to_nat(i),U32.to_nat(n)) : Nat},
  stop: {U32.to_nat(end) == Nat.add(U32.to_nat(i),nd) : Nat},span: {Nat.add(U32.to_nat(n),k) == nd : Nat}) ->
  {U32.to_nat(end) == Nat.add(U32.to_nat(U32.add(i,n)),k) : Nat}:
  %Equal.sym(Nat,U32.to_nat(U32.add(i,n)),Nat.add(U32.to_nat(i),U32.to_nat(n)),start) : {U32.to_nat(end) == Nat.add(_,k) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(U32.to_nat(i),U32.to_nat(n)),k),Nat.add(U32.to_nat(i),Nat.add(U32.to_nat(n),k)),N.add_assoc(U32.to_nat(i),U32.to_nat(n),k)) :
    {U32.to_nat(end) == _ : Nat}
  %Equal.sym(Nat,Nat.add(U32.to_nat(n),k),nd,span) : {U32.to_nat(end) == Nat.add(U32.to_nat(i),_) : Nat}
  stop

def view(+wire: String,+s: String,+i: U32,+n: U32,+k: Nat,at: {U32.to_nat(U32.add(i,n)) == Nat.add(U32.to_nat(i),U32.to_nat(n)) : Nat},
  +count: {Nat.add(U32.to_nat(n),k) == String.length(s) : Nat},before: {W.after(wire,i,String.length(s)) == s : String}) ->
  {W.after(wire,U32.add(i,n),k) == String.drop(s,U32.to_nat(n)) : String}:
  +p = U32.to_nat(i)
  +m = U32.to_nat(n)
  %Equal.sym(Nat,U32.to_nat(U32.add(i,n)),Nat.add(p,m),at) : {String.take(String.drop(wire,_),k) == String.drop(s,m) : String}
  %before : {String.take(String.drop(wire,Nat.add(p,m)),k) == String.drop(_,m) : String}
  %count : {String.take(String.drop(wire,Nat.add(p,m)),k) == String.drop(String.take(String.drop(wire,p),_),m) : String}
  Equal.sym(String,String.drop(String.take(String.drop(wire,p),Nat.add(m,k)),m),String.take(String.drop(wire,Nat.add(p,m)),k),window(wire,p,m,k))

def shift(+len: U32,+t: Tree.Tree<U32>,+i: U32,+end: U32,+s: String,+n: U32,
  span: C.Span<len,t,i,end,s>,+fit: N.le(U32.to_nat(n),String.length(s))) -> C.Span<len,t,U32.add(i,n),end,String.drop(s,U32.to_nat(n))>:
  C.Span{+end_at,+loaded,text} = span
  +m = U32.to_nat(n)
  +p = U32.to_nat(i)
  +sn = String.length(s)
  +k = Nat.sub(sn,m)
  +tail = String.drop(s,m)
  +count = P.add_sub(m,sn,fit)
  +next_pos = L.u32_add_nat(i,n,N.lt_of_le_of_lt(Nat.add(p,m),U32.to_nat(len),L.pow2(32n),C.size_fit(i,end,len,m,sn,end_at,loaded,fit),L.u32_to_nat_lt(len)))
  +tail_len = Equal.sym(Nat,String.length(tail),k,V.drop_length(s,m))
  C.Span{
    (%tail_len : {U32.to_nat(end) == Nat.add(U32.to_nat(U32.add(i,n)),_) : Nat}; finish(i,n,sn,k,end,next_pos,end_at,count)),
    loaded,
    (%tail_len : {W.after(F.octets(len,t),U32.add(i,n),_) == tail : String}; view(F.octets(len,t),s,i,n,k,next_pos,count,text))}
