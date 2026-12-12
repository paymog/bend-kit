import Base
import ./feed-proof.bend as F
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as M
import ../bytes/lane-proof.bend as Lane
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/slice-proof.bend as Slice
import ../bytes/ops-proof.bend as Ops
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def ext(+la: U32,+a: Tree.Tree<U32>,+lb: U32,+b: Tree.Tree<U32>,+lim: Nat,
  ca: F.Canon(la,a),cb: F.Canon(lb,b),ha: N.lt(Nat.add(U32.to_nat(la),3n),lim),hb: N.lt(Nat.add(U32.to_nat(lb),3n),lim),cap: N.le(lim,L.pow2(32n)),
  view: {F.octets(la,a) == F.octets(lb,b) : String}) -> {Bytes.Bytes{la,Tree.reify(U32,a)} == Bytes.Bytes{lb,Tree.reify(U32,b)} : Bytes.Bytes}:
  -x : Local.Bytes = Local.Bytes{la,Tree.reify(U32,a)}
  -y : Local.Bytes = Local.Bytes{lb,Tree.reify(U32,b)}
  Equal.cong(Local.Bytes,Bytes.Bytes,Hub.to_hub,x,y,
    Reverse.bytes_ext(la,Tree.reify(U32,a),lb,Tree.reify(U32,b),ca,cb,lim,ha,hb,cap,
      (%Hub.to_string.same(la,a) : {_ == Local.to_string(y) : String};
       %Hub.to_string.same(lb,b) : {F.octets(la,a) == _ : String}; view)))

def after(+s: String,+i: U32,+n: Nat) -> String: String.take(String.drop(s,U32.to_nat(i)),n)

def window(+len: U32,+t: Tree.Tree<U32>,+i: U32,+n: Nat,+lim: Nat,+canon: F.Canon(len,t),
  +bound: N.lt(Nat.add(U32.to_nat(len),3n),lim),+cap: N.le(lim,L.pow2(32n)),
  +room: N.le(Nat.add(U32.to_nat(i),n),U32.to_nat(len))) -> Packed.Reads(after(F.octets(len,t),i,n),t,i):
  +depth = Local.depth(Local.words(len))
  +size = U32.to_nat(len)
  +depth_ok = Reverse.depth_of(len,lim,bound,cap)
  +physical = Reverse.cap_of(len,lim,bound,cap)
  +h0 = M.and_right(U32.is_le(len,4294967292),Local.canonical.go(depth,Tree.reify(U32,t),len),canon)
  +whole = M.bytes_of(t)
  +copy = M.take_s(size,whole)
  +str = Local.to_string(Local.Bytes{len,Tree.reify(U32,t)})
  +e = Equal.trans(String,F.octets(len,t),str,copy,Hub.to_string.same(len,t),Ops.str_tree(len,t,Reverse.shape_of_canon(depth,t,len,h0),lim,bound,cap))
  +start = U32.to_nat(i)
  +end : N.lt(Nat.add(n,start),1n+size) = (
    %N.add_comm(start,n) : N.lt(_,1n+size);
    N.lt_of_le_of_lt(Nat.add(start,n),size,1n+size,room,N.lt_succ_self(size)))
  +small = N.lt_of_le_of_lt(1n+size,Nat.add(size,3n),lim,
    (%Equal.sym(Nat,1n+size,Nat.add(size,1n),N.add_comm(1n,size)) : N.le(_,Nat.add(size,3n));
      N.add_le_add_left(1n,3n,size,{==})),bound)
  %Equal.sym(String,F.octets(len,t),copy,e) : Packed.Reads(after(_,i,n),t,i)
  %Equal.sym(String,after(copy,i,n),M.take_s(n,Lane.drop_s(start,copy)),Slice.window_bridge(copy,start,n)) : Packed.Reads(_,t,i)
  %Equal.sym(String,M.take_s(n,Lane.drop_s(start,copy)),M.take_s(n,Lane.drop_s(start,whole)),Slice.window_prefix(start,n,size,whole,room)) : Packed.Reads(_,t,i)
  Reverse.reads_from(n,Lane.drop_s(start,whole),depth,t,i,start,{==},{==},
    (Reverse.shape_of_canon(depth,t,len,h0),Reverse.shape_of_canon(depth,t,len,h0)),depth_ok,1n+size,
    N.succ_le_succ(size,Nat.mul(L.pow2(depth),4n),physical),N.le_of_lt(1n+size,L.pow2(32n),N.lt_of_lt_of_le(1n+size,lim,L.pow2(32n),small,cap)),end)
