import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./feed-proof.bend as F
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as P
import ../bytes/buffer-model.bend as Buffer
import ../bytes/ops-proof.bend as Ops
import ../bytes/hub-proof.bend as Hub
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def stored_length(+a: U32,+b: U32,+lim: Nat,+h: N.lt(Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(b)),3n),lim),cap: N.le(lim,L.pow2(32n))) ->
  {U32.to_nat(U32.add(a,b)) == Nat.add(U32.to_nat(a),U32.to_nat(b)) : Nat}:
  +n = Nat.add(U32.to_nat(a),U32.to_nat(b))
  L.u32_add_nat(a,b,N.lt_of_lt_of_le(n,lim,L.pow2(32n),N.lt_of_le_of_lt(n,Nat.add(n,3n),lim,N.le_add_right(n,3n),h),cap))

def appended(+la: U32,+a: Tree.Tree<U32>,+lb: U32,+b: Tree.Tree<U32>,+lim: Nat,
  ca: F.Canon(la,a),cb: F.Canon(lb,b),+bound: N.lt(Nat.add(Nat.add(U32.to_nat(la),U32.to_nat(lb)),3n),lim),+cap: N.le(lim,L.pow2(32n))) ->
  K.Store<U32.add(la,lb),P.append(la,a,lb,b),lim>:
  +n = U32.add(la,lb)
  +t = P.append(la,a,lb,b)
  +full = Ops.snd({Local.to_string(Local.Bytes{n,Tree.reify(U32,t)}) == Local.to_string(Local.Bytes{la,Tree.reify(U32,a)}) ++ Local.to_string(Local.Bytes{lb,Tree.reify(U32,b)}) : String},
    F.Canon(n,t),Buffer.append_tree(la,a,lb,b,ca,cb,lim,bound,cap))
  +en = stored_length(la,lb,lim,bound,cap)
  K.Store{full,(%Equal.sym(Nat,U32.to_nat(n),Nat.add(U32.to_nat(la),U32.to_nat(lb)),en) : N.lt(Nat.add(_,3n),lim); bound),cap}

type Ready<-r: C.Reader,-lim: Nat> is Type:
  Fed{len: U32, tree: Tree.Tree<U32>, shape: {r == C.Reader{K.bytes(len,tree),0} : C.Reader}, store: K.Store<len,tree,lim>}

def join(+la: U32,+a: Tree.Tree<U32>,+lb: U32,+b: Tree.Tree<U32>,+lim: Nat,
  ca: F.Canon(la,a),cb: F.Canon(lb,b),bound: N.lt(Nat.add(Nat.add(U32.to_nat(la),U32.to_nat(lb)),3n),lim),cap: N.le(lim,L.pow2(32n))) ->
  Ready<C.Reader{Bytes.append(K.bytes(la,a),K.bytes(lb,b)),0},lim>:
  +n = U32.add(la,lb)
  +t = P.append(la,a,lb,b)
  Fed{n,t,Equal.cong(Bytes.Bytes,C.Reader,v => C.Reader{v,0},Bytes.append(K.bytes(la,a),K.bytes(lb,b)),K.bytes(n,t),Hub.append_bridge(la,a,lb,b)),
    appended(la,a,lb,b,lim,ca,cb,bound,cap)}

def slice_join(+la: U32,+a: Tree.Tree<U32>,+pos: U32,+cut: U32,+lb: U32,+b: Tree.Tree<U32>,+lim: Nat,
  ca: F.Canon(la,a),cb: F.Canon(lb,b),+bound: N.lt(Nat.add(Nat.add(U32.to_nat(la),U32.to_nat(lb)),3n),lim),+cap: N.le(lim,L.pow2(32n))) ->
  Ready<C.Reader{Bytes.append(Bytes.snd(Bytes.slice(K.bytes(la,a),pos,cut)),K.bytes(lb,b)),0},lim>:
  +m = Slice.slice_count(pos,cut,la)
  +t = Slice.slice_tree(pos,cut,la,a)
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(K.bytes(la,a),pos,cut),(K.bytes(la,a),K.bytes(m,t)),Hub.slice_bridge(la,a,pos,cut)) :
    Ready<C.Reader{Bytes.append(Bytes.snd(_),K.bytes(lb,b)),0},lim>
  join(m,t,lb,b,lim,Slice.slice_canonical.tree(la,a,pos,cut,ca,lim,F.prefix_bound(U32.to_nat(la),U32.to_nat(lb),lim,bound),cap),
    cb,F.slice_bound(cut,pos,la,lb,lim,bound),cap)

def feed_at(zero: Bool,+la: U32,+a: Tree.Tree<U32>,+pos: U32,+lb: U32,+b: Tree.Tree<U32>,+lim: Nat,
  ca: F.Canon(la,a),cb: F.Canon(lb,b),bound: N.lt(Nat.add(Nat.add(U32.to_nat(la),U32.to_nat(lb)),3n),lim),cap: N.le(lim,L.pow2(32n))) ->
  Ready<C.feed.at(zero,K.bytes(la,a),pos,K.bytes(lb,b)),lim>:
  match zero:
    case True{}: join(la,a,lb,b,lim,ca,cb,bound,cap)
    case False{}: slice_join(la,a,pos,4294967295,lb,b,lim,ca,cb,bound,cap)

def feed(+la: U32,+a: Tree.Tree<U32>,+pos: U32,+lb: U32,+b: Tree.Tree<U32>,+lim: Nat,
  ca: F.Canon(la,a),cb: F.Canon(lb,b),bound: N.lt(Nat.add(Nat.add(U32.to_nat(la),U32.to_nat(lb)),3n),lim),cap: N.le(lim,L.pow2(32n))) ->
  Ready<C.feed(C.Reader{K.bytes(la,a),pos},K.bytes(lb,b)),lim>:
  feed_at(U32.is_zero(pos),la,a,pos,lb,b,lim,ca,cb,bound,cap)
