import Base
import ./codec.bend as C
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-model.bend as Buffer
import ../bytes/ops-proof.bend as Ops
import ../bytes/hub-proof.bend as Hub
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def Canon(+n: U32, +t: Tree.Tree<U32>) -> Data:
  {Local.canonical(Local.Bytes{n,Tree.reify(U32,t)}) == True{} : Bool}

def octets(+n: U32, +t: Tree.Tree<U32>) -> String:
  Bytes.to_string(Bytes.Bytes{n,Tree.reify(U32,t)})

def pending_text(r: C.Reader) -> String:
  C.Reader{b,pos} = r
  String.drop(Bytes.to_string(b),U32.to_nat(pos))

def dropped(+n: U32, +i: U32, +len: U32) -> N.le(U32.to_nat(Slice.slice_count(i,n,len)),U32.to_nat(len)):
  +s = Slice.slice_start(i,len)
  +d = U32.sub(len,s)
  +m = Slice.slice_count(i,n,len)
  +le_s = Slice.min_le(i,len)
  +d_nat : {U32.to_nat(d) == Nat.sub(U32.to_nat(len),U32.to_nat(s)) : Nat} = L.u32_sub_nat(len,s,le_s)
  N.le_trans(U32.to_nat(m),U32.to_nat(d),U32.to_nat(len),Slice.min_le(n,d),
    (%Equal.sym(Nat,U32.to_nat(d),Nat.sub(U32.to_nat(len),U32.to_nat(s)),d_nat) : N.le(_,U32.to_nat(len));
    N.sub_le(U32.to_nat(len),U32.to_nat(s))))

def prefix_bound(+a: Nat, +b: Nat, +lim: Nat, h: N.lt(Nat.add(Nat.add(a,b),3n),lim)) ->
    N.lt(Nat.add(a,3n),lim):
  N.lt_of_le_of_lt(Nat.add(a,3n),Nat.add(Nat.add(a,b),3n),lim,
    N.add_le_add(a,3n,Nat.add(a,b),3n,N.le_add_right(a,b),N.le_refl(3n)),h)

def slice_bound(+n: U32, +i: U32, +len: U32, +chunk: U32, +lim: Nat,
    h: N.lt(Nat.add(Nat.add(U32.to_nat(len),U32.to_nat(chunk)),3n),lim)) ->
    N.lt(Nat.add(Nat.add(U32.to_nat(Slice.slice_count(i,n,len)),U32.to_nat(chunk)),3n),lim):
  +a = U32.to_nat(Slice.slice_count(i,n,len))
  +b = U32.to_nat(len)
  +c = U32.to_nat(chunk)
  N.lt_of_le_of_lt(Nat.add(Nat.add(a,c),3n),Nat.add(Nat.add(b,c),3n),lim,
    N.add_le_add(Nat.add(a,c),3n,Nat.add(b,c),3n,N.add_le_add(a,c,b,c,dropped(n,i,len),N.le_refl(c)),N.le_refl(3n)),h)

def joined(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>, +ha: Canon(la,a), +hb: Canon(lb,b),
    +lim: Nat, +bound: N.lt(Nat.add(Nat.add(U32.to_nat(la),U32.to_nat(lb)),3n),lim), +cap: N.le(lim,L.pow2(32n))) ->
    {Bytes.to_string(Bytes.append(Bytes.Bytes{la,Tree.reify(U32,a)},Bytes.Bytes{lb,Tree.reify(U32,b)})) ==
      octets(la,a) ++ octets(lb,b) : String}:
  +n = U32.add(la,lb)
  +out = Packed.append(la,a,lb,b)
  %Equal.sym(Bytes.Bytes,Bytes.append(Bytes.Bytes{la,Tree.reify(U32,a)},Bytes.Bytes{lb,Tree.reify(U32,b)}),
    Bytes.Bytes{n,Tree.reify(U32,out)},Hub.append_bridge(la,a,lb,b)) :
    {Bytes.to_string(_) == octets(la,a) ++ octets(lb,b) : String}
  %Equal.sym(String,octets(n,out),Local.to_string(Local.Bytes{n,Tree.reify(U32,out)}),Hub.to_string.same(n,out)) :
    {_ == octets(la,a) ++ octets(lb,b) : String}
  %Equal.sym(String,octets(la,a),Local.to_string(Local.Bytes{la,Tree.reify(U32,a)}),Hub.to_string.same(la,a)) :
    {Local.to_string(Local.Bytes{n,Tree.reify(U32,out)}) == _ ++ octets(lb,b) : String}
  %Equal.sym(String,octets(lb,b),Local.to_string(Local.Bytes{lb,Tree.reify(U32,b)}),Hub.to_string.same(lb,b)) :
    {Local.to_string(Local.Bytes{n,Tree.reify(U32,out)}) == Local.to_string(Local.Bytes{la,Tree.reify(U32,a)}) ++ _ : String}
  Ops.fst({Local.to_string(Local.Bytes{n,Tree.reify(U32,out)}) ==
    Local.to_string(Local.Bytes{la,Tree.reify(U32,a)}) ++ Local.to_string(Local.Bytes{lb,Tree.reify(U32,b)}) : String},
    Canon(n,out),Buffer.append_tree(la,a,lb,b,ha,hb,lim,bound,cap))

def trim_transport(-src: Bytes.Bytes, -trimmed: Bytes.Bytes, -chunk: Bytes.Bytes,
    +pos: U32, +n: U32, +lhs: String, +rhs: String,
    slice: {Bytes.slice(src,pos,n) == (src,trimmed) : Bytes.Bytes & Bytes.Bytes},
    view: {Bytes.to_string(trimmed) == lhs : String},
    append: {Bytes.to_string(Bytes.append(trimmed,chunk)) == Bytes.to_string(trimmed) ++ rhs : String}) ->
    {Bytes.to_string(Bytes.append(Bytes.snd(Bytes.slice(src,pos,n)),chunk)) == lhs ++ rhs : String}:
  %Equal.sym(Bytes.Bytes & Bytes.Bytes,Bytes.slice(src,pos,n),(src,trimmed),slice) :
    {Bytes.to_string(Bytes.append(Bytes.snd(_),chunk)) == lhs ++ rhs : String}
  %view : {Bytes.to_string(Bytes.append(trimmed,chunk)) == _ ++ rhs : String}
  append

def trim_join(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>, +pos: U32, +n: U32,
    +ha: Canon(la,a), hb: Canon(lb,b), +lim: Nat,
    +bound: N.lt(Nat.add(Nat.add(U32.to_nat(la),U32.to_nat(lb)),3n),lim), +cap: N.le(lim,L.pow2(32n))) ->
    {Bytes.to_string(Bytes.append(Bytes.snd(Bytes.slice(Bytes.Bytes{la,Tree.reify(U32,a)},pos,n)),Bytes.Bytes{lb,Tree.reify(U32,b)})) ==
      String.take(String.drop(octets(la,a),U32.to_nat(pos)),U32.to_nat(n)) ++ octets(lb,b) : String}:
  +m = Slice.slice_count(pos,n,la)
  +t = Slice.slice_tree(pos,n,la,a)
  +fit_in = prefix_bound(U32.to_nat(la),U32.to_nat(lb),lim,bound)
  -src : Bytes.Bytes = Bytes.Bytes{la,Tree.reify(U32,a)}
  -trimmed : Bytes.Bytes = Bytes.Bytes{m,Tree.reify(U32,t)}
  -chunk : Bytes.Bytes = Bytes.Bytes{lb,Tree.reify(U32,b)}
  +lhs = String.take(String.drop(octets(la,a),U32.to_nat(pos)),U32.to_nat(n))
  slid : {Bytes.slice(src,pos,n) == (src,trimmed) : Bytes.Bytes & Bytes.Bytes} = Hub.slice_bridge(la,a,pos,n)
  view : {Bytes.to_string(trimmed) == lhs : String} = Hub.slice.string(la,a,pos,n,ha,lim,fit_in,cap)
  shape : Canon(m,t) = Slice.slice_canonical.tree(la,a,pos,n,ha,lim,fit_in,cap)
  small : N.lt(Nat.add(Nat.add(U32.to_nat(m),U32.to_nat(lb)),3n),lim) = slice_bound(n,pos,la,lb,lim,bound)
  appended : {Bytes.to_string(Bytes.append(trimmed,chunk)) == octets(m,t) ++ octets(lb,b) : String} =
    joined(m,t,lb,b,shape,hb,lim,small,cap)
  trim_transport(src,trimmed,chunk,pos,n,lhs,octets(lb,b),slid,view,appended)
