import Base
import ./pure.bend as R
import ./encode-view.bend as V
import ./roundtrip-wire.bend as W
import ./delimiter-proof.bend as D
import ./decode-wire-path-proof.bend as Path
import ./decode-wire-forest-proof.bend as Walk
import ./decode-wire-count-proof.bend as Count
import ./decode-wire-blob-proof.bend as Blob
import ./decode-wire-leaf-proof.bend as Leaf
import ./decode-wire-num-proof.bend as Num
import ./decimal-negate-proof.bend as Word
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Shape is Data:
  ArrayItems{}
  PairItems{}
  SetItems{}
  AttrItems{}
  PushItems{}

def tag(k: Shape) -> U32:
  match k:
    case ArrayItems{}: 42
    case PairItems{}: 37
    case SetItems{}: 126
    case AttrItems{}: 124
    case PushItems{}: 62

def kind(k: Shape) -> U32:
  match k:
    case ArrayItems{}: 0
    case PairItems{}: 1
    case SetItems{}: 2
    case AttrItems{}: 3
    case PushItems{}: 4

def Parity(k: Shape,+n: U32) -> Data:
  match k:
    case PairItems{}: {U32.and(n,1) == 0 : U32}
    case AttrItems{}: {U32.and(n,1) == 1 : U32}
    case _: Unit

def left(k: Shape,+n: U32,+cap: Nat,+width: Word.WordWidth<cap>,parity: Parity(k,n)) -> {R.agg.left(kind(k),R.agg.count(kind(k),n)) == n : U32}:
  match k:
    case ArrayItems{}: {==}
    case PairItems{}:
      +q = U32.mul(U32.shr(n),2)
      Equal.trans(U32,q,U32.add(q,0),n,Equal.sym(U32,U32.add(q,0),q,Word.add_zero(q,cap,Word.width_of(cap,width))),
        Count.left_word(n,0,cap,width,parity))
    case SetItems{}: {==}
    case AttrItems{}: Count.left_word(n,1,cap,width,parity)
    case PushItems{}: {==}

def initial(xs: List<&2,V.V>,+k: U32,+j: U32,+n: U32,+len: U32,-stack: List<&1,R.Frame>,size: {n == W.count(xs) : U32},
    fit: N.le(Count.items(xs),U32.to_nat(len))) -> {R.agg.open(U32.is_eq(n,0),k,n,j,stack) == Walk.recur_state(xs,k,j,Nil{},stack) : R.St}:
  match xs:
    case Nil{}:
      %Equal.sym(U32,n,0,size) : {R.agg.open(U32.is_eq(_,0),k,_,j,stack) == Walk.recur_state(xs,k,j,Nil{},stack) : R.St}
      {==}
    case Con{+v,+t}:
      %Equal.sym(U32,n,W.count(xs),size) : {R.agg.open(U32.is_eq(_,0),k,_,j,stack) == Walk.recur_state(xs,k,j,Nil{},stack) : R.St}
      +word = W.count(xs)
      +neq : {U32.is_eq(word,0) == False{} : Bool} = (
        %Equal.sym(Bool,U32.is_eq(word,0),Nat.is_eq(U32.to_nat(word),0n),L.u32_is_eq_nat(word,0)) : {_ == False{} : Bool}
        %Equal.sym(Nat,U32.to_nat(word),1n+Count.items(t),Count.count(xs,len,fit)) : {Nat.is_eq(_,0n) == False{} : Bool}
        {==})
      %Equal.sym(Bool,U32.is_eq(word,0),False{},neq) : {R.agg.open(_,k,word,j,stack) == Walk.recur_state(xs,k,j,Nil{},stack) : R.St}
      {==}

def open(+k: Shape,+xs: List<&2,V.V>,+j: U32,+len: U32,+a: Tree.Tree<U32>,+cap: Nat,width: Word.WordWidth<cap>,-stack: List<&1,R.Frame>,
    +small: W.Count(kind(k),xs),parity: Parity(k,W.count(xs)),fit: N.le(Count.items(xs),U32.to_nat(len))) ->
    {R.agg.st(kind(k),j,stack,(D.Buf(len,a),R.Num{False{},0,R.agg.count(kind(k),W.count(xs)),True{}})) ==
      (D.Buf(len,a),Walk.recur_state(xs,kind(k),j,Nil{},stack)) : Path.Phase}:
  +n = R.agg.count(kind(k),W.count(xs))
  +q = R.len.of(R.Num{False{},0,n,True{}})
  %Equal.sym(U32,q,n,Num.unsigned_length(n,small)) :
    {(D.Buf(len,a),R.agg.nil(U32.is_eq(_,4294967295),kind(k),_,j,stack)) == (D.Buf(len,a),Walk.recur_state(xs,kind(k),j,Nil{},stack)) : Path.Phase}
  %Equal.sym(Bool,U32.is_eq(n,4294967295),False{},Blob.not_sentinel(n,4294967295,small,{==})) :
    {(D.Buf(len,a),R.agg.nil(_,kind(k),n,j,stack)) == (D.Buf(len,a),Walk.recur_state(xs,kind(k),j,Nil{},stack)) : Path.Phase}
  %Equal.sym(Bool,U32.is_eq(n,4294967294),False{},Blob.not_sentinel(n,4294967294,small,{==})) :
    {(D.Buf(len,a),R.agg.bad(_,kind(k),n,j,stack)) == (D.Buf(len,a),Walk.recur_state(xs,kind(k),j,Nil{},stack)) : Path.Phase}
  +m = R.agg.left(kind(k),n)
  Equal.cong(R.St,Path.Phase,s => (D.Buf(len,a),s),R.agg.open(U32.is_eq(m,0),kind(k),m,j,stack),Walk.recur_state(xs,kind(k),j,Nil{},stack),
    initial(xs,kind(k),j,m,len,stack,left(k,W.count(xs),cap,width,parity),fit))

def item(k: Shape,+s: U32,+e: U32,-b: Bytes.Bytes,-stack: List<&1,R.Frame>) ->
    {R.item(tag(k),s,e,b,stack) == R.agg.st(kind(k),U32.add(e,2),stack,R.num(b,s,e)) : Path.Phase}:
  match k:
    case ArrayItems{}: {==}
    case PairItems{}: {==}
    case SetItems{}: {==}
    case AttrItems{}: {==}
    case PushItems{}: {==}

def known(k: Shape) -> {R.known(tag(k)) == True{} : Bool}:
  match k:
    case ArrayItems{}: {==}
    case PairItems{}: {==}
    case SetItems{}: {==}
    case AttrItems{}: {==}
    case PushItems{}: {==}
