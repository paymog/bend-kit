import Base
import ./cursor-proof.bend as K
import ./feed-proof.bend as F
import ../bytes/bytes.bend as Local
import ../bytes/buffer-contract.bend as Laws
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/append-proof.bend as P
import ../bytes/hub-proof.bend as H
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Chunks() -> Data: List<&2, +Sigma<U32,_ => T.Tree<U32>>>

def wire(xs: Chunks()) -> List<&1,B.Bytes>:
  match xs:
    case Nil{}: Nil{}
    case Con{Tuple{n,t},rest}: Con{K.bytes(n,t),wire(rest)}

def cat_tree(xs: Chunks(),+dst: T.Tree<U32>,+at: U32) -> T.Tree<U32>:
  match xs:
    case Nil{}: dst
    case Con{Tuple{+n,t},rest}: cat_tree(rest,P.copy(n,t,dst,0,at),U32.add(at,n))

def total(+xs: Chunks(),+at: U32) -> {B.concat.total(wire(xs),at) == (wire(xs),Buffer.tsum(xs,at)) : List<&1,B.Bytes> & U32}:
  match xs:
    case Nil{}: {==}
    case Con{Tuple{+n,+t},+rest}:
      %Equal.sym(List<&1,B.Bytes> & U32,B.concat.total(wire(rest),U32.add(at,n)),(wire(rest),Buffer.tsum(rest,U32.add(at,n))),total(rest,U32.add(at,n))) :
        {B.concat.total.con(K.bytes(n,t),_) == (wire(xs),Buffer.tsum(xs,at)) : List<&1,B.Bytes> & U32}
      {==}

def hub_go(xs: Chunks(),+dst: T.Tree<U32>,+at: U32) -> {B.concat.go(wire(xs),T.reify(U32,dst),at) == T.reify(U32,cat_tree(xs,dst,at)) : Array<U32>}:
  match xs:
    case Nil{}: {==}
    case Con{Tuple{+n,+t},+rest}:
      +next = P.copy(n,t,dst,0,at)
      %Equal.sym(Array<U32> & Array<U32>,B.copy(n,T.reify(U32,t),T.reify(U32,dst),0,at),(T.reify(U32,t),T.reify(U32,next)),H.copy_bridge(n,t,dst,0,at)) :
        {B.concat.go(wire(rest),B.dst(_),U32.add(at,n)) == T.reify(U32,cat_tree(rest,next,U32.add(at,n))) : Array<U32>}
      hub_go(rest,next,U32.add(at,n))

def local_go(xs: Chunks(),+dst: T.Tree<U32>,+at: U32) -> {Local.concat.go(Buffer.rl(xs),T.reify(U32,dst),at) == T.reify(U32,cat_tree(xs,dst,at)) : Array<U32>}:
  match xs:
    case Nil{}: {==}
    case Con{Tuple{+n,+t},+rest}:
      +next = P.copy(n,t,dst,0,at)
      %Equal.sym(Array<U32> & Array<U32>,Local.copy(n,T.reify(U32,t),T.reify(U32,dst),0,at),(T.reify(U32,t),T.reify(U32,next)),P.copy_bridge(n,t,dst,0,at)) :
        {Local.concat.go(Buffer.rl(rest),Local.dst(_),U32.add(at,n)) == T.reify(U32,cat_tree(rest,next,U32.add(at,n))) : Array<U32>}
      local_go(rest,next,U32.add(at,n))

def count(+xs: Chunks()) -> U32: Buffer.tsum(xs,0)
def tree(+xs: Chunks()) -> T.Tree<U32>: cat_tree(xs,P.alloc(count(xs)),0)

def concat(+xs: Chunks()) -> {B.concat(wire(xs)) == K.bytes(count(xs),tree(xs)) : B.Bytes}:
  +n = count(xs)
  %Equal.sym(List<&1,B.Bytes> & U32,B.concat.total(wire(xs),0),(wire(xs),n),total(xs,0)) : {B.concat.of(_) == K.bytes(n,tree(xs)) : B.Bytes}
  %H.alloc.model(n) : {B.Bytes{n,B.concat.go(wire(xs),_,0)} == K.bytes(n,tree(xs)) : B.Bytes}
  Equal.cong(Array<U32>,B.Bytes,x => B.Bytes{n,x},B.concat.go(wire(xs),T.reify(U32,P.alloc(n)),0),T.reify(U32,tree(xs)),hub_go(xs,P.alloc(n),0))

def local_concat(+xs: Chunks()) -> {Local.concat(Buffer.rl(xs)) == Local.Bytes{count(xs),T.reify(U32,tree(xs))} : Local.Bytes}:
  +n = count(xs)
  %Equal.sym(List<&1,Local.Bytes> & U32,Local.concat.total(Buffer.rl(xs),0),(Buffer.rl(xs),n),Buffer.concat_total(xs,0)) :
    {Local.concat.of(_) == Local.Bytes{n,T.reify(U32,tree(xs))} : Local.Bytes}
  %P.fresh_bridge(Local.depth(Local.words(n))) : {Local.Bytes{n,Local.concat.go(Buffer.rl(xs),_,0)} == Local.Bytes{n,T.reify(U32,tree(xs))} : Local.Bytes}
  Equal.cong(Array<U32>,Local.Bytes,x => Local.Bytes{n,x},Local.concat.go(Buffer.rl(xs),T.reify(U32,P.alloc(n)),0),T.reify(U32,tree(xs)),local_go(xs,P.alloc(n),0))

def close(+xs: Chunks(),+lim: Nat,+all: {U32.to_nat(count(xs)) == Laws.total(Buffer.rl(xs)) : Nat},
  +room: N.lt(Nat.add(Laws.total(Buffer.rl(xs)),3n),lim),+cap: N.le(lim,L.pow2(32n)),
  done: {Local.to_string(Local.concat(Buffer.rl(xs))) == Laws.cat(Buffer.rl(xs)) : String} & {Local.canonical(Local.concat(Buffer.rl(xs))) == True{} : Bool}) ->
  K.Store<count(xs),tree(xs),lim> & {F.octets(count(xs),tree(xs)) == Laws.cat(Buffer.rl(xs)) : String}:
  (view,canon) = done
  +n = count(xs)
  +t = tree(xs)
  -x : Local.Bytes = Local.Bytes{n,T.reify(U32,t)}
  +sz : N.lt(Nat.add(U32.to_nat(n),3n),lim) = (%Equal.sym(Nat,U32.to_nat(n),Laws.total(Buffer.rl(xs)),all) : N.lt(Nat.add(_,3n),lim); room)
  (K.Store{(%local_concat(xs) : {Local.canonical(_) == True{} : Bool}; canon),sz,cap},
    Equal.trans(String,F.octets(n,t),Local.to_string(x),Laws.cat(Buffer.rl(xs)),H.to_string.same(n,t),(%local_concat(xs) : {Local.to_string(_) == Laws.cat(Buffer.rl(xs)) : String}; view)))

def proven(+xs: Chunks(),+lim: Nat,valid: Laws.all_canonical(Buffer.rl(xs)),+room: N.lt(Nat.add(Laws.total(Buffer.rl(xs)),3n),lim),+cap: N.le(lim,L.pow2(32n))) ->
  K.Store<count(xs),tree(xs),lim> & {F.octets(count(xs),tree(xs)) == Laws.cat(Buffer.rl(xs)) : String}:
  +n = Laws.total(Buffer.rl(xs))
  +small = N.lt_of_le_of_lt(n,Nat.add(n,3n),lim,N.le_add_right(n,3n),room)
  close(xs,lim,Buffer.tsum_nat(xs,0,lim,cap,small),room,cap,Buffer.concat_tree(xs,lim,valid,room,cap))
