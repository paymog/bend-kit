import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./pause-proof.bend as Pause
import ./payload-prefix-proof.bend as Payload
import ../bytes/bytes.bend as Local
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def suffix(+prior: String,+pending: String,+width: Nat, room: N.le(String.length(pending),width)) ->
    {String.take(String.drop(prior ++ pending,String.length(prior)),width) == pending : String}:
  %Equal.sym(String,String.take(String.drop(prior ++ pending,String.length(prior)),width),
    Model.take_s(width,Lane.drop_s(String.length(prior),prior ++ pending)),Slice.window_bridge(prior ++ pending,String.length(prior),width)) : {_ == pending : String}
  %Equal.sym(String,Lane.drop_s(String.length(prior),prior ++ pending),pending,Model.drop_append_len(prior,pending)) :
    {Model.take_s(width,_) == pending : String}
  Model.take_past(width,pending,room)

def packed_suffix(+len: U32,+t: Tree.Tree<U32>,+end: U32,+width: U32,+prior: String,+pending: String,+limit: Nat,
    shape: {Local.canonical(Local.Bytes{len,Tree.reify(U32,t)}) == True{} : Bool},
    bound: N.lt(Nat.add(U32.to_nat(len),3n),limit), fits: N.le(limit,L.pow2(32n)),
    bytes: {Bytes.to_string(D.Buf(len,t)) == prior ++ pending : String},
    consumed: {U32.to_nat(end) == String.length(prior) : Nat},
    room: N.le(String.length(pending),U32.to_nat(width))) ->
    {Bytes.snd(Bytes.slice(D.Buf(len,t),end,width)) == Bytes.from_string(pending) : Bytes.Bytes}:
  +s = Bytes.to_string(D.Buf(len,t))
  +i = U32.to_nat(end)
  +n = U32.to_nat(width)
  %Equal.sym(Bytes.Bytes,Bytes.snd(Bytes.slice(D.Buf(len,t),end,width)),Bytes.from_string(String.take(String.drop(s,i),n)),
    Payload.copied(end,width,len,t,limit,shape,bound,fits)) : {_ == Bytes.from_string(pending) : Bytes.Bytes}
  %Equal.sym(String,s,prior ++ pending,bytes) : {Bytes.from_string(String.take(String.drop(_,i),n)) == Bytes.from_string(pending) : Bytes.Bytes}
  %Equal.sym(Nat,i,String.length(prior),consumed) :
    {Bytes.from_string(String.take(String.drop(prior ++ pending,_),n)) == Bytes.from_string(pending) : Bytes.Bytes}
  Equal.cong(String,Bytes.Bytes,x => Bytes.from_string(x),String.take(String.drop(prior ++ pending,String.length(prior)),n),pending,suffix(prior,pending,n,room))

def after_reply(+old_pos: U32,+end: U32,+len: U32,+t: Tree.Tree<U32>,+prior: String,+pending: String,+limit: Nat,
    -v: R.Val,-chunk: Bytes.Bytes,
    nonempty: {U32.is_zero(end) == False{} : Bool},
    shape: {Local.canonical(Local.Bytes{len,Tree.reify(U32,t)}) == True{} : Bool},
    bound: N.lt(Nat.add(U32.to_nat(len),3n),limit), fits: N.le(limit,L.pow2(32n)),
    bytes: {Bytes.to_string(D.Buf(len,t)) == prior ++ pending : String},
    consumed: {U32.to_nat(end) == String.length(prior) : Nat},
    room: N.le(String.length(pending),U32.to_nat(4294967295))) ->
    {R.feed(Pause.reader_of(R.next.of(old_pos,(D.Buf(len,t),R.SOk{v,end}))),chunk) ==
      R.Reader{Bytes.append(Bytes.from_string(pending),chunk),0,R.SHead{0,Nil{}}} : R.Reader}:
  -before = Bytes.snd(Bytes.slice(D.Buf(len,t),end,4294967295))
  %Equal.sym(R.Reader,R.feed(Pause.reader_of(R.next.of(old_pos,(D.Buf(len,t),R.SOk{v,end}))),chunk),
    R.Reader{Bytes.append(before,chunk),0,R.SHead{0,Nil{}}},Pause.compact_after_reply(old_pos,end,D.Buf(len,t),v,chunk,nonempty)) :
    {_ == R.Reader{Bytes.append(Bytes.from_string(pending),chunk),0,R.SHead{0,Nil{}}} : R.Reader}
  Equal.cong(Bytes.Bytes,R.Reader,s => R.Reader{Bytes.append(s,chunk),0,R.SHead{0,Nil{}}},before,Bytes.from_string(pending),
    packed_suffix(len,t,end,4294967295,prior,pending,limit,shape,bound,fits,bytes,consumed,room))

# The same suffix replacement applies when next has already parked in a line
# or a blob. In those cases feed also rebases the saved cursors and stack.
def feed_pending(+pos: U32,+len: U32,+t: Tree.Tree<U32>,+prior: String,+pending: String,+limit: Nat,
    -state: R.St,-chunk: Bytes.Bytes,
    nonempty: {U32.is_zero(pos) == False{} : Bool},
    shape: {Local.canonical(Local.Bytes{len,Tree.reify(U32,t)}) == True{} : Bool},
    bound: N.lt(Nat.add(U32.to_nat(len),3n),limit), fits: N.le(limit,L.pow2(32n)),
    bytes: {Bytes.to_string(D.Buf(len,t)) == prior ++ pending : String},
    consumed: {U32.to_nat(pos) == String.length(prior) : Nat},
    room: N.le(String.length(pending),U32.to_nat(4294967295))) ->
    {R.feed(R.Reader{D.Buf(len,t),pos,state},chunk) ==
      R.Reader{Bytes.append(Bytes.from_string(pending),chunk),0,R.state.shift(state,pos)} : R.Reader}:
  %Equal.sym(Bool,U32.is_zero(pos),False{},nonempty) :
    {R.feed.at(_,D.Buf(len,t),pos,state,chunk) ==
      R.Reader{Bytes.append(Bytes.from_string(pending),chunk),0,R.state.shift(state,pos)} : R.Reader}
  Equal.cong(Bytes.Bytes,R.Reader,s => R.Reader{Bytes.append(s,chunk),0,R.state.shift(state,pos)},
    Bytes.snd(Bytes.slice(D.Buf(len,t),pos,4294967295)),Bytes.from_string(pending),
    packed_suffix(len,t,pos,4294967295,prior,pending,limit,shape,bound,fits,bytes,consumed,room))
