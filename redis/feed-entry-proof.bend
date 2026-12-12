import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./driver-rebase-proof.bend as Driver
import ./state-view-proof.bend as View
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as Packed
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def appended(+n: U32,+t: Tree.Tree<U32>,+m: U32,+chunk: Tree.Tree<U32>) -> Bytes.Bytes:
  D.Buf(U32.add(n,m),Packed.append(n,t,m,chunk))

def shifted(s: View.State,+cut: U32) -> View.State:
  match s:
    case View.Head{i,stack}: View.Head{U32.sub(i,cut),stack}
    case View.Line{t,i,scan,stack}: View.Line{t,U32.sub(i,cut),U32.sub(scan,cut),stack}
    case View.Blob{k,n,i,stack}: View.Blob{k,n,U32.sub(i,cut),stack}
    case _: View.BadState{}

def FeedPhase(s: View.State) -> Data:
  match s:
    case View.Head{i,stack}: Unit
    case View.Line{t,i,scan,stack}: Unit
    case View.Blob{k,n,i,stack}: Unit
    case View.BadState{}: Unit
    case _: Empty

def feed_shift(+s: View.State,+cut: U32,h: FeedPhase(s)) ->
    {R.state.shift(View.state(s),cut) == View.state(shifted(s,cut)) : R.St}:
  match s:
    case View.Head{i,stack}: {==}
    case View.Line{t,i,scan,stack}: {==}
    case View.Blob{k,n,i,stack}: {==}
    case View.BadState{}: {==}
    case View.Ok{v,i}: {==}
    case View.DoneState{v,i,stack}: {==}
    case View.MoreState{}: {==}
    case View.WaitState{s1}: {==}

def driver_shift(+s: View.State,+cut: U32,h: FeedPhase(s)) ->
    {Driver.shifted(View.state(s),cut) == View.state(shifted(s,cut)) : R.St}:
  match s:
    case View.Head{i,stack}: {==}
    case View.Line{t,i,scan,stack}: {==}
    case View.Blob{k,n,i,stack}: {==}
    case View.BadState{}: {==}
    case View.Ok{v,i}: Empty.absurd({Driver.shifted(View.state(s),cut) == View.state(shifted(s,cut)) : R.St},h)
    case View.DoneState{v,i,stack}: Empty.absurd({Driver.shifted(View.state(s),cut) == View.state(shifted(s,cut)) : R.St},h)
    case View.MoreState{}: Empty.absurd({Driver.shifted(View.state(s),cut) == View.state(shifted(s,cut)) : R.St},h)
    case View.WaitState{s1}: Empty.absurd({Driver.shifted(View.state(s),cut) == View.state(shifted(s,cut)) : R.St},h)

def packed(+n: U32,+t: Tree.Tree<U32>,+m: U32,+chunk: Tree.Tree<U32>,+s: View.State) ->
    {R.feed(R.Reader{D.Buf(n,t),0,View.state(s)},D.Buf(m,chunk)) == R.Reader{appended(n,t,m,chunk),0,View.state(s)} : R.Reader}:
  Equal.cong(Bytes.Bytes,R.Reader,b => R.Reader{b,0,View.state(s)},Bytes.append(D.Buf(n,t),D.Buf(m,chunk)),appended(n,t,m,chunk),
    Hub.append_bridge(n,t,m,chunk))

def sliced(+n: U32,+t: Tree.Tree<U32>,+m: U32,+chunk: Tree.Tree<U32>,+pos: U32,+s: View.State,+width: U32,
    exact: {Bytes.snd(Bytes.slice(D.Buf(n,t),pos,4294967295)) == D.Buf(Slice.slice_count(pos,width,n),Slice.slice_tree(pos,width,n,t)) : Bytes.Bytes},
    +nonzero: {U32.is_zero(pos) == False{} : Bool},phase: FeedPhase(s)) ->
    {R.feed(R.Reader{D.Buf(n,t),pos,View.state(s)},D.Buf(m,chunk)) ==
      R.Reader{appended(Slice.slice_count(pos,width,n),Slice.slice_tree(pos,width,n,t),m,chunk),0,View.state(shifted(s,pos))} : R.Reader}:
  +nn = Slice.slice_count(pos,width,n)
  +tt = Slice.slice_tree(pos,width,n,t)
  -out = appended(nn,tt,m,chunk)
  %Equal.sym(Bool,U32.is_zero(pos),False{},nonzero) :
    {R.feed.at(_,D.Buf(n,t),pos,View.state(s),D.Buf(m,chunk)) == R.Reader{out,0,View.state(shifted(s,pos))} : R.Reader}
  %Equal.sym(Bytes.Bytes,Bytes.snd(Bytes.slice(D.Buf(n,t),pos,4294967295)),D.Buf(nn,tt),exact) :
    {R.Reader{Bytes.append(_,D.Buf(m,chunk)),0,R.state.shift(View.state(s),pos)} == R.Reader{out,0,View.state(shifted(s,pos))} : R.Reader}
  %Equal.sym(R.St,R.state.shift(View.state(s),pos),View.state(shifted(s,pos)),feed_shift(s,pos,phase)) :
    {R.Reader{Bytes.append(D.Buf(nn,tt),D.Buf(m,chunk)),0,_} == R.Reader{out,0,View.state(shifted(s,pos))} : R.Reader}
  packed(nn,tt,m,chunk,shifted(s,pos))
