import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./decoder-entry-proof.bend as Entry
import ./blob-rebase-proof.bend as Compact
import ./blob-prefix-proof.bend as Blob
import ./driver-rebase-proof.bend as Driver
import ./ready-rebase-proof.bend as Ready
import ./ready-append-proof.bend as Append
import ./transition-rebase-proof.bend as Step
import ./depth-bound-proof.bend as Depth
import ./rebase-resume-proof.bend as Run
import ./feed-slice-proof.bend as S
import ./feed-entry-proof.bend as Feed
import ./trace-buffer-proof.bend as B
import ./state-view-proof.bend as View
import ./stream-trace.bend as Trace
import ../bytes/slice-proof.bend as Slice
import ../bytes/lane-proof.bend as Lane
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def n(+pos: U32,+w: U32,+len: U32) -> U32:
  Slice.slice_count(pos,w,len)

def t(+pos: U32,+w: U32,+len: U32,+a: Tree.Tree<U32>) -> Tree.Tree<U32>:
  Slice.slice_tree(pos,w,len,a)

def cut_at(+pos: U32,+w: U32,+len: U32,+a: Tree.Tree<U32>) -> Bytes.Bytes:
  D.Buf(n(pos,w,len),t(pos,w,len,a))

def proof(+pos: U32,+w: U32,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,valid: B.Valid<len,a,limit>,
    fits: N.le(limit,L.pow2(32n)),room: N.le(U32.to_nat(len),U32.to_nat(w))) ->
    Compact.Compacted<len,a,n(pos,w,len),t(pos,w,len,a),S.prior(pos,len,a),limit>:
  B.Valid{ca,sa} = valid
  S.split(pos,w,len,a,limit,ca,sa,fits,room)

def valid(+pos: U32,+w: U32,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,
    h: Compact.Compacted<len,a,n(pos,w,len),t(pos,w,len,a),S.prior(pos,len,a),limit>) -> B.Valid<n(pos,w,len),t(pos,w,len,a),limit>:
  Compact.Compacted{ca,cb,sa,sb,fits,joined} = h
  B.Valid{cb,sb}

def prefix(+pos: U32,+len: U32,+t0: Tree.Tree<U32>,+limit: Nat,h: B.Valid<len,t0,limit>,fits: N.le(limit,L.pow2(32n)),
    inside: N.le(U32.to_nat(pos),U32.to_nat(len))) -> {U32.to_nat(pos) == String.length(S.prior(pos,len,t0)) : Nat}:
  B.Valid{ca,sa} = h
  S.prior_length(pos,len,t0,limit,Blob.shape(len,t0,ca),sa,fits,inside)

def width_plus(+pos: U32,+w: U32,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,
    orig: B.Valid<len,a,limit>,out: B.Valid<n(pos,w,len),t(pos,w,len,a),limit>,+fits: N.le(limit,L.pow2(32n)),
    before: {U32.to_nat(pos) == String.length(S.prior(pos,len,a)) : Nat},
    h: Compact.Compacted<len,a,n(pos,w,len),t(pos,w,len,a),S.prior(pos,len,a),limit>) ->
    {U32.to_nat(len) == Nat.add(U32.to_nat(pos),U32.to_nat(n(pos,w,len))) : Nat}:
  Compact.Compacted{ca,cb,sa,sb,f,u} = h
  +len1 = n(pos,w,len)
  +t1 = t(pos,w,len,a)
  Run.extent(B.Text(len,a),B.Text(len1,t1),S.prior(pos,len,a),U32.to_nat(len),U32.to_nat(len1),U32.to_nat(pos),
    B.length(len,a,limit,orig,fits),B.length(len1,t1,limit,out,fits),u,before)

def suffix_match(+i: Nat,+old: String,+full: String,+tail: String,+left: String,+right: String,
    joined: {full == old ++ tail : String},inside: N.le(i,String.length(old)),
    +l: {left == Lane.drop_s(i,old) : String},+r: {right == Lane.drop_s(i,full) : String}) -> {right == left ++ tail : String}:
  %Equal.sym(String,right,Lane.drop_s(i,full),r) : {_ == left ++ tail : String}
  %Equal.sym(String,left,Lane.drop_s(i,old),l) : {Lane.drop_s(i,full) == _ ++ tail : String}
  Equal.trans(String,Lane.drop_s(i,full),Lane.drop_s(i,old ++ tail),Lane.drop_s(i,old) ++ tail,
    Equal.cong(String,String,s => Lane.drop_s(i,s),full,old ++ tail,joined),S.drop_append_short(i,old,tail,inside))

def linked_tail(+pos: U32,+w: U32,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    +va: B.Valid<old,a,limit>,vb: B.Valid<len,b,limit>,+fits: N.le(limit,L.pow2(32n)),
    inside: N.le(U32.to_nat(pos),U32.to_nat(old)),ra: N.le(U32.to_nat(old),U32.to_nat(w)),rb: N.le(U32.to_nat(len),U32.to_nat(w)),
    eq: {B.Text(len,b) == B.Text(old,a) ++ tail : String}) ->
    {B.Text(n(pos,w,len),t(pos,w,len,b)) == B.Text(n(pos,w,old),t(pos,w,old,a)) ++ tail : String}:
  B.Valid{ca,sa} = va
  B.Valid{cb,sb} = vb
  +i = U32.to_nat(pos)
  +pa = B.Text(old,a)
  +pb = B.Text(len,b)
  +len_eq = B.length(old,a,limit,va,fits)
  bound : N.le(i,String.length(pa)) = (%Equal.sym(Nat,String.length(pa),U32.to_nat(old),len_eq) : N.le(i,_); inside)
  suffix_match(i,pa,pb,tail,B.Text(n(pos,w,old),t(pos,w,old,a)),B.Text(n(pos,w,len),t(pos,w,len,b)),eq,bound,
    S.remaining(pos,old,w,a,limit,ca,sa,fits,ra),S.remaining(pos,len,w,b,limit,cb,sb,fits,rb))

def at(+s: View.State,+pos: U32,+w: U32,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,
    +valid0: B.Valid<len,a,limit>,+valid1: B.Valid<n(pos,w,len),t(pos,w,len,a),limit>,+fits: N.le(limit,L.pow2(32n)),
    +inside: N.le(U32.to_nat(pos),U32.to_nat(len)),+h: Compact.Compacted<len,a,n(pos,w,len),t(pos,w,len,a),S.prior(pos,len,a),limit>,
    +ready: Step.Ready(View.state(s),len,pos),+depth: Depth.DepthBound(View.state(s),pos),phase: Feed.FeedPhase(s),width: N.lt(2n,limit)) ->
    {Driver.buffer_shift(cut_at(pos,w,len,a),R.run.state(Entry.next_fuel(len),(D.Buf(len,a),View.state(s))),pos) ==
      R.run.state(Entry.next_fuel(n(pos,w,len)),(cut_at(pos,w,len,a),View.state(Feed.shifted(s,pos)))) : Bytes.Bytes & R.St}:
  +len1 = n(pos,w,len)
  +t1 = t(pos,w,len,a)
  +offset = prefix(pos,len,a,limit,valid0,fits,inside)
  %Feed.driver_shift(s,pos,phase) :
    {Driver.buffer_shift(cut_at(pos,w,len,a),R.run.state(Entry.next_fuel(len),(D.Buf(len,a),View.state(s))),pos) ==
      R.run.state(Entry.next_fuel(len1),(cut_at(pos,w,len,a),_)) : Bytes.Bytes & R.St}
  Run.run(s,len,a,len1,t1,pos,S.prior(pos,len,a),limit,h,offset,width,ready,depth)

def physical(+pos: U32,+w: U32,+len: U32,+a: Tree.Tree<U32>,eq: {w == 4294967295 : U32}) ->
    {Bytes.snd(Bytes.slice(D.Buf(len,a),pos,4294967295)) == cut_at(pos,w,len,a) : Bytes.Bytes}:
  -p = Bytes.snd(Bytes.slice(D.Buf(len,a),pos,4294967295))
  -q = Bytes.snd(Bytes.slice(D.Buf(len,a),pos,w))
  Equal.trans(Bytes.Bytes,p,q,cut_at(pos,w,len,a),
    Equal.cong(U32,Bytes.Bytes,width => Bytes.snd(Bytes.slice(D.Buf(len,a),pos,width)),4294967295,w,Equal.sym(U32,w,4294967295,eq)),
    Equal.cong(Bytes.Bytes & Bytes.Bytes,Bytes.Bytes,Bytes.snd,Bytes.slice(D.Buf(len,a),pos,w),
      (D.Buf(len,a),cut_at(pos,w,len,a)),Hub.slice_bridge(len,a,pos,w)))

def native(+s: View.State,+pos: U32,+w: U32,+len: U32,+a: Tree.Tree<U32>,nonzero: {U32.is_zero(pos) == False{} : Bool},
    at_width: {w == 4294967295 : U32},phase: Feed.FeedPhase(s)) ->
    {Trace.compact(R.Reader{D.Buf(len,a),pos,View.state(s)}) == R.Reader{cut_at(pos,w,len,a),0,View.state(Feed.shifted(s,pos))} : R.Reader}:
  %Equal.sym(Bool,U32.is_zero(pos),False{},nonzero) :
    {Trace.compact_at(_,D.Buf(len,a),pos,View.state(s)) == R.Reader{cut_at(pos,w,len,a),0,View.state(Feed.shifted(s,pos))} : R.Reader}
  %Equal.sym(Bytes.Bytes,Bytes.snd(Bytes.slice(D.Buf(len,a),pos,4294967295)),cut_at(pos,w,len,a),physical(pos,w,len,a,at_width)) :
    {R.Reader{_,0,R.state.shift(View.state(s),pos)} == R.Reader{cut_at(pos,w,len,a),0,View.state(Feed.shifted(s,pos))} : R.Reader}
  Equal.cong(R.St,R.Reader,p => R.Reader{cut_at(pos,w,len,a),0,p},R.state.shift(View.state(s),pos),View.state(Feed.shifted(s,pos)),Feed.feed_shift(s,pos,phase))
