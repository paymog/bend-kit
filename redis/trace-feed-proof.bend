import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./blob-prefix-proof.bend as Blob
import ./blob-rebase-proof.bend as Compact
import ./driver-rebase-proof.bend as Driver
import ./ready-append-proof.bend as Append
import ./transition-rebase-proof.bend as Step
import ./ready-rebase-proof.bend as Shift
import ./depth-bound-proof.bend as Depth
import ./feed-entry-proof.bend as F
import ./feed-slice-proof.bend as Slice
import ./trace-buffer-proof.bend as B
import ./trace-compact-proof.bend as C
import ./trace-invariant-proof.bend as I
import ./state-view-proof.bend as V
import ./stream-trace.bend as T
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def transport(-a: R.Reader,-b: R.Reader,-x: R.Reader,-y: R.Reader,+tail: String,+limit: Nat,
    e: {a == x : R.Reader},f: {b == y : R.Reader},h: I.Aligned<x,y,tail,limit>) -> I.Aligned<a,b,tail,limit>:
  %Equal.sym(R.Reader,a,x,e) : I.Aligned<_,b,tail,limit>
  %Equal.sym(R.Reader,b,y,f) : I.Aligned<x,_,tail,limit>
  h

def append_ready(+s: V.State,+old: U32,+new: U32,+cut: U32,h: I.Phase<s,old,cut>,le: N.le(U32.to_nat(old),U32.to_nat(new))) ->
    I.Phase<s,new,cut>:
  I.Phase{ready,depth,live} = h
  I.Phase{Append.valid(V.state(s),old,new,cut,le,ready),depth,live}

def appended(+old: U32,+a: Tree.Tree<U32>,+m: U32,+b: Tree.Tree<U32>,+len: U32,+whole: Tree.Tree<U32>,+s: V.State,+q: V.State,+tail: String,+limit: Nat,
    vw: B.Valid<len,whole,limit>,pa: I.Phase<s,old,0>,pw: I.Phase<q,len,0>,
    joined: {B.Text(len,whole) == B.Text(old,a) ++ (B.Text(m,b) ++ tail) : String},same: I.Same(s,q,len,whole),
    delta: Blob.Extension<old,a,U32.add(old,m),Packed.append(old,a,m,b),B.Text(m,b),limit>) ->
    I.Aligned<R.feed(I.Reader(s,old,a,0),D.Buf(m,b)),I.Reader(q,len,whole,0),tail,limit>:
  Blob.Extension{ca,cb,sa,sb,fits,le,at} = delta
  +next = U32.add(old,m)
  +words = Packed.append(old,a,m,b)
  +x = B.Text(old,a)
  +y = B.Text(m,b)
  +z = B.Text(next,words)
  transport(R.feed(I.Reader(s,old,a,0),D.Buf(m,b)),I.Reader(q,len,whole,0),I.Reader(s,next,words,0),I.Reader(q,len,whole,0),tail,limit,
    F.packed(old,a,m,b,s),{==},I.aligned(next,words,len,whole,0,s,q,tail,limit,B.Valid{cb,sb},vw,N.zero_le(U32.to_nat(next)),
      append_ready(s,old,next,0,pa,le),pw,B.after_append(x,y,tail,B.Text(len,whole),z,joined,at),same))

def append(+old: U32,+a: Tree.Tree<U32>,+m: U32,+b: Tree.Tree<U32>,+len: U32,+whole: Tree.Tree<U32>,+s: V.State,+q: V.State,+tail: String,+limit: Nat,
    +va: B.Valid<old,a,limit>,+vb: B.Valid<m,b,limit>,+vw: B.Valid<len,whole,limit>,+fits: N.le(limit,L.pow2(32n)),
    pa: I.Phase<s,old,0>,pw: I.Phase<q,len,0>,+joined: {B.Text(len,whole) == B.Text(old,a) ++ (B.Text(m,b) ++ tail) : String},
    same: I.Same(s,q,len,whole)) -> I.Aligned<R.feed(I.Reader(s,old,a,0),D.Buf(m,b)),I.Reader(q,len,whole,0),tail,limit>:
  appended(old,a,m,b,len,whole,s,q,tail,limit,vw,pa,pw,joined,same,B.append(old,a,m,b,len,whole,tail,limit,va,vb,vw,fits,joined))

def phase_shift(+s: V.State,+pos: U32,h: F.FeedPhase(s)) -> F.FeedPhase(F.shifted(s,pos)):
  match s:
    case V.Head{i,xs}: Unit{}
    case V.Line{t,i,p,xs}: Unit{}
    case V.Blob{k,n,i,xs}: Unit{}
    case V.BadState{}: Unit{}
    case V.Ok{v,i}: Unit{}
    case V.DoneState{v,i,xs}: Unit{}
    case V.MoreState{}: Unit{}
    case V.WaitState{s1}: Unit{}

def exact_phase(+s: V.State,+pos: U32,+n: U32,ready: Step.Ready(Driver.shifted(V.state(s),pos),n,0),
    depth: Depth.DepthBound(Driver.shifted(V.state(s),pos),0),+phase: F.FeedPhase(s)) -> I.Phase<F.shifted(s,pos),n,0>:
  +eq = F.driver_shift(s,pos,phase)
  r : Step.Ready(V.state(F.shifted(s,pos)),n,0) = (%eq : Step.Ready(_,n,0); ready)
  d : Depth.DepthBound(V.state(F.shifted(s,pos)),0) = (%eq : Depth.DepthBound(_,0); depth)
  I.Phase{r,d,phase_shift(s,pos,phase)}

def shift_phase(+s: V.State,+pos: U32,+old: U32,+new: U32,h: I.Phase<s,old,pos>,
    length: {U32.to_nat(old) == Nat.add(U32.to_nat(pos),U32.to_nat(new)) : Nat}) -> I.Phase<F.shifted(s,pos),new,0>:
  I.Phase{+ready,+depth,+live} = h
  exact_phase(s,pos,new,Shift.ready(V.state(s),old,new,pos,ready,length),Shift.depth(V.state(s),old,pos,ready,depth),live)

def compact_run(+s: V.State,+pos: U32,+w: U32,+len: U32,+a: Tree.Tree<U32>,+limit: Nat,
    +v0: B.Valid<len,a,limit>,+v1: B.Valid<C.n(pos,w,len),C.t(pos,w,len,a),limit>,
    +fits: N.le(limit,L.pow2(32n)),inside: N.le(U32.to_nat(pos),U32.to_nat(len)),
    h: Compact.Compacted<len,a,C.n(pos,w,len),C.t(pos,w,len,a),Slice.prior(pos,len,a),limit>,
    phase: I.Phase<s,len,pos>,width: N.lt(2n,limit)) ->
    {Driver.buffer_shift(C.cut_at(pos,w,len,a),I.Run(s,len,a),pos) == I.Run(F.shifted(s,pos),C.n(pos,w,len),C.t(pos,w,len,a)) : Bytes.Bytes & R.St}:
  I.Phase{ready,depth,live} = phase
  C.at(s,pos,w,len,a,limit,v0,v1,fits,inside,h,ready,depth,live,width)

def compact_agrees(+s: V.State,+q: V.State,+pos: U32,+w: U32,+len: U32,+a: Tree.Tree<U32>,same: I.Same(s,q,len,a),
    ea: {Driver.buffer_shift(C.cut_at(pos,w,len,a),I.Run(s,len,a),pos) == I.Run(F.shifted(s,pos),C.n(pos,w,len),C.t(pos,w,len,a)) : Bytes.Bytes & R.St},
    eb: {Driver.buffer_shift(C.cut_at(pos,w,len,a),I.Run(q,len,a),pos) == I.Run(F.shifted(q,pos),C.n(pos,w,len),C.t(pos,w,len,a)) : Bytes.Bytes & R.St}) ->
    I.Same(F.shifted(s,pos),F.shifted(q,pos),C.n(pos,w,len),C.t(pos,w,len,a)):
  +n = C.n(pos,w,len)
  +b = C.t(pos,w,len,a)
  -l = Driver.buffer_shift(C.cut_at(pos,w,len,a),I.Run(s,len,a),pos)
  -r = Driver.buffer_shift(C.cut_at(pos,w,len,a),I.Run(q,len,a),pos)
  -x = I.Run(F.shifted(s,pos),n,b)
  -y = I.Run(F.shifted(q,pos),n,b)
  Equal.trans(Bytes.Bytes & R.St,x,l,y,Equal.sym(Bytes.Bytes & R.St,l,x,ea),
    Equal.trans(Bytes.Bytes & R.St,l,r,y,Equal.cong(Bytes.Bytes & R.St,Bytes.Bytes & R.St,
      p => Driver.buffer_shift(C.cut_at(pos,w,len,a),p,pos),I.Run(s,len,a),I.Run(q,len,a),same),eb))

def reached(+s: V.State,+pos: U32,+len: U32,phase: I.Phase<s,len,pos>) -> F.FeedPhase(s):
  I.Phase{ready,depth,live} = phase
  live

def compacted(+old: U32,+a: Tree.Tree<U32>,+m: U32,+b: Tree.Tree<U32>,+len: U32,+whole: Tree.Tree<U32>,+pos: U32,+s: V.State,+q: V.State,
    +w: U32,+tail: String,+limit: Nat,+va: B.Valid<old,a,limit>,+vb: B.Valid<m,b,limit>,+vw: B.Valid<len,whole,limit>,
    +fits: N.le(limit,L.pow2(32n)),+width: N.lt(2n,limit),+nonzero: {U32.is_zero(pos) == False{} : Bool},+at_width: {w == 4294967295 : U32},
    +inside: N.le(U32.to_nat(pos),U32.to_nat(old)),+pa: I.Phase<s,old,pos>,+pq: I.Phase<q,len,pos>,
    +joined: {B.Text(len,whole) == B.Text(old,a) ++ (B.Text(m,b) ++ tail) : String},same: I.Same(s,q,len,whole),
    +ha: Compact.Compacted<old,a,C.n(pos,w,old),C.t(pos,w,old,a),Slice.prior(pos,old,a),limit>,
    +hq: Compact.Compacted<len,whole,C.n(pos,w,len),C.t(pos,w,len,whole),Slice.prior(pos,len,whole),limit>) ->
    I.Aligned<R.feed(I.Reader(s,old,a,pos),D.Buf(m,b)),T.compact(I.Reader(q,len,whole,pos)),tail,limit>:
  +n = C.n(pos,w,old)
  +aa = C.t(pos,w,old,a)
  +nn = C.n(pos,w,len)
  +ww = C.t(pos,w,len,whole)
  +c = F.shifted(s,pos)
  +d = F.shifted(q,pos)
  +v0 = C.valid(pos,w,old,a,limit,ha)
  +v1 = C.valid(pos,w,len,whole,limit,hq)
  +suffix = B.Text(m,b) ++ tail
  +grow = Blob.increasing(old,a,len,whole,suffix,limit,B.extension(old,a,len,whole,suffix,limit,va,vw,fits,joined))
  +inside1 = N.le_trans(U32.to_nat(pos),U32.to_nat(old),U32.to_nat(len),inside,grow)
  eq : I.Same(c,d,nn,ww) = compact_agrees(s,q,pos,w,len,whole,same,
    compact_run(s,pos,w,len,whole,limit,vw,v1,fits,inside1,hq,append_ready(s,old,len,pos,pa,grow),width),
    compact_run(q,pos,w,len,whole,limit,vw,v1,fits,inside1,hq,pq,width))
  length0 = C.width_plus(pos,w,old,a,limit,va,v0,fits,C.prefix(pos,old,a,limit,va,fits,inside),ha)
  length1 = C.width_plus(pos,w,len,whole,limit,vw,v1,fits,C.prefix(pos,len,whole,limit,vw,fits,inside1),hq)
  -chunk = D.Buf(m,b)
  -r = R.feed(I.Reader(s,old,a,pos),chunk)
  -x = R.feed(I.Reader(c,n,aa,0),chunk)
  -out : R.Reader = R.Reader{F.appended(n,aa,m,b),0,V.state(c)}
  left : {r == out : R.Reader} = F.sliced(old,a,m,b,pos,s,n,aa,C.physical(pos,w,old,a,at_width),nonzero,reached(s,pos,old,pa))
  right : {x == out : R.Reader} = F.packed(n,aa,m,b,c)
  newjoin : {B.Text(nn,ww) == B.Text(n,aa) ++ suffix : String} =
    C.linked_tail(pos,w,old,a,len,whole,suffix,limit,va,vw,fits,inside,Slice.wide(old,w,at_width),Slice.wide(len,w,at_width),joined)
  transport(r,T.compact(I.Reader(q,len,whole,pos)),x,I.Reader(d,nn,ww,0),tail,limit,
    Equal.trans(R.Reader,r,out,x,left,Equal.sym(R.Reader,x,out,right)),
    C.native(q,pos,w,len,whole,nonzero,at_width,reached(q,pos,len,pq)),
    append(n,aa,m,b,nn,ww,c,d,tail,limit,v0,vb,v1,fits,
      shift_phase(s,pos,old,n,pa,length0),shift_phase(q,pos,len,nn,pq,length1),
      newjoin,eq))

def zero_eq(+pos: U32,h: {U32.is_zero(pos) == True{} : Bool}) -> {pos == 0 : U32}:
  +p = U32.to_nat(pos)
  e : {Nat.is_eq(p,0n) == True{} : Bool} = (%L.u32_is_eq_nat(pos,0) : {_ == True{} : Bool}; h)
  L.u32_to_nat_inj(pos,0,N.eq_of_is_eq(p,0n,e))

def select(zero: Bool,+old: U32,+a: Tree.Tree<U32>,+m: U32,+b: Tree.Tree<U32>,+len: U32,+whole: Tree.Tree<U32>,+pos: U32,+s: V.State,+q: V.State,
    +w: U32,+tail: String,+limit: Nat,+va: B.Valid<old,a,limit>,+vb: B.Valid<m,b,limit>,+vw: B.Valid<len,whole,limit>,
    +fits: N.le(limit,L.pow2(32n)),+width: N.lt(2n,limit),+at_zero: {U32.is_zero(pos) == zero : Bool},+at_width: {w == 4294967295 : U32},
    +inside: N.le(U32.to_nat(pos),U32.to_nat(old)),pa: I.Phase<s,old,pos>,pq: I.Phase<q,len,pos>,
    joined: {B.Text(len,whole) == B.Text(old,a) ++ (B.Text(m,b) ++ tail) : String},same: I.Same(s,q,len,whole)) ->
    I.Aligned<R.feed(I.Reader(s,old,a,pos),D.Buf(m,b)),T.compact(I.Reader(q,len,whole,pos)),tail,limit>:
  match zero:
    case True{}:
      +eq = zero_eq(pos,at_zero)
      p0 : I.Phase<s,old,0> = (%eq : I.Phase<s,old,_>; pa)
      q0 : I.Phase<q,len,0> = (%eq : I.Phase<q,len,_>; pq)
      %Equal.sym(U32,pos,0,eq) : I.Aligned<R.feed(I.Reader(s,old,a,_),D.Buf(m,b)),T.compact(I.Reader(q,len,whole,_)),tail,limit>
      append(old,a,m,b,len,whole,s,q,tail,limit,va,vb,vw,fits,p0,q0,joined,same)
    case False{}:
      compacted(old,a,m,b,len,whole,pos,s,q,w,tail,limit,va,vb,vw,fits,width,at_zero,at_width,inside,pa,pq,joined,same,
        C.proof(pos,w,old,a,limit,va,fits,Slice.wide(old,w,at_width)),
        C.proof(pos,w,len,whole,limit,vw,fits,Slice.wide(len,w,at_width)))

def feed(-actual: R.Reader,-oracle: R.Reader,+m: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    +w: U32,at_width: {w == 4294967295 : U32},fits: N.le(limit,L.pow2(32n)),width: N.lt(2n,limit),
    chunk: B.Valid<m,b,limit>,h: I.Aligned<actual,oracle,B.Text(m,b) ++ tail,limit>) ->
    I.Aligned<R.feed(actual,D.Buf(m,b)),T.compact(oracle),tail,limit>:
  match h:
    case I.Aligned{+old,+a,+len,+whole,+pos,+s,+q,ea,eb,va,vw,inside,pa,pq,joined,same}:
      %Equal.sym(R.Reader,actual,I.Reader(s,old,a,pos),ea) : I.Aligned<R.feed(_,D.Buf(m,b)),T.compact(oracle),tail,limit>
      %Equal.sym(R.Reader,oracle,I.Reader(q,len,whole,pos),eb) : I.Aligned<R.feed(I.Reader(s,old,a,pos),D.Buf(m,b)),T.compact(_),tail,limit>
      select(U32.is_zero(pos),old,a,m,b,len,whole,pos,s,q,w,tail,limit,va,chunk,vw,fits,width,{==},at_width,inside,pa,pq,joined,same)