import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-pair-proof.bend as P
import ./feed-proof.bend as F
import ./feed-view-proof.bend as View
import ./feed-span-proof.bend as Fed
import ./frame-next-proof.bend as Step
import ./frame-prefix-proof.bend as Prefix
import ./stream-schedule.bend as S
import ./stream-budget-proof.bend as B
import ./stream-schedule-proof.bend as Schedule
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def zero() -> T.Tree<U32>: T.Leaf{0}

def start() -> {C.reader() == Step.reader(0,zero(),0) : C.Reader}: {==}

def empty_span() -> K.Span<0,zero(),0,0,SNil{}>: K.Span{{==},{==},{==}}

def empty_canon() -> F.Canon(0,zero()): {==}

def base_room(+n: Nat,+lim: Nat,room: N.lt(Nat.add(n,3n),lim)) -> N.lt(3n,lim):
  N.lt_of_le_of_lt(3n,Nat.add(n,3n),lim,N.le_add_left(3n,n),room)

def schedule_room(+acts: S.Actions(),+len: U32,+t: T.Tree<U32>,+lim: Nat,
  e: {F.octets(len,t) == S.future(acts) : String},size: {String.length(F.octets(len,t)) == U32.to_nat(len) : Nat},bound: N.lt(Nat.add(U32.to_nat(len),3n),lim)) ->
  B.Budget(0,S.future(acts),lim):
  %e : N.lt(Nat.add(String.length(_),3n),lim)
  %Equal.sym(Nat,String.length(F.octets(len,t)),U32.to_nat(len),size) : N.lt(Nat.add(_,3n),lim)
  bound

def from_whole(+acts: S.Actions(),+fuel: Nat,+len: U32,+t: T.Tree<U32>,+lim: Nat,
  +wire: {F.octets(len,t) == S.future(acts) : String},+cap: N.le(lim,L.pow2(32n)),+room: N.lt(Nat.add(U32.to_nat(len),3n),lim),
  chunks: B.Canon(acts),receipt: Fed.Fed<C.feed(Step.reader(0,zero(),0),K.bytes(len,t)),lim,F.octets(len,t)>) ->
  {S.run(acts,fuel,C.reader()) == S.drain(fuel,C.feed(C.reader(),K.bytes(len,t))) : S.Trace}:
  Fed.Fed{+n,+tr,out,store,view} = receipt
  %Equal.sym(C.Reader,C.reader(),Step.reader(0,zero(),0),start()) : {S.run(acts,fuel,_) == S.drain(fuel,C.feed(_,K.bytes(len,t))) : S.Trace}
  %Equal.sym(C.Reader,C.feed(Step.reader(0,zero(),0),K.bytes(len,t)),Step.reader(n,tr,0),out) : {S.run(acts,fuel,Step.reader(0,zero(),0)) == S.drain(fuel,_) : S.Trace}
  Schedule.agree(acts,fuel,0,zero(),0,n,tr,0,SNil{},lim,empty_span(),Prefix.transport(n,tr,0,F.octets(len,t),S.future(acts),wire,view),
    P.Layout{K.Store{empty_canon(),base_room(U32.to_nat(len),lim,room),cap},store},schedule_room(acts,len,t,lim,wire,View.size(len,t),room),chunks)

def whole(+acts: S.Actions(),+fuel: Nat,+len: U32,+t: T.Tree<U32>,+lim: Nat,
  +wire: {F.octets(len,t) == S.future(acts) : String},canon: F.Canon(len,t),+cap: N.le(lim,L.pow2(32n)),+room: N.lt(Nat.add(U32.to_nat(len),3n),lim),chunks: B.Canon(acts)) ->
  {S.run(acts,fuel,C.reader()) == S.drain(fuel,C.feed(C.reader(),K.bytes(len,t))) : S.Trace}:
  from_whole(acts,fuel,len,t,lim,wire,cap,room,chunks,Fed.feed(0,zero(),0,SNil{},len,t,lim,empty_canon(),canon,room,cap,empty_span()))
