import Base
import ./cursor-proof.bend as K
import ./back-tag-proof.bend as Tag
import ./back-body-image-proof.bend as Body
import ./back-simple-wire-proof.bend as Ack
import ./back-raw-simple-proof.bend as Simple
import ./back-raw-pair-proof.bend as Pair
import ./back-raw-auth-proof.bend as Auth
import ./back-raw-counted-proof.bend as Counted
import ./back-raw-notices-proof.bend as Notice
import ./back-frame-replay-proof.bend as Frame
import ./feed-proof.bend as F
import ./feed-view-proof.bend as View
import ../lemmas/perfect.bend as NatProof
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def dispatch(+tag: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,
  store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,p>,room: N.lt(Nat.add(String.length(p),3n),lim),headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),kind: Tag.Tag<tag>) ->
  Body.Rebuilt<tag,l,t,i,e,pos,p,lim>:
  match kind:
    case Tag.AuthTag{eq}:
      %Equal.sym(U32,tag,82,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Auth.auth(l,t,i,e,pos,p,lim,store,span,room,headroom,cap)
    case Tag.ParameterTag{eq}:
      %Equal.sym(U32,tag,83,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Pair.parameter(l,t,i,e,pos,p,lim,store,span,room,cap)
    case Tag.KeyTag{eq}:
      %Equal.sym(U32,tag,75,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Pair.key(l,t,i,e,pos,p,lim,store,span,room,headroom,cap)
    case Tag.ReadyTag{eq}:
      %Equal.sym(U32,tag,90,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Simple.ready(l,t,i,e,pos,p,lim,store,span,headroom,cap)
    case Tag.FieldsTag{eq}:
      %Equal.sym(U32,tag,84,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Counted.row_description(l,t,i,e,pos,p,lim,store,span,room,headroom,cap)
    case Tag.RowTag{eq}:
      %Equal.sym(U32,tag,68,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Counted.row(l,t,i,e,pos,p,lim,store,span,room,headroom,cap)
    case Tag.CommandTag{eq}:
      %Equal.sym(U32,tag,67,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Simple.command(l,t,i,e,pos,p,lim,store,span,room,cap)
    case Tag.ErrorTag{eq}:
      %Equal.sym(U32,tag,69,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Notice.body(True{},l,t,i,e,pos,p,lim,store,span,room,headroom,cap)
    case Tag.NoticeTag{eq}:
      %Equal.sym(U32,tag,78,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Notice.body(False{},l,t,i,e,pos,p,lim,store,span,room,headroom,cap)
    case Tag.ParsedTag{eq}:
      %Equal.sym(U32,tag,49,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Simple.ack(Ack.Parsed{},l,t,i,e,pos,p,lim,span,N.lt_of_le_of_lt(3n,7n,lim,{==},headroom),cap)
    case Tag.BoundTag{eq}:
      %Equal.sym(U32,tag,50,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Simple.ack(Ack.Bound{},l,t,i,e,pos,p,lim,span,N.lt_of_le_of_lt(3n,7n,lim,{==},headroom),cap)
    case Tag.ClosedTag{eq}:
      %Equal.sym(U32,tag,51,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Simple.ack(Ack.Closed{},l,t,i,e,pos,p,lim,span,N.lt_of_le_of_lt(3n,7n,lim,{==},headroom),cap)
    case Tag.NoDataTag{eq}:
      %Equal.sym(U32,tag,110,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Simple.ack(Ack.NoRows{},l,t,i,e,pos,p,lim,span,N.lt_of_le_of_lt(3n,7n,lim,{==},headroom),cap)
    case Tag.EmptyTag{eq}:
      %Equal.sym(U32,tag,73,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Simple.ack(Ack.EmptySql{},l,t,i,e,pos,p,lim,span,N.lt_of_le_of_lt(3n,7n,lim,{==},headroom),cap)
    case Tag.SuspendedTag{eq}:
      %Equal.sym(U32,tag,115,eq) : Body.Rebuilt<_,l,t,i,e,pos,p,lim>
      Simple.ack(Ack.Suspended{},l,t,i,e,pos,p,lim,span,N.lt_of_le_of_lt(3n,7n,lim,{==},headroom),cap)
    case Tag.OtherTag{form}: Body.raw(tag,l,t,i,e,pos,p,lim,form,store,span)

def bodies(+lim: Nat,headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> Frame.Bodies(lim):
  tag => l => t => i => e => pos => p => octet => store => span => room =>
    dispatch(tag,l,t,i,e,pos,p,lim,store,span,room,headroom,cap,Tag.classify(tag,octet))

def replay(+l: U32,+t: T.Tree<U32>,+i: U32,+s: String,+lim: Nat,store: K.Store<l,t,lim>,span: K.Span<l,t,i,l,s>,
  headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) -> Frame.Receipt(l,t,i):
  Frame.classify(l,t,i,s,lim,store,cap,span,bodies(lim,headroom,cap))

def unread(+l: U32,+t: T.Tree<U32>,+i: U32,fit: N.le(U32.to_nat(i),U32.to_nat(l))) ->
  K.Span<l,t,i,l,String.drop(F.octets(l,t),U32.to_nat(i))>:
  +wire = F.octets(l,t)
  +n = U32.to_nat(l)
  +start = U32.to_nat(i)
  +s = String.drop(wire,start)
  +width = Equal.trans(Nat,String.length(s),Nat.sub(String.length(wire),start),Nat.sub(n,start),View.drop_length(wire,start),
    Equal.cong(Nat,Nat,m => Nat.sub(m,start),String.length(wire),n,View.size(l,t)))
  K.Span{Equal.sym(Nat,Nat.add(start,String.length(s)),n,Equal.trans(Nat,Nat.add(start,String.length(s)),Nat.add(start,Nat.sub(n,start)),n,
      Equal.cong(Nat,Nat,m => Nat.add(start,m),String.length(s),Nat.sub(n,start),width),NatProof.add_sub(start,n,fit))),
    N.le_refl(n),View.take_all(s,String.length(s),N.le_refl(String.length(s)))}

def canonical(+l: U32,+t: T.Tree<U32>,+i: U32,+lim: Nat,store: K.Store<l,t,lim>,fit: N.le(U32.to_nat(i),U32.to_nat(l)),
  headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> Frame.Receipt(l,t,i):
  replay(l,t,i,String.drop(F.octets(l,t),U32.to_nat(i)),lim,store,unread(l,t,i,fit),headroom,cap)
