import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-frame-proof.bend as Frame
import ./decode-fields-proof.bend as D
import ./decode-values-proof.bend as V
import ./back-wire-proof.bend as Bk
import ./encode-image-proof.bend as I
import ./encode-lanes-proof.bend as E
import ./encode-value-proof.bend as W
import ./frame-header-proof.bend as H
import ./feed-proof.bend as F
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Acknowledgment is Data:
  Parsed{}
  Bound{}
  Closed{}
  NoRows{}
  EmptySql{}
  Suspended{}

def ack_code(a: Acknowledgment) -> U32:
  match a:
    case Parsed{}: 49
    case Bound{}: 50
    case Closed{}: 51
    case NoRows{}: 110
    case EmptySql{}: 73
    case Suspended{}: 115

def ack(a: Acknowledgment) -> C.Back:
  match a:
    case Parsed{}: C.ParseComplete{}
    case Bound{}: C.BindComplete{}
    case Closed{}: C.CloseComplete{}
    case NoRows{}: C.NoData{}
    case EmptySql{}: C.EmptyQuery{}
    case Suspended{}: C.PortalSuspended{}

def ack_read(a: Acknowledgment,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,span: K.Span<l,t,i,e,SNil{}>) ->
  D.Read<C.Back,l,t,e,True{},C.back(B.b8(ack_code(a)),K.cur(l,t,i,e,True{})),ack(a),SNil{}>:
  match a:
    case Parsed{}: D.returned(C.Back,l,t,i,e,True{},C.ParseComplete{},SNil{},span)
    case Bound{}: D.returned(C.Back,l,t,i,e,True{},C.BindComplete{},SNil{},span)
    case Closed{}: D.returned(C.Back,l,t,i,e,True{},C.CloseComplete{},SNil{},span)
    case NoRows{}: D.returned(C.Back,l,t,i,e,True{},C.NoData{},SNil{},span)
    case EmptySql{}: D.returned(C.Back,l,t,i,e,True{},C.EmptyQuery{},SNil{},span)
    case Suspended{}: D.returned(C.Back,l,t,i,e,True{},C.PortalSuspended{},SNil{},span)

def ack_image(a: Acknowledgment) -> {C.encode.back(ack(a)) == C.frame(ack_code(a),B.new(0)) : B.Bytes}:
  match a:
    case Parsed{}: {==}
    case Bound{}: {==}
    case Closed{}: {==}
    case NoRows{}: {==}
    case EmptySql{}: {==}
    case Suspended{}: {==}

def ack_trip(+a: Acknowledgment,+lim: Nat,+room: N.lt(8n,lim),+cap: N.le(lim,L.pow2(32n))) -> Bk.next(C.encode.back(ack(a)),ack(a)):
  %Equal.sym(B.Bytes,C.encode.back(ack(a)),C.frame(ack_code(a),B.new(0)),ack_image(a)) : Bk.next(_,ack(a))
  Bk.body(ack_code(a),lim,SNil{},B.new(0),ack(a),room,cap,{==},
    l => t => i => e => _ => span => ack_read(a,l,t,i,e,span),I.empty(lim,N.lt_of_le_of_lt(3n,8n,lim,{==},room),cap))

def key_tail(+l: U32,+t: T.Tree<U32>,+e: U32,+pid: U32,+key: U32,-r: C.Cur & U32,
  read: D.Read<U32,l,t,e,True{},r,key,SNil{}>) -> D.Read<C.Back,l,t,e,True{},C.bkd.b(pid,r),C.BackendKeyData{pid,key},SNil{}>:
  D.bind(U32,C.Back,l,t,e,True{},r,key,SNil{},v => C.bkd.b(pid,v),C.BackendKeyData{pid,key},SNil{},read,
    j => span => D.returned(C.Back,l,t,j,e,True{},C.BackendKeyData{pid,key},SNil{},span))

def key_read(+pid: U32,+key: U32,+lim: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,
  +store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,E.m32(pid) ++ E.m32(key)>) ->
  D.Read<C.Back,l,t,e,True{},C.back(75,K.cur(l,t,i,e,True{})),C.BackendKeyData{pid,key},SNil{}>:
  D.bind(U32,C.Back,l,t,e,True{},C.uint(K.cur(l,t,i,e,True{}),4),pid,E.m32(key),C.bkd.a,C.BackendKeyData{pid,key},SNil{},
    V.u32(l,t,i,e,True{},E.m32(key),lim,pid,store,span),
    j => q => key_tail(l,t,e,pid,key,C.uint(K.cur(l,t,j,e,True{}),4),V.u32(l,t,j,e,True{},SNil{},lim,key,store,q)))

def key_trip(+pid: U32,+key: U32,+lim: Nat,+room: N.lt(16n,lim),+cap: N.le(lim,L.pow2(32n))) ->
  Bk.next(C.encode.back(C.BackendKeyData{pid,key}),C.BackendKeyData{pid,key}):
  +small = N.lt_of_le_of_lt(7n,16n,lim,{==},room)
  Bk.body(75,lim,E.m32(pid) ++ E.m32(key),B.append(C.be32(pid),C.be32(key)),C.BackendKeyData{pid,key},room,cap,{==},
    l => t => i => e => store => span => key_read(pid,key,lim,l,t,i,e,store,span),
    I.append(C.be32(pid),C.be32(key),E.m32(pid),E.m32(key),lim,I.be32(pid,lim,small,cap),I.be32(key,lim,small,cap),N.lt_of_le_of_lt(11n,16n,lim,{==},room)))

def ready_flag(+s: U32) -> Bool: Bool.or(U32.is_eq(s,73),Bool.or(U32.is_eq(s,84),U32.is_eq(s,69)))

def ready_done(+l: U32,+t: T.Tree<U32>,+e: U32,+s: U32,-r: C.Cur & U32,
  legal: {ready_flag(s) == True{} : Bool},read: D.Read<U32,l,t,e,True{},r,s,SNil{}>) ->
  D.Read<C.Back,l,t,e,True{},C.rfq(r),C.ReadyForQuery{s},SNil{}>:
  D.Read{+j,step,rest} = read
  %Equal.sym(C.Cur & U32,r,(K.cur(l,t,j,e,True{}),s),step) : D.Read<C.Back,l,t,e,True{},C.rfq(_),C.ReadyForQuery{s},SNil{}>
  %Equal.sym(Bool,ready_flag(s),True{},legal) :
    D.Read<C.Back,l,t,e,True{},(C.need(_,K.cur(l,t,j,e,True{})),C.ReadyForQuery{s}),C.ReadyForQuery{s},SNil{}>
  D.returned(C.Back,l,t,j,e,True{},C.ReadyForQuery{s},SNil{},rest)

def ready(+s: U32,+lim: Nat,+room: N.lt(9n,lim),+cap: N.le(lim,L.pow2(32n)),+legal: {ready_flag(s) == True{} : Bool},
  narrow: {B.b8(s) == s : U32}) -> Bk.next(C.encode.back(C.ReadyForQuery{s}),C.ReadyForQuery{s}):
  Bk.body(90,lim,W.one(s),C.byte1(s),C.ReadyForQuery{s},room,cap,{==},
    l => t => i => e => store => span => ready_done(l,t,e,s,C.uint(K.cur(l,t,i,e,True{}),1),legal,
      (%narrow : D.Read<U32,l,t,e,True{},C.uint(K.cur(l,t,i,e,True{}),1),_,SNil{}>; V.u8(l,t,i,e,True{},SNil{},lim,s,store,span))),
    I.byte(s,lim,N.lt_of_le_of_lt(4n,9n,lim,{==},room),cap))

def other_read(+tag: U32,+n: U32,+u: T.Tree<U32>,+lim: Nat,own: K.Store<n,u,lim>,form: {C.back.form(tag) == C.BUnknown{} : C.BackForm}) ->
  Frame.BackBody(tag,C.Other{tag,K.bytes(n,u)},F.octets(n,u),lim):
  l => t => i => e => store => span =>
    %Equal.sym(C.BackForm,C.back.form(tag),C.BUnknown{},form) :
      D.Read<C.Back,l,t,e,True{},C.back.of(_,tag,K.cur(l,t,i,e,True{})),C.Other{tag,K.bytes(n,u)},SNil{}>
    Bk.one(B.Bytes,l,t,e,C.rest(K.cur(l,t,i,e,True{})),K.bytes(n,u),z => C.Other{tag,z},V.rest(l,t,i,e,True{},n,u,lim,store,own,span))

def other(+tag: U32,+n: U32,+t: T.Tree<U32>,+lim: Nat,+store: K.Store<n,t,lim>,room: N.lt(Nat.add(U32.to_nat(n),8n),lim),cap: N.le(lim,L.pow2(32n)),
  legal: {H.legal(U32.add(n,4)) == True{} : Bool},narrow: {B.b8(tag) == tag : U32},form: {C.back.form(tag) == C.BUnknown{} : C.BackForm}) ->
  Bk.next(C.encode.back(C.Other{tag,K.bytes(n,t)}),C.Other{tag,K.bytes(n,t)}):
  Bk.close(tag,n,t,lim,C.Other{tag,K.bytes(n,t)},store,room,cap,legal,
    (%Equal.sym(U32,B.b8(tag),tag,narrow) : Frame.BackBody(_,C.Other{tag,K.bytes(n,t)},F.octets(n,t),lim); other_read(tag,n,t,lim,store,form)))
