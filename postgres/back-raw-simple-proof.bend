import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-fault-proof.bend as Fault
import ./decode-fields-proof.bend as D
import ./decode-raw-word-proof.bend as Word
import ./decode-raw-cstr-proof.bend as Str
import ./back-body-image-proof.bend as Body
import ./back-simple-wire-proof.bend as Simple
import ./encode-image-proof.bend as I
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def ack_step(a: Simple.Acknowledgment,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32) ->
  {C.back(Simple.ack_code(a),K.cur(l,t,i,e,True{})) == (K.cur(l,t,i,e,True{}),Simple.ack(a)) : C.Cur & C.Back}:
  match a:
    case Simple.Parsed{}: {==}
    case Simple.Bound{}: {==}
    case Simple.Closed{}: {==}
    case Simple.NoRows{}: {==}
    case Simple.EmptySql{}: {==}
    case Simple.Suspended{}: {==}

def ack(+a: Simple.Acknowledgment,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,
  span: K.Span<l,t,i,e,p>,room: N.lt(3n,lim),cap: N.le(lim,L.pow2(32n))) -> Body.Rebuilt<Simple.ack_code(a),l,t,i,e,pos,p,lim>:
  +tag = Simple.ack_code(a)
  Body.finish(tag,l,t,i,e,pos,p,lim,SNil{},p,Simple.ack(a),B.new(0),D.Read{i,ack_step(a,l,t,i,e),span},{==},Simple.ack_image(a),I.empty(lim,room,cap))

def command_at(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,
  scan: Str.Scan<l,t,i,e,True{},p,lim>) -> Body.Rebuilt<67,l,t,i,e,pos,p,lim>:
  match scan:
    case Str.NoString{bad}:
      -r = C.cstr(K.cur(l,t,i,e,True{}))
      Body.from_fault(67,l,t,i,e,pos,p,lim,
        (%Equal.sym(C.Cur & B.Bytes,r,(Fault.stopped(K.bytes(l,t),i,e),B.new(0)),bad) : Fault.Fault<C.Back,C.one(B.Bytes,x => C.CommandComplete{x},_)>;
         Fault.here(C.Back,K.bytes(l,t),i,e,C.CommandComplete{B.new(0)})))
    case Str.GotString{+n,+u,+prefix,+tail,eq,read,image,_}:
      v = K.bytes(n,u)
      -r = C.cstr(K.cur(l,t,i,e,True{}))
      Body.finish(67,l,t,i,e,pos,p,lim,prefix ++ C.nul(),tail,C.CommandComplete{v},C.cstr.enc(v),
        D.bind(B.Bytes,C.Back,l,t,e,True{},r,v,tail,C.one(B.Bytes,x => C.CommandComplete{x}),C.CommandComplete{v},tail,read,
          j => span => D.returned(C.Back,l,t,j,e,True{},C.CommandComplete{v},tail,span)),eq,{==},image)

def command(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,
  store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,p>,room: N.lt(Nat.add(String.length(p),3n),lim),cap: N.le(lim,L.pow2(32n))) -> Body.Rebuilt<67,l,t,i,e,pos,p,lim>:
  command_at(l,t,i,e,pos,p,lim,Str.scan(l,t,i,e,True{},p,lim,store,span,room,cap))

def ready_at(valid: Bool,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,+v: U32,+tail: String,
  flag: {Simple.ready_flag(v) == valid : Bool},eq: {p == Word.text(Word.OneByte{},v) ++ tail : String},
  read: D.Read<U32,l,t,e,True{},C.uint(K.cur(l,t,i,e,True{}),1),v,tail>,room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> Body.Rebuilt<90,l,t,i,e,pos,p,lim>:
  match valid:
    case False{}:
      D.Read{+j,step,_} = read
      -r = C.uint(K.cur(l,t,i,e,True{}),1)
      -c = K.cur(l,t,j,e,True{})
      Body.from_fault(90,l,t,i,e,pos,p,lim,
        (%Equal.sym(C.Cur & U32,r,(c,v),step) : Fault.Fault<C.Back,C.rfq(_)>;
         %Equal.sym(Bool,Simple.ready_flag(v),False{},flag) : Fault.Fault<C.Back,(C.need(_,c),C.ReadyForQuery{v})>;
         Fault.here(C.Back,K.bytes(l,t),j,e,C.ReadyForQuery{v})))
    case True{}:
      D.Read{+j,step,span} = read
      -r = C.uint(K.cur(l,t,i,e,True{}),1)
      -c = K.cur(l,t,j,e,True{})
      Body.finish(90,l,t,i,e,pos,p,lim,Word.text(Word.OneByte{},v),tail,C.ReadyForQuery{v},C.byte1(v),
        D.Read{j,(%Equal.sym(C.Cur & U32,r,(c,v),step) : {C.rfq(_) == (c,C.ReadyForQuery{v}) : C.Cur & C.Back};
          %Equal.sym(Bool,Simple.ready_flag(v),True{},flag) : {(C.need(_,c),C.ReadyForQuery{v}) == (c,C.ReadyForQuery{v}) : C.Cur & C.Back}; {==}),span},eq,{==},
        Word.encoded(Word.OneByte{},v,lim,room,cap))

def ready_scan(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),
  scan: Word.Scan<Word.OneByte{},l,t,i,e,True{},p>) -> Body.Rebuilt<90,l,t,i,e,pos,p,lim>:
  match scan:
    case Word.NoWord{bad}:
      Body.from_fault(90,l,t,i,e,pos,p,lim,
        (%Equal.sym(C.Cur & U32,C.uint(K.cur(l,t,i,e,True{}),1),(Fault.stopped(K.bytes(l,t),i,e),0),bad) : Fault.Fault<C.Back,C.rfq(_)>;
         Fault.here(C.Back,K.bytes(l,t),i,e,C.ReadyForQuery{0})))
    case Word.GotWord{+v,+tail,eq,read}:
      ready_at(Simple.ready_flag(v),l,t,i,e,pos,p,lim,v,tail,{==},eq,read,room,cap)

def ready(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,p>,
  room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> Body.Rebuilt<90,l,t,i,e,pos,p,lim>:
  ready_scan(l,t,i,e,pos,p,lim,room,cap,Word.scan(Word.OneByte{},l,t,i,e,True{},p,lim,store,span))
