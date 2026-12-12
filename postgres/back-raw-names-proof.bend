import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-compose-proof.bend as Cursor
import ./cursor-fault-proof.bend as Fault
import ./decode-fields-proof.bend as D
import ./decode-raw-cstr-proof.bend as Str
import ./decode-list-image-proof.bend as ListImage
import ./back-body-image-proof.bend as Body
import ./encode-image-proof.bend as I
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def state(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,acc: List<&1,B.Bytes>) -> C.Loop<B.Bytes,B.Bytes>:
  C.strs.read(acc,C.cstr(K.cur(l,t,i,e,True{})))

def stopped(f: Nat,-c: C.Cur,-acc: List<&1,B.Bytes>) -> {C.strs(f,C.Stop{c,acc}) == (c,List.reverse(&1,B.Bytes,acc)) : C.Cur & List<&1,B.Bytes>}:
  match f:
    case 0n: {==}
    case 1n+_: {==}

def loop_step(+l: U32,+t: T.Tree<U32>,+i: U32,+j: U32,+e: U32,+n: U32,+z: Bool,-acc: List<&1,B.Bytes>,-v: B.Bytes,
  step: {C.cstr(K.cur(l,t,i,e,True{})) == (K.cur(l,t,j,e,True{}),v) : C.Cur & B.Bytes},
  size: {B.length(v) == (v,n) : B.Bytes & U32},zero: {U32.is_eq(n,0) == z : Bool}) ->
  {state(l,t,i,e,acc) == C.loop.pick(B.Bytes,B.Bytes,z,K.cur(l,t,j,e,True{}),v,acc) : C.Loop<B.Bytes,B.Bytes>}:
  %Equal.sym(C.Cur & B.Bytes,C.cstr(K.cur(l,t,i,e,True{})),(K.cur(l,t,j,e,True{}),v),step) :
    {C.strs.read(acc,_) == C.loop.pick(B.Bytes,B.Bytes,z,K.cur(l,t,j,e,True{}),v,acc) : C.Loop<B.Bytes,B.Bytes>}
  %Equal.sym(B.Bytes & U32,B.length(v),(v,n),size) : {C.strs.len(K.cur(l,t,j,e,True{}),acc,_) == C.loop.pick(B.Bytes,B.Bytes,z,K.cur(l,t,j,e,True{}),v,acc) : C.Loop<B.Bytes,B.Bytes>}
  %Equal.sym(Bool,U32.is_eq(n,0),z,zero) : {C.loop.pick(B.Bytes,B.Bytes,_,K.cur(l,t,j,e,True{}),v,acc) == C.loop.pick(B.Bytes,B.Bytes,z,K.cur(l,t,j,e,True{}),v,acc) : C.Loop<B.Bytes,B.Bytes>}
  {==}

def LoopRead(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,-acc: List<&1,B.Bytes>) -> Type:
  ListImage.Scan<B.Bytes,C.names.enc,l,t,e,s,lim,acc,C.strs(f,state(l,t,i,e,acc))>

def no_string(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,acc: List<&1,B.Bytes>,
  bad: {C.cstr(K.cur(l,t,i,e,True{})) == (Fault.stopped(K.bytes(l,t),i,e),B.new(0)) : C.Cur & B.Bytes}) -> LoopRead(f,l,t,i,e,s,lim,acc):
  -c = Fault.stopped(K.bytes(l,t),i,e)
  ListImage.Broken{Fault.Fault{K.bytes(l,t),i,e,List.reverse(&1,B.Bytes,acc),
    (%Equal.sym(C.Cur & B.Bytes,C.cstr(K.cur(l,t,i,e,True{})),(c,B.new(0)),bad) :
      {C.strs(f,C.strs.read(acc,_)) == (c,List.reverse(&1,B.Bytes,acc)) : C.Cur & List<&1,B.Bytes>}; stopped(f,c,acc))}}

def end_string(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+j: U32,+e: U32,+s: String,+tail: String,+lim: Nat,-acc: List<&1,B.Bytes>,
  eq: {s == C.nul() ++ tail : String},next: {state(l,t,i,e,acc) == C.Stop{K.cur(l,t,j,e,True{}),acc} : C.Loop<B.Bytes,B.Bytes>},
  span: K.Span<l,t,j,e,tail>,room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> LoopRead(f,l,t,i,e,s,lim,acc):
  ListImage.Scanned{Nil{},C.nul(),tail,eq,
    D.Read{j,(%Equal.sym(C.Loop<B.Bytes,B.Bytes>,state(l,t,i,e,acc),C.Stop{K.cur(l,t,j,e,True{}),acc},next) :
      {C.strs(f,_) == (K.cur(l,t,j,e,True{}),List.reverse(&1,B.Bytes,acc)) : C.Cur & List<&1,B.Bytes>}; stopped(f,K.cur(l,t,j,e,True{}),acc)),span},
    I.singleton(C.byte1(0),C.nul(),lim,I.byte(0,lim,N.lt_of_le_of_lt(4n,7n,lim,{==},room),cap))}

def cons(+l: U32,+t: T.Tree<U32>,+e: U32,+s: String,+p: String,+rest: String,+lim: Nat,-acc: List<&1,B.Bytes>,v: B.Bytes,
  -out: C.Cur & List<&1,B.Bytes>,eq: {s == p ++ rest : String},image: I.Encoded<C.cstr.enc(v),p,lim>,
  tail: ListImage.Scan<B.Bytes,C.names.enc,l,t,e,rest,lim,Con{v,acc},out>) -> ListImage.Scan<B.Bytes,C.names.enc,l,t,e,s,lim,acc,out>:
  match tail:
    case ListImage.Broken{fault}: ListImage.Broken{fault}
    case ListImage.Scanned{xs,+raw,+suffix,wire,read,pieces}:
      ListImage.Scanned{Con{v,xs},p ++ raw,suffix,Body.join(s,p,rest,raw,suffix,eq,wire),read,I.cons(C.cstr.enc(v),C.names.enc(xs),p,raw,lim,image,pieces)}

def More(+f: Nat,+l: U32,+t: T.Tree<U32>,+e: U32,+lim: Nat) -> Type:
  match f:
    case 0n: Unit
    case 1n+k:
      @+j: U32 -> @+tail: String -> @acc: List<&1,B.Bytes> -> K.Span<l,t,j,e,tail> -> N.lt(Nat.add(String.length(tail),3n),lim) -> LoopRead(k,l,t,j,e,tail,lim,acc)

def nonempty(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+j: U32,+e: U32,+s: String,+p: String,+tail: String,+lim: Nat,acc: List<&1,B.Bytes>,+n: U32,+u: T.Tree<U32>,
  +eq: {s == p ++ tail : String},next: {state(l,t,i,e,acc) == C.Go{K.cur(l,t,j,e,True{}),K.bytes(n,u),acc} : C.Loop<B.Bytes,B.Bytes>},span: K.Span<l,t,j,e,tail>,
  room: N.lt(Nat.add(String.length(s),3n),lim),image: I.Encoded<C.cstr.enc(K.bytes(n,u)),p,lim>,more: More(f,l,t,e,lim)) -> LoopRead(f,l,t,i,e,s,lim,acc):
  match f:
    case 0n:
      %Equal.sym(C.Loop<B.Bytes,B.Bytes>,state(l,t,i,e,acc),C.Go{K.cur(l,t,j,e,True{}),K.bytes(n,u),acc},next) :
        ListImage.Scan<B.Bytes,C.names.enc,l,t,e,s,lim,acc,C.strs(0n,_)>
      ListImage.Broken{Fault.here(List<&1,B.Bytes>,K.bytes(l,t),j,e,List.reverse(&1,B.Bytes,acc))}
    case 1n+k:
      %Equal.sym(C.Loop<B.Bytes,B.Bytes>,state(l,t,i,e,acc),C.Go{K.cur(l,t,j,e,True{}),K.bytes(n,u),acc},next) :
        ListImage.Scan<B.Bytes,C.names.enc,l,t,e,s,lim,acc,C.strs(1n+k,_)>
      cons(l,t,e,s,p,tail,lim,acc,K.bytes(n,u),C.strs(k,state(l,t,j,e,Con{K.bytes(n,u),acc})),eq,image,
        more(j,tail,Con{K.bytes(n,u),acc},span,Body.suffix_room(p,tail,lim,3n,Body.split_room(s,p,tail,lim,3n,eq,room))))

def string_kind(+prefix: String,+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+tail: String,+lim: Nat,acc: List<&1,B.Bytes>,+n: U32,+u: T.Tree<U32>,
  eq: {s == (prefix ++ C.nul()) ++ tail : String},read: D.Read<B.Bytes,l,t,e,True{},C.cstr(K.cur(l,t,i,e,True{})),K.bytes(n,u),tail>,image: I.Encoded<C.cstr.enc(K.bytes(n,u)),prefix ++ C.nul(),lim>,
  size: {String.length(prefix) == U32.to_nat(n) : Nat},+room: N.lt(Nat.add(String.length(s),3n),lim),
  headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n)),more: More(f,l,t,e,lim)) -> LoopRead(f,l,t,i,e,s,lim,acc):
  match prefix:
    case SNil{}:
      D.Read{+j,step,span} = read
      +zero = Equal.trans(Bool,U32.is_eq(n,0),Nat.is_eq(U32.to_nat(n),0n),True{},L.u32_is_eq_nat(n,0),(%size : {Nat.is_eq(_,0n) == True{} : Bool}; {==}))
      end_string(f,l,t,i,j,e,s,tail,lim,acc,eq,loop_step(l,t,i,j,e,n,True{},acc,K.bytes(n,u),step,{==},zero),span,headroom,cap)
    case SCon{+c,+p}:
      D.Read{+j,step,span} = read
      +field = SCon{c,p} ++ C.nul()
      +nz = Equal.trans(Bool,U32.is_eq(n,0),Nat.is_eq(U32.to_nat(n),0n),False{},L.u32_is_eq_nat(n,0),(%size : {Nat.is_eq(_,0n) == False{} : Bool}; {==}))
      nonempty(f,l,t,i,j,e,s,field,tail,lim,acc,n,u,eq,loop_step(l,t,i,j,e,n,False{},acc,K.bytes(n,u),step,{==},nz),span,room,image,more)

def scanned(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,acc: List<&1,B.Bytes>,
  room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),more: More(f,l,t,e,lim),scan: Str.Scan<l,t,i,e,True{},s,lim>) -> LoopRead(f,l,t,i,e,s,lim,acc):
  match scan:
    case Str.NoString{bad}: no_string(f,l,t,i,e,s,lim,acc,bad)
    case Str.GotString{+n,+u,+p,+tail,eq,read,image,size}: string_kind(p,f,l,t,i,e,s,tail,lim,acc,n,u,eq,read,image,size,room,headroom,cap,more)

def run(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,acc: List<&1,B.Bytes>,
  +store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,s>,+room: N.lt(Nat.add(String.length(s),3n),lim),+headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) -> LoopRead(f,l,t,i,e,s,lim,acc):
  match f:
    case 0n: scanned(0n,l,t,i,e,s,lim,acc,room,headroom,cap,Unit{},Str.scan(l,t,i,e,True{},s,lim,store,span,room,cap))
    case 1n+k:
      scanned(1n+k,l,t,i,e,s,lim,acc,room,headroom,cap,j => tail => next => q => fit => run(k,l,t,j,e,tail,lim,next,store,q,fit,headroom,cap),
        Str.scan(l,t,i,e,True{},s,lim,store,span,room,cap))

def names(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,store: K.Store<l,t,lim>,+span: K.Span<l,t,i,e,s>,
  room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) ->
  ListImage.Scan<B.Bytes,C.names.enc,l,t,e,s,lim,Nil{},C.names.dec(K.cur(l,t,i,e,True{}))>:
  %Equal.sym(Nat,U32.to_nat(U32.sub(e,i)),String.length(s),Cursor.left_width(l,t,i,e,s,span)) :
    ListImage.Scan<B.Bytes,C.names.enc,l,t,e,s,lim,Nil{},C.strs(_,state(l,t,i,e,Nil{}))>
  run(String.length(s),l,t,i,e,s,lim,Nil{},store,span,room,headroom,cap)
