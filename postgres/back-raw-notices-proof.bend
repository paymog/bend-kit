import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-compose-proof.bend as Cursor
import ./cursor-fault-proof.bend as Fault
import ./notice-fault-proof.bend as Bad
import ./decode-fields-proof.bend as D
import ./decode-raw-word-proof.bend as Word
import ./decode-raw-cstr-proof.bend as Str
import ./decode-list-image-proof.bend as Lists
import ./back-body-image-proof.bend as Body
import ./back-notices-proof.bend as Known
import ./encode-image-proof.bend as I
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def state(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,acc: List<&1,C.Notice>) -> C.Loop<U32,C.Notice>:
  C.notice.code(acc,C.uint(K.cur(l,t,i,e,True{}),1))

def LoopRead(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,-acc: List<&1,C.Notice>) -> Type:
  Lists.Scan<C.Notice,C.notices.enc,l,t,e,s,lim,acc,C.notices(f,state(l,t,i,e,acc))>

def stopped(f: Nat,-c: C.Cur,-acc: List<&1,C.Notice>) -> {C.notices(f,C.Stop{c,acc}) == (c,List.reverse(&1,C.Notice,acc)) : C.Cur & List<&1,C.Notice>}:
  match f:
    case 0n: {==}
    case 1n+_: {==}

def end_code(+f: Nat,+l: U32,+t: T.Tree<U32>,+j: U32,+e: U32,+s: String,+tail: String,+lim: Nat,-acc: List<&1,C.Notice>,+k: U32,
  +zero: {U32.is_eq(k,0) == True{} : Bool},eq: {s == Word.text(Word.OneByte{},k) ++ tail : String},
  span: K.Span<l,t,j,e,tail>,room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) ->
  Lists.Scan<C.Notice,C.notices.enc,l,t,e,s,lim,acc,C.notices(f,C.notice.code(acc,(K.cur(l,t,j,e,True{}),k)))>:
  +known = P.u32_eq_true(k,0,zero)
  %Equal.sym(U32,k,0,known) : Lists.Scan<C.Notice,C.notices.enc,l,t,e,s,lim,acc,C.notices(f,C.notice.code(acc,(K.cur(l,t,j,e,True{}),_)))>
  Lists.Scanned{Nil{},C.nul(),tail,(%known : {s == Word.text(Word.OneByte{},_) ++ tail : String}; eq),
    D.Read{j,stopped(f,K.cur(l,t,j,e,True{}),acc),span},I.singleton(C.byte1(0),C.nul(),lim,Word.encoded(Word.OneByte{},0,lim,room,cap))}

def cons(+l: U32,+t: T.Tree<U32>,+e: U32,+s: String,+p: String,+rest: String,+lim: Nat,-acc: List<&1,C.Notice>,+code: U32,+n: U32,+u: T.Tree<U32>,
  -out: C.Cur & List<&1,C.Notice>,eq: {s == p ++ rest : String},image: I.Encoded<B.append(C.byte1(code),C.cstr.enc(K.bytes(n,u))),p,lim>,
  tail: Lists.Scan<C.Notice,C.notices.enc,l,t,e,rest,lim,Con{C.Notice{code,K.bytes(n,u)},acc},out>) -> Lists.Scan<C.Notice,C.notices.enc,l,t,e,s,lim,acc,out>:
  match tail:
    case Lists.Broken{fault}: Lists.Broken{fault}
    case Lists.Scanned{xs,+raw,+suffix,wire,read,pieces}:
      Lists.Scanned{Con{C.Notice{code,K.bytes(n,u)},xs},p ++ raw,suffix,Body.join(s,p,rest,raw,suffix,eq,wire),read,
        I.cons(B.append(C.byte1(code),C.cstr.enc(K.bytes(n,u))),C.notices.enc(xs),p,raw,lim,image,pieces)}

def Resume(+f: Nat,+l: U32,+t: T.Tree<U32>,+e: U32,+lim: Nat) -> Type:
  @+j: U32 -> @+tail: String -> @acc: List<&1,C.Notice> -> K.Span<l,t,j,e,tail> -> N.lt(Nat.add(String.length(tail),3n),lim) -> LoopRead(f,l,t,j,e,tail,lim,acc)

def field(+f: Nat,+l: U32,+t: T.Tree<U32>,+j: U32,+e: U32,+s: String,+mid: String,+lim: Nat,+k: U32,acc: List<&1,C.Notice>,
  head: {s == Word.text(Word.OneByte{},k) ++ mid : String},+room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),
  resume: Resume(f,l,t,e,lim),scan: Str.Scan<l,t,j,e,True{},mid,lim>) ->
  Lists.Scan<C.Notice,C.notices.enc,l,t,e,s,lim,acc,C.notices(f,C.notice.push(k,acc,C.cstr(K.cur(l,t,j,e,True{}))))>:
  match scan:
    case Str.NoString{bad}:
      Lists.Broken{Bad.more(f,k,C.cstr(K.cur(l,t,j,e,True{})),acc,Fault.Fault{K.bytes(l,t),j,e,B.new(0),bad})}
    case Str.GotString{+n,+u,+raw,+tail,wire,read,image,_}:
      D.Read{+at,step,span} = read
      +a = Word.text(Word.OneByte{},k)
      +b = raw ++ C.nul()
      +p = a ++ b
      +eq = Body.join(s,a,mid,b,tail,head,wire)
      +fit = Body.split_room(s,p,tail,lim,3n,eq,room)
      -entry : C.Notice = C.Notice{k,K.bytes(n,u)}
      -r = C.cstr(K.cur(l,t,j,e,True{}))
      %Equal.sym(C.Cur & B.Bytes,r,(K.cur(l,t,at,e,True{}),K.bytes(n,u)),step) :
        Lists.Scan<C.Notice,C.notices.enc,l,t,e,s,lim,acc,C.notices(f,C.notice.push(k,acc,_))>
      cons(l,t,e,s,p,tail,lim,acc,k,n,u,C.notices(f,state(l,t,at,e,Con{entry,acc})),eq,
        I.append(C.byte1(k),C.cstr.enc(K.bytes(n,u)),a,b,lim,Word.encoded(Word.OneByte{},k,lim,headroom,cap),image,Body.prefix_room(p,tail,lim,3n,fit)),
        resume(at,tail,Con{C.Notice{k,K.bytes(n,u)},acc},span,Body.suffix_room(p,tail,lim,3n,fit)))

def Continue(+f: Nat,+l: U32,+t: T.Tree<U32>,+e: U32,+lim: Nat) -> Type:
  match f:
    case 0n: Unit
    case 1n+p: Resume(p,l,t,e,lim)

def go(+f: Nat,+l: U32,+t: T.Tree<U32>,+j: U32,+e: U32,+s: String,+mid: String,+lim: Nat,+k: U32,acc: List<&1,C.Notice>,
  +head: {s == Word.text(Word.OneByte{},k) ++ mid : String},+room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n)),
  store: K.Store<l,t,lim>,span: K.Span<l,t,j,e,mid>,resume: Continue(f,l,t,e,lim)) ->
  Lists.Scan<C.Notice,C.notices.enc,l,t,e,s,lim,acc,C.notices(f,C.Go{K.cur(l,t,j,e,True{}),k,acc})>:
  match f:
    case 0n: Lists.Broken{Fault.here(List<&1,C.Notice>,K.bytes(l,t),j,e,List.reverse(&1,C.Notice,acc))}
    case 1n+p:
      +a = Word.text(Word.OneByte{},k)
      field(p,l,t,j,e,s,mid,lim,k,acc,head,room,headroom,cap,resume,
        Str.scan(l,t,j,e,True{},mid,lim,store,span,Body.suffix_room(a,mid,lim,3n,Body.split_room(s,a,mid,lim,3n,head,room)),cap))

def nonzero(zero: Bool,+f: Nat,+l: U32,+t: T.Tree<U32>,+j: U32,+e: U32,+s: String,+mid: String,+lim: Nat,+k: U32,acc: List<&1,C.Notice>,
  +eq: {U32.is_eq(k,0) == zero : Bool},head: {s == Word.text(Word.OneByte{},k) ++ mid : String},room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),
  store: K.Store<l,t,lim>,span: K.Span<l,t,j,e,mid>,resume: Continue(f,l,t,e,lim)) ->
  Lists.Scan<C.Notice,C.notices.enc,l,t,e,s,lim,acc,C.notices(f,C.notice.code(acc,(K.cur(l,t,j,e,True{}),k)))>:
  match zero:
    case True{}: end_code(f,l,t,j,e,s,mid,lim,acc,k,eq,head,span,headroom,cap)
    case False{}:
      %Equal.sym(Bool,U32.is_eq(k,0),False{},eq) : Lists.Scan<C.Notice,C.notices.enc,l,t,e,s,lim,acc,C.notices(f,C.loop.pick(U32,C.Notice,_,K.cur(l,t,j,e,True{}),k,acc))>
      go(f,l,t,j,e,s,mid,lim,k,acc,head,room,headroom,cap,store,span,resume)

def scanned(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,acc: List<&1,C.Notice>,
  store: K.Store<l,t,lim>,room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),resume: Continue(f,l,t,e,lim),
  scan: Word.Scan<Word.OneByte{},l,t,i,e,True{},s>) -> LoopRead(f,l,t,i,e,s,lim,acc):
  match scan:
    case Word.NoWord{bad}:
      %Equal.sym(C.Cur & U32,C.uint(K.cur(l,t,i,e,True{}),1),(Fault.stopped(K.bytes(l,t),i,e),0),bad) :
        Lists.Scan<C.Notice,C.notices.enc,l,t,e,s,lim,acc,C.notices(f,C.notice.code(acc,_))>
      Lists.Broken{Bad.stop(f,K.bytes(l,t),i,e,acc)}
    case Word.GotWord{+k,+tail,head,read}:
      D.Read{+j,step,span} = read
      %Equal.sym(C.Cur & U32,C.uint(K.cur(l,t,i,e,True{}),1),(K.cur(l,t,j,e,True{}),k),step) :
        Lists.Scan<C.Notice,C.notices.enc,l,t,e,s,lim,acc,C.notices(f,C.notice.code(acc,_))>
      nonzero(U32.is_eq(k,0),f,l,t,j,e,s,tail,lim,k,acc,{==},head,room,headroom,cap,store,span,resume)

def run(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,acc: List<&1,C.Notice>,
  +store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,s>,+room: N.lt(Nat.add(String.length(s),3n),lim),+headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) -> LoopRead(f,l,t,i,e,s,lim,acc):
  match f:
    case 0n: scanned(0n,l,t,i,e,s,lim,acc,store,room,headroom,cap,Unit{},Word.scan(Word.OneByte{},l,t,i,e,True{},s,lim,store,span))
    case 1n+p:
      scanned(1n+p,l,t,i,e,s,lim,acc,store,room,headroom,cap,j => tail => next => part => fit => run(p,l,t,j,e,tail,lim,next,store,part,fit,headroom,cap),
        Word.scan(Word.OneByte{},l,t,i,e,True{},s,lim,store,span))

def notices(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,store: K.Store<l,t,lim>,+span: K.Span<l,t,i,e,s>,
  room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) ->
  Lists.Scan<C.Notice,C.notices.enc,l,t,e,s,lim,Nil{},C.notices.dec(K.cur(l,t,i,e,True{}))>:
  %Equal.sym(Nat,U32.to_nat(U32.sub(e,i)),String.length(s),Cursor.left_width(l,t,i,e,s,span)) :
    Lists.Scan<C.Notice,C.notices.enc,l,t,e,s,lim,Nil{},C.notices(_,state(l,t,i,e,Nil{}))>
  run(String.length(s),l,t,i,e,s,lim,Nil{},store,span,room,headroom,cap)

def decode_of(error: Bool,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32) ->
  {C.back(Known.kind(error),K.cur(l,t,i,e,True{})) == C.one(List<&1,C.Notice>,xs => Known.message(error,xs),C.notices.dec(K.cur(l,t,i,e,True{}))) : C.Cur & C.Back}:
  match error:
    case True{}: {==}
    case False{}: {==}

def built(+error: Bool,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+s: String,+lim: Nat,room: N.lt(Nat.add(String.length(s),3n),lim),cap: N.le(lim,L.pow2(32n)),
  scan: Lists.Scan<C.Notice,C.notices.enc,l,t,e,s,lim,Nil{},C.notices.dec(K.cur(l,t,i,e,True{}))>) -> Body.Rebuilt<Known.kind(error),l,t,i,e,pos,s,lim>:
  match scan:
    case Lists.Broken{fault}:
      +tag = Known.kind(error)
      -read = C.notices.dec(K.cur(l,t,i,e,True{}))
      Body.from_fault(tag,l,t,i,e,pos,s,lim,
        (%Equal.sym(C.Cur & C.Back,C.back(tag,K.cur(l,t,i,e,True{})),C.one(List<&1,C.Notice>,xs => Known.message(error,xs),read),decode_of(error,l,t,i,e)) : Fault.Fault<C.Back,_>;
         Fault.bind(List<&1,C.Notice>,C.Back,read,C.one(List<&1,C.Notice>,xs => Known.message(error,xs)),fault,
           buf => j => z => xs => Fault.here(C.Back,buf,j,z,Known.message(error,xs)))))
    case Lists.Scanned{xs,+p,+tail,+eq,read,pieces}:
      +tag = Known.kind(error)
      -decode = C.notices.dec(K.cur(l,t,i,e,True{}))
      -m = Known.message(error,xs)
      Body.finish(tag,l,t,i,e,pos,s,lim,p,tail,Known.message(error,xs),B.concat(C.notices.enc(xs)),
        (%Equal.sym(C.Cur & C.Back,C.back(tag,K.cur(l,t,i,e,True{})),C.one(List<&1,C.Notice>,ys => Known.message(error,ys),decode),decode_of(error,l,t,i,e)) : D.Read<C.Back,l,t,e,True{},_,m,tail>;
         D.bind(List<&1,C.Notice>,C.Back,l,t,e,True{},decode,xs,tail,C.one(List<&1,C.Notice>,ys => Known.message(error,ys)),m,tail,read,
           j => span => D.returned(C.Back,l,t,j,e,True{},m,tail,span))),eq,Known.encoded(error,xs),
        I.concat(C.notices.enc(xs),p,lim,pieces,Body.prefix_room(p,tail,lim,3n,Body.split_room(s,p,tail,lim,3n,eq,room)),cap))

def body(+error: Bool,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+s: String,+lim: Nat,store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,s>,
  +room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) -> Body.Rebuilt<Known.kind(error),l,t,i,e,pos,s,lim>:
  built(error,l,t,i,e,pos,s,lim,room,cap,notices(l,t,i,e,s,lim,store,span,room,headroom,cap))
