import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-fault-proof.bend as Fault
import ./decode-fields-proof.bend as D
import ./decode-raw-word-proof.bend as Word
import ./decode-slice-image-proof.bend as Slice
import ./decode-list-image-proof.bend as ListImage
import ./back-raw-names-proof.bend as Names
import ./back-auth-code-proof.bend as Code
import ./back-body-image-proof.bend as Body
import ./encode-image-proof.bend as I
import ./feed-proof.bend as F
import ./cut-proof.bend as Cut
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Payload<-code: U32,-l: U32,-t: T.Tree<U32>,-i: U32,-e: U32,-r: String,-lim: Nat> is Type:
  Invalid{proof: Fault.Fault<C.Back,C.auth.of(C.auth.form(code),code,K.cur(l,t,i,e,True{}))>}
  Image{m: C.Back,n: U32,tiny: T.Tree<U32>,prefix: String,tail: String,wire: {r == prefix ++ tail : String},
    read: D.Read<C.Back,l,t,e,True{},C.auth.of(C.auth.form(code),code,K.cur(l,t,i,e,True{})),m,tail>,
    encode: {C.encode.back(m) == C.auth.enc(code,K.bytes(n,tiny)) : B.Bytes},store: K.Store<n,tiny,lim>,view: {F.octets(n,tiny) == prefix : String}}

def image(+code: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+r: String,+lim: Nat,m: C.Back,-b: B.Bytes,+p: String,+tail: String,
  wire: {r == p ++ tail : String},read: D.Read<C.Back,l,t,e,True{},C.auth.of(C.auth.form(code),code,K.cur(l,t,i,e,True{})),m,tail>,
  enc: {C.encode.back(m) == C.auth.enc(code,b) : B.Bytes},built: I.Encoded<b,p,lim>) -> Payload<code,l,t,i,e,r,lim>:
  I.Encoded{+n,+u,eq,store,view} = built
  Image{m,n,u,p,tail,wire,read,Equal.trans(B.Bytes,C.encode.back(m),C.auth.enc(code,b),C.auth.enc(code,K.bytes(n,u)),enc,
    Equal.cong(B.Bytes,B.Bytes,z => C.auth.enc(code,z),b,K.bytes(n,u),eq)),store,view}

def raw(+code: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+r: String,+lim: Nat,+n: U32,+u: T.Tree<U32>,
  make: B.Bytes -> C.Back,eq: {C.auth.of(C.auth.form(code),code,K.cur(l,t,i,e,True{})) == C.one(B.Bytes,make,C.rest(K.cur(l,t,i,e,True{}))) : C.Cur & C.Back},
  enc: @-b: B.Bytes -> {C.encode.back(make(b)) == C.auth.enc(code,b) : B.Bytes},
  built: D.Read<B.Bytes,l,t,e,True{},C.rest(K.cur(l,t,i,e,True{})),K.bytes(n,u),SNil{}> & I.Encoded<K.bytes(n,u),r,lim>) -> Payload<code,l,t,i,e,r,lim>:
  (read,built_image) = built
  -b = K.bytes(n,u)
  -c = K.cur(l,t,i,e,True{})
  -one = C.one(B.Bytes,make,C.rest(c))
  image(code,l,t,i,e,r,lim,make(K.bytes(n,u)),K.bytes(n,u),r,SNil{},Equal.sym(String,r ++ SNil{},r,P.append_nil(r)),
    (%Equal.sym(C.Cur & C.Back,C.auth.of(C.auth.form(code),code,c),one,eq) : D.Read<C.Back,l,t,e,True{},_,make(b),SNil{}>;
     D.bind(B.Bytes,C.Back,l,t,e,True{},C.rest(c),b,SNil{},C.one(B.Bytes,make),make(b),SNil{},read,
       j => span => D.returned(C.Back,l,t,j,e,True{},make(b),SNil{},span))),enc(b),built_image)

def sasl(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+r: String,+lim: Nat,+room: N.lt(Nat.add(String.length(r),3n),lim),+cap: N.le(lim,L.pow2(32n)),
  scan: ListImage.Scan<B.Bytes,C.names.enc,l,t,e,r,lim,Nil{},C.names.dec(K.cur(l,t,i,e,True{}))>) -> Payload<10,l,t,i,e,r,lim>:
  match scan:
    case ListImage.Broken{fault}:
      Invalid{Fault.bind(List<&1,B.Bytes>,C.Back,C.names.dec(K.cur(l,t,i,e,True{})),C.one(List<&1,B.Bytes>,xs => C.AuthSASL{xs}),fault,
        buf => pos => edge => xs => Fault.here(C.Back,buf,pos,edge,C.AuthSASL{xs}))}
    case ListImage.Scanned{xs,+p,+tail,+wire,read,pieces}:
      image(10,l,t,i,e,r,lim,C.AuthSASL{xs},B.concat(C.names.enc(xs)),p,tail,wire,
        D.bind(List<&1,B.Bytes>,C.Back,l,t,e,True{},C.names.dec(K.cur(l,t,i,e,True{})),xs,tail,C.one(List<&1,B.Bytes>,ys => C.AuthSASL{ys}),C.AuthSASL{xs},tail,read,
          j => span => D.returned(C.Back,l,t,j,e,True{},C.AuthSASL{xs},tail,span)),{==},
        I.concat(C.names.enc(xs),p,lim,pieces,Body.prefix_room(p,tail,lim,3n,Body.split_room(r,p,tail,lim,3n,wire,room)),cap))

def cases(+code: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+r: String,+lim: Nat,store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,r>,
  +room: N.lt(Nat.add(String.length(r),3n),lim),+headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n)),which: Code.AuthCode<code>) -> Payload<code,l,t,i,e,r,lim>:
  match which:
    case Code.DecodedOk{eq}:
      %Equal.sym(U32,code,0,eq) : Payload<_,l,t,i,e,r,lim>
      image(0,l,t,i,e,r,lim,C.AuthOk{},B.new(0),SNil{},r,{==},D.returned(C.Back,l,t,i,e,True{},C.AuthOk{},r,span),{==},I.empty(lim,N.lt_of_le_of_lt(3n,7n,lim,{==},headroom),cap))
    case Code.DecodedClear{eq}:
      %Equal.sym(U32,code,3,eq) : Payload<_,l,t,i,e,r,lim>
      image(3,l,t,i,e,r,lim,C.AuthCleartext{},B.new(0),SNil{},r,{==},D.returned(C.Back,l,t,i,e,True{},C.AuthCleartext{},r,span),{==},I.empty(lim,N.lt_of_le_of_lt(3n,7n,lim,{==},headroom),cap))
    case Code.DecodedSasl{eq}:
      %Equal.sym(U32,code,10,eq) : Payload<_,l,t,i,e,r,lim>
      sasl(l,t,i,e,r,lim,room,cap,Names.names(l,t,i,e,r,lim,store,span,room,headroom,cap))
    case Code.DecodedContinue{eq}:
      %Equal.sym(U32,code,11,eq) : Payload<_,l,t,i,e,r,lim>
      +n = U32.sub(e,i)
      raw(11,l,t,i,e,r,lim,Cut.count(l,i,n),Cut.tree(l,t,i,n),b => C.AuthSASLContinue{b},{==},_ => {==},Slice.read_rest(l,t,i,e,True{},r,lim,store,span))
    case Code.DecodedFinal{eq}:
      %Equal.sym(U32,code,12,eq) : Payload<_,l,t,i,e,r,lim>
      +n = U32.sub(e,i)
      raw(12,l,t,i,e,r,lim,Cut.count(l,i,n),Cut.tree(l,t,i,n),b => C.AuthSASLFinal{b},{==},_ => {==},Slice.read_rest(l,t,i,e,True{},r,lim,store,span))
    case Code.DecodedOther{eq}:
      +n = U32.sub(e,i)
      raw(code,l,t,i,e,r,lim,Cut.count(l,i,n),Cut.tree(l,t,i,n),b => C.AuthOther{code,b},
        (%Equal.sym(C.AuthForm,C.auth.form(code),C.AuthUnknown{},eq) : {C.auth.of(_,code,K.cur(l,t,i,e,True{})) == C.one(B.Bytes,b => C.AuthOther{code,b},C.rest(K.cur(l,t,i,e,True{}))) : C.Cur & C.Back}; {==}),
        _ => {==},Slice.read_rest(l,t,i,e,True{},r,lim,store,span))

def payload(+code: U32,+l: U32,+t: T.Tree<U32>,+i: U32,+j: U32,+e: U32,+pos: U32,+s: String,+r: String,+lim: Nat,
  +room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),
  head: {s == Word.text(Word.FourBytes{},code) ++ r : String},
  step: {C.uint(K.cur(l,t,i,e,True{}),4) == (K.cur(l,t,j,e,True{}),code) : C.Cur & U32},read: Payload<code,l,t,j,e,r,lim>) -> Body.Rebuilt<82,l,t,i,e,pos,s,lim>:
  match read:
    case Invalid{fault}:
      Body.from_fault(82,l,t,i,e,pos,s,lim,
        (%Equal.sym(C.Cur & U32,C.uint(K.cur(l,t,i,e,True{}),4),(K.cur(l,t,j,e,True{}),code),step) : Fault.Fault<C.Back,C.auth(_)>;
         fault))
    case Image{m,+n,+u,+p,+tail,wire,done,enc,store,view}:
      -b = K.bytes(n,u)
      +a = Word.text(Word.FourBytes{},code)
      +split = Body.join(s,a,r,p,tail,head,wire)
      Body.finish(82,l,t,i,e,pos,s,lim,a ++ p,tail,m,B.append(C.be32(code),b),
        (%Equal.sym(C.Cur & U32,C.uint(K.cur(l,t,i,e,True{}),4),(K.cur(l,t,j,e,True{}),code),step) : D.Read<C.Back,l,t,e,True{},C.auth(_),m,tail>; done),split,enc,
        I.append(C.be32(code),b,a,p,lim,Word.encoded(Word.FourBytes{},code,lim,headroom,cap),I.Encoded{n,u,{==},store,view},
          Body.prefix_room(a ++ p,tail,lim,3n,Body.split_room(s,a ++ p,tail,lim,3n,split,room))))

def scanned(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+s: String,+lim: Nat,store: K.Store<l,t,lim>,
  +room: N.lt(Nat.add(String.length(s),3n),lim),+headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n)),code: Word.Scan<Word.FourBytes{},l,t,i,e,True{},s>) ->
  Body.Rebuilt<82,l,t,i,e,pos,s,lim>:
  match code:
    case Word.NoWord{bad}:
      Body.from_fault(82,l,t,i,e,pos,s,lim,
        (%Equal.sym(C.Cur & U32,C.uint(K.cur(l,t,i,e,True{}),4),(Fault.stopped(K.bytes(l,t),i,e),0),bad) : Fault.Fault<C.Back,C.auth(_)>;
         Fault.here(C.Back,K.bytes(l,t),i,e,C.AuthOk{})))
    case Word.GotWord{+k,+tail,+head,read}:
      D.Read{+j,step,span} = read
      +a = Word.text(Word.FourBytes{},k)
      payload(k,l,t,i,j,e,pos,s,tail,lim,room,headroom,cap,head,step,
        cases(k,l,t,j,e,tail,lim,store,span,Body.suffix_room(a,tail,lim,3n,Body.split_room(s,a,tail,lim,3n,head,room)),headroom,cap,Code.classify(k)))

def auth(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+s: String,+lim: Nat,+store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,s>,
  room: N.lt(Nat.add(String.length(s),3n),lim),headroom: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> Body.Rebuilt<82,l,t,i,e,pos,s,lim>:
  scanned(l,t,i,e,pos,s,lim,store,room,headroom,cap,Word.scan(Word.FourBytes{},l,t,i,e,True{},s,lim,store,span))
