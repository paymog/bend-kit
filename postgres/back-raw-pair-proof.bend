import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-fault-proof.bend as Fault
import ./decode-fields-proof.bend as D
import ./decode-raw-word-proof.bend as Word
import ./decode-raw-cstr-proof.bend as Str
import ./back-body-image-proof.bend as Body
import ./encode-image-proof.bend as I
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def parameter_tail(+l: U32,+t: T.Tree<U32>,+i: U32,+j: U32,+e: U32,+pos: U32,+p: String,+a: String,+r: String,+lim: Nat,n: B.Bytes,
  +head: {p == a ++ r : String},room: N.lt(Nat.add(String.length(p),3n),lim),image: I.Encoded<C.cstr.enc(n),a,lim>,
  first: {C.cstr(K.cur(l,t,i,e,True{})) == (K.cur(l,t,j,e,True{}),n) : C.Cur & B.Bytes},
  scan: Str.Scan<l,t,j,e,True{},r,lim>) -> Body.Rebuilt<83,l,t,i,e,pos,p,lim>:
  match scan:
    case Str.NoString{bad}:
      -x = C.cstr(K.cur(l,t,i,e,True{}))
      -y = C.cstr(K.cur(l,t,j,e,True{}))
      Body.from_fault(83,l,t,i,e,pos,p,lim,
        (%Equal.sym(C.Cur & B.Bytes,x,(K.cur(l,t,j,e,True{}),n),first) : Fault.Fault<C.Back,C.ps.a(_)>;
         %Equal.sym(C.Cur & B.Bytes,y,(Fault.stopped(K.bytes(l,t),j,e),B.new(0)),bad) : Fault.Fault<C.Back,C.ps.b(n,_)>;
         Fault.here(C.Back,K.bytes(l,t),j,e,C.ParameterStatus{n,B.new(0)})))
    case Str.GotString{+sz,+u,+raw,+tail,eq,read,built,_}:
      v = K.bytes(sz,u)
      +b = raw ++ C.nul()
      +wire = Body.join(p,a,r,b,tail,head,eq)
      -x = C.cstr(K.cur(l,t,i,e,True{}))
      -y = C.cstr(K.cur(l,t,j,e,True{}))
      Body.finish(83,l,t,i,e,pos,p,lim,a ++ b,tail,C.ParameterStatus{n,v},B.append(C.cstr.enc(n),C.cstr.enc(v)),
        (%Equal.sym(C.Cur & B.Bytes,x,(K.cur(l,t,j,e,True{}),n),first) : D.Read<C.Back,l,t,e,True{},C.ps.a(_),C.ParameterStatus{n,v},tail>;
         D.bind(B.Bytes,C.Back,l,t,e,True{},y,v,tail,C.ps.b(n),C.ParameterStatus{n,v},tail,read,
           k => span => D.returned(C.Back,l,t,k,e,True{},C.ParameterStatus{n,v},tail,span))),wire,{==},
        I.append(C.cstr.enc(n),C.cstr.enc(v),a,b,lim,image,built,Body.prefix_room(a ++ b,tail,lim,3n,Body.split_room(p,a ++ b,tail,lim,3n,wire,room))))

def parameter_head(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,+store: K.Store<l,t,lim>,
  +room: N.lt(Nat.add(String.length(p),3n),lim),cap: N.le(lim,L.pow2(32n)),scan: Str.Scan<l,t,i,e,True{},p,lim>) -> Body.Rebuilt<83,l,t,i,e,pos,p,lim>:
  match scan:
    case Str.NoString{bad}:
      Body.from_fault(83,l,t,i,e,pos,p,lim,
        (%Equal.sym(C.Cur & B.Bytes,C.cstr(K.cur(l,t,i,e,True{})),(Fault.stopped(K.bytes(l,t),i,e),B.new(0)),bad) : Fault.Fault<C.Back,C.ps.a(_)>;
         Fault.bind(B.Bytes,C.Back,C.cstr(Fault.stopped(K.bytes(l,t),i,e)),C.ps.b(B.new(0)),Fault.cstr(K.bytes(l,t),i,e),
           buf => j => edge => v => Fault.here(C.Back,buf,j,edge,C.ParameterStatus{B.new(0),v}))))
    case Str.GotString{+sz,+u,+raw,+tail,+eq,read,image,_}:
      D.Read{+j,step,span} = read
      n = K.bytes(sz,u)
      +a = raw ++ C.nul()
      +rest = Body.suffix_room(a,tail,lim,3n,Body.split_room(p,a,tail,lim,3n,eq,room))
      parameter_tail(l,t,i,j,e,pos,p,a,tail,lim,n,eq,room,image,step,Str.scan(l,t,j,e,True{},tail,lim,store,span,rest,cap))

def parameter(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,+store: K.Store<l,t,lim>,
  span: K.Span<l,t,i,e,p>,+room: N.lt(Nat.add(String.length(p),3n),lim),+cap: N.le(lim,L.pow2(32n))) -> Body.Rebuilt<83,l,t,i,e,pos,p,lim>:
  parameter_head(l,t,i,e,pos,p,lim,store,room,cap,Str.scan(l,t,i,e,True{},p,lim,store,span,room,cap))

def key_tail(+l: U32,+t: T.Tree<U32>,+i: U32,+j: U32,+e: U32,+pos: U32,+p: String,+r: String,+lim: Nat,+pid: U32,
  head: {p == Word.text(Word.FourBytes{},pid) ++ r : String},room: N.lt(Nat.add(String.length(p),3n),lim),+word_room: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n)),
  first: {C.uint(K.cur(l,t,i,e,True{}),4) == (K.cur(l,t,j,e,True{}),pid) : C.Cur & U32},
  scan: Word.Scan<Word.FourBytes{},l,t,j,e,True{},r>) -> Body.Rebuilt<75,l,t,i,e,pos,p,lim>:
  match scan:
    case Word.NoWord{bad}:
      -x = C.uint(K.cur(l,t,i,e,True{}),4)
      -y = C.uint(K.cur(l,t,j,e,True{}),4)
      Body.from_fault(75,l,t,i,e,pos,p,lim,
        (%Equal.sym(C.Cur & U32,x,(K.cur(l,t,j,e,True{}),pid),first) : Fault.Fault<C.Back,C.bkd.a(_)>;
         %Equal.sym(C.Cur & U32,y,(Fault.stopped(K.bytes(l,t),j,e),0),bad) : Fault.Fault<C.Back,C.bkd.b(pid,_)>;
         Fault.here(C.Back,K.bytes(l,t),j,e,C.BackendKeyData{pid,0})))
    case Word.GotWord{+k,+tail,eq,read}:
      +w : Word.Width = Word.FourBytes{}
      +a = Word.text(w,pid)
      +b = Word.text(w,k)
      +wire = Body.join(p,a,r,b,tail,head,eq)
      -x = C.uint(K.cur(l,t,i,e,True{}),4)
      -y = C.uint(K.cur(l,t,j,e,True{}),4)
      Body.finish(75,l,t,i,e,pos,p,lim,a ++ b,tail,C.BackendKeyData{pid,k},B.append(C.be32(pid),C.be32(k)),
        (%Equal.sym(C.Cur & U32,x,(K.cur(l,t,j,e,True{}),pid),first) : D.Read<C.Back,l,t,e,True{},C.bkd.a(_),C.BackendKeyData{pid,k},tail>;
         D.bind(U32,C.Back,l,t,e,True{},y,k,tail,C.bkd.b(pid),C.BackendKeyData{pid,k},tail,read,
           at => span => D.returned(C.Back,l,t,at,e,True{},C.BackendKeyData{pid,k},tail,span))),wire,{==},
        I.append(C.be32(pid),C.be32(k),a,b,lim,Word.encoded(w,pid,lim,word_room,cap),Word.encoded(w,k,lim,word_room,cap),
          Body.prefix_room(a ++ b,tail,lim,3n,Body.split_room(p,a ++ b,tail,lim,3n,wire,room))))

def key_head(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,store: K.Store<l,t,lim>,
  room: N.lt(Nat.add(String.length(p),3n),lim),word_room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),scan: Word.Scan<Word.FourBytes{},l,t,i,e,True{},p>) ->
  Body.Rebuilt<75,l,t,i,e,pos,p,lim>:
  match scan:
    case Word.NoWord{bad}:
      Body.from_fault(75,l,t,i,e,pos,p,lim,
        (%Equal.sym(C.Cur & U32,C.uint(K.cur(l,t,i,e,True{}),4),(Fault.stopped(K.bytes(l,t),i,e),0),bad) : Fault.Fault<C.Back,C.bkd.a(_)>;
         Fault.bind(U32,C.Back,C.uint(Fault.stopped(K.bytes(l,t),i,e),4),C.bkd.b(0),Fault.uint(K.bytes(l,t),i,e,4),
           buf => j => edge => k => Fault.here(C.Back,buf,j,edge,C.BackendKeyData{0,k}))))
    case Word.GotWord{+pid,+tail,eq,read}:
      D.Read{+j,step,span} = read
      key_tail(l,t,i,j,e,pos,p,tail,lim,pid,eq,room,word_room,cap,step,Word.scan(Word.FourBytes{},l,t,j,e,True{},tail,lim,store,span))

def key(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+pos: U32,+p: String,+lim: Nat,+store: K.Store<l,t,lim>,
  span: K.Span<l,t,i,e,p>,room: N.lt(Nat.add(String.length(p),3n),lim),word_room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> Body.Rebuilt<75,l,t,i,e,pos,p,lim>:
  key_head(l,t,i,e,pos,p,lim,store,room,word_room,cap,Word.scan(Word.FourBytes{},l,t,i,e,True{},p,lim,store,span))
