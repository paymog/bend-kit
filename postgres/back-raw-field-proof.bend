import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-fault-proof.bend as Fault
import ./decode-fields-proof.bend as D
import ./decode-word-record-proof.bend as Record
import ./decode-raw-word-proof.bend as Word
import ./decode-raw-cstr-proof.bend as Str
import ./decode-item-image-proof.bend as Item
import ./back-body-image-proof.bend as Body
import ./encode-image-proof.bend as I
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def shape() -> Record.Shape:
  Record.Lane{Word.FourBytes{},Record.Lane{Word.TwoBytes{},Record.Lane{Word.FourBytes{},Record.Lane{Word.TwoBytes{},Record.Lane{Word.FourBytes{},Record.Lane{Word.TwoBytes{},Record.End{}}}}}}}

def field_of(name: B.Bytes,vs: Record.Values(shape())) -> C.Field:
  (+tab,(+col,(+oid,(+sz,(+mod,(+fmt,_)))))) = vs
  C.Field{name,tab,col,oid,sz,mod,fmt}

def encode(f: C.Field) -> B.Bytes:
  C.Field{name,+tab,+col,+oid,+sz,+mod,+fmt} = f
  B.concat([C.cstr.enc(name),C.be32(tab),C.be16(col),C.be32(oid),C.be16(sz),C.be32(mod),C.be16(fmt)])

def encoded_parts(-name: B.Bytes,vs: Record.Values(shape())) ->
  {encode(field_of(name,vs)) == B.concat(Con{C.cstr.enc(name),Record.bytes(shape(),vs)}) : B.Bytes}:
  (+tab,(+col,(+oid,(+sz,(+mod,(+fmt,_)))))) = vs
  {==}

def tail(+n: U32,+u: T.Tree<U32>,c: C.Cur) -> C.Cur & C.Field:
  C.fd.a((c,K.bytes(n,u)))

def link(+w: Word.Width,-f: (C.Cur & U32) -> (C.Cur & C.Field)) ->
  Record.Link(C.Field,w,c => f(C.uint(c,Word.count(w))),v => d => f((d,v))):
  c => d => v => eq => Equal.cong(C.Cur & U32,C.Cur & C.Field,f,C.uint(c,Word.count(w)),(d,v),eq)

def plan(+n: U32,+u: T.Tree<U32>) -> Record.Plan(shape(),C.Field,v => field_of(K.bytes(n,u),v),tail(n,u)):
  (tab => c => C.fd.b(K.bytes(n,u),(c,tab)),
   (link(Word.FourBytes{},C.fd.b(K.bytes(n,u))),tab =>
    (col => c => C.fd.c(K.bytes(n,u),tab,(c,col)),
     (link(Word.TwoBytes{},C.fd.c(K.bytes(n,u),tab)),col =>
      (oid => c => C.fd.d(K.bytes(n,u),tab,col,(c,oid)),
       (link(Word.FourBytes{},C.fd.d(K.bytes(n,u),tab,col)),oid =>
        (sz => c => C.fd.e(K.bytes(n,u),tab,col,oid,(c,sz)),
         (link(Word.TwoBytes{},C.fd.e(K.bytes(n,u),tab,col,oid)),sz =>
          (mod => c => C.fd.f(K.bytes(n,u),tab,col,oid,sz,(c,mod)),
           (link(Word.FourBytes{},C.fd.f(K.bytes(n,u),tab,col,oid,sz)),mod =>
            (fmt => c => C.fd.g(K.bytes(n,u),tab,col,oid,sz,mod,(c,fmt)),
             (link(Word.TwoBytes{},C.fd.g(K.bytes(n,u),tab,col,oid,sz,mod)),fmt => (C.Field{K.bytes(n,u),tab,col,oid,sz,mod,fmt},(_ => {==},{==}))))))))))))))

def bad_fmt(buf: B.Bytes,+i: U32,+e: U32,v: B.Bytes,+tab: U32,+col: U32,+oid: U32,+sz: U32,+md: U32) -> Fault.Fault<C.Field,C.fd.f(v,tab,col,oid,sz,(Fault.stopped(buf,i,e),md))>:
  Fault.bind(U32,C.Field,C.uint(Fault.stopped(buf,i,e),2),C.fd.g(v,tab,col,oid,sz,md),Fault.uint(buf,i,e,2),
    b => j => k => f => Fault.here(C.Field,b,j,k,C.Field{v,tab,col,oid,sz,md,f}))

def bad_mod(buf: B.Bytes,+i: U32,+e: U32,v: B.Bytes,+tab: U32,+col: U32,+oid: U32,+sz: U32) -> Fault.Fault<C.Field,C.fd.e(v,tab,col,oid,(Fault.stopped(buf,i,e),sz))>:
  Fault.bind(U32,C.Field,C.uint(Fault.stopped(buf,i,e),4),C.fd.f(v,tab,col,oid,sz),Fault.uint(buf,i,e,4),b => j => k => md => bad_fmt(b,j,k,v,tab,col,oid,sz,md))

def bad_sz(buf: B.Bytes,+i: U32,+e: U32,v: B.Bytes,+tab: U32,+col: U32,+oid: U32) -> Fault.Fault<C.Field,C.fd.d(v,tab,col,(Fault.stopped(buf,i,e),oid))>:
  Fault.bind(U32,C.Field,C.uint(Fault.stopped(buf,i,e),2),C.fd.e(v,tab,col,oid),Fault.uint(buf,i,e,2),b => j => k => sz => bad_mod(b,j,k,v,tab,col,oid,sz))

def bad_oid(buf: B.Bytes,+i: U32,+e: U32,v: B.Bytes,+tab: U32,+col: U32) -> Fault.Fault<C.Field,C.fd.c(v,tab,(Fault.stopped(buf,i,e),col))>:
  Fault.bind(U32,C.Field,C.uint(Fault.stopped(buf,i,e),4),C.fd.d(v,tab,col),Fault.uint(buf,i,e,4),b => j => k => oid => bad_sz(b,j,k,v,tab,col,oid))

def bad_col(buf: B.Bytes,+i: U32,+e: U32,v: B.Bytes,+tab: U32) -> Fault.Fault<C.Field,C.fd.b(v,(Fault.stopped(buf,i,e),tab))>:
  Fault.bind(U32,C.Field,C.uint(Fault.stopped(buf,i,e),2),C.fd.c(v,tab),Fault.uint(buf,i,e,2),b => j => k => col => bad_oid(b,j,k,v,tab,col))

def bad_tail(buf: B.Bytes,+i: U32,+e: U32,v: B.Bytes) -> Fault.Fault<C.Field,C.fd.a((Fault.stopped(buf,i,e),v))>:
  Fault.bind(U32,C.Field,C.uint(Fault.stopped(buf,i,e),4),C.fd.b(v),Fault.uint(buf,i,e,4),b => j => k => tab => bad_col(b,j,k,v,tab))

def bad(buf: B.Bytes,+i: U32,+e: U32) -> Fault.Fault<C.Field,C.field(Fault.stopped(buf,i,e))>:
  Fault.bind(B.Bytes,C.Field,C.cstr(Fault.stopped(buf,i,e)),C.fd.a,Fault.cstr(buf,i,e),b => j => k => v => bad_tail(b,j,k,v))

def finish(+l: U32,+t: T.Tree<U32>,+e: U32,+s: String,+p: String,+mid: String,+lim: Nat,+n: U32,+u: T.Tree<U32>,-out: C.Cur & C.Field,
  head: {s == p ++ mid : String},name: I.Encoded<C.cstr.enc(K.bytes(n,u)),p,lim>,room: N.lt(Nat.add(String.length(s),3n),lim),cap: N.le(lim,L.pow2(32n)),
  words: Record.Receipt<shape(),C.Field,v => field_of(K.bytes(n,u),v),l,t,e,mid,lim,out>) -> Item.Item<C.Field,encode,l,t,e,s,lim,out>:
  match words:
    case Record.Broken{fault}: Item.Invalid{fault}
    case Record.Record{+vs,+rest,+q,wire,read,pieces}:
      +eq = Body.join(s,p,mid,rest,q,head,wire)
      -b = K.bytes(n,u)
      -f = field_of(b,vs)
      -parts : List<&1,B.Bytes> = Con{C.cstr.enc(b),Record.bytes(shape(),vs)}
      Item.Parsed{field_of(K.bytes(n,u),vs),field_of(K.bytes(n,u),vs),{==},p ++ rest,q,eq,read,
        (%Equal.sym(B.Bytes,encode(f),B.concat(parts),encoded_parts(b,vs)) : I.Encoded<_,p ++ rest,lim>;
         I.concat(parts,p ++ rest,lim,I.cons(C.cstr.enc(b),Record.bytes(shape(),vs),p,rest,lim,name,pieces),
           Body.prefix_room(p ++ rest,q,lim,3n,Body.split_room(s,p ++ rest,q,lim,3n,eq,room)),cap))}

def scanned(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,+lim: Nat,store: K.Store<l,t,lim>,room: N.lt(Nat.add(String.length(s),3n),lim),
  headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n)),scan: Str.Scan<l,t,i,e,True{},s,lim>) -> Item.Item<C.Field,encode,l,t,e,s,lim,C.field(K.cur(l,t,i,e,True{}))>:
  match scan:
    case Str.NoString{failure}:
      %Equal.sym(C.Cur & B.Bytes,C.cstr(K.cur(l,t,i,e,True{})),(Fault.stopped(K.bytes(l,t),i,e),B.new(0)),failure) : Item.Item<C.Field,encode,l,t,e,s,lim,C.fd.a(_)>
      Item.Invalid{bad_tail(K.bytes(l,t),i,e,B.new(0))}
    case Str.GotString{+n,+u,+p,+r,wire,read,image,_}:
      D.Read{+j,step,span} = read
      %Equal.sym(C.Cur & B.Bytes,C.cstr(K.cur(l,t,i,e,True{})),(K.cur(l,t,j,e,True{}),K.bytes(n,u)),step) : Item.Item<C.Field,encode,l,t,e,s,lim,C.fd.a(_)>
      finish(l,t,e,s,p ++ C.nul(),r,lim,n,u,tail(n,u,K.cur(l,t,j,e,True{})),wire,image,room,cap,
        Record.read(shape(),C.Field,v => field_of(K.bytes(n,u),v),tail(n,u),plan(n,u),l,t,j,e,r,lim,store,span,headroom,cap))

def field(+lim: Nat,+headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) -> Item.Match(C.Field,encode,C.field,lim):
  l => t => i => e => s => store => span => room => scanned(l,t,i,e,s,lim,store,room,headroom,cap,Str.scan(l,t,i,e,True{},s,lim,store,span,room,cap))
