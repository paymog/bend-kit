import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-cstr-proof.bend as Str
import ./cursor-nul-proof.bend as Miss
import ./decode-fields-proof.bend as D
import ./decode-slice-image-proof.bend as Slice
import ./cut-proof.bend as Cut
import ./encode-image-proof.bend as I
import ./nul-model-proof.bend as Model
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Scan<-l: U32,-t: T.Tree<U32>,-i: U32,-e: U32,-ok: Bool,-s: String,-lim: Nat> is Type:
  NoString{bad: {C.cstr(K.cur(l,t,i,e,ok)) == (K.cur(l,t,i,e,False{}),B.new(0)) : C.Cur & B.Bytes}}
  GotString{n: U32,u: T.Tree<U32>,prefix: String,tail: String,wire: {s == (prefix ++ C.nul()) ++ tail : String},
    read: D.Read<B.Bytes,l,t,e,ok,C.cstr(K.cur(l,t,i,e,ok)),K.bytes(n,u),tail>,image: I.Encoded<C.cstr.enc(K.bytes(n,u)),prefix ++ C.nul(),lim>,
    length: {String.length(prefix) == U32.to_nat(n) : Nat}}

def space(+p: String,+r: String,+lim: Nat,room: N.lt(Nat.add(String.length((p ++ C.nul()) ++ r),3n),lim)) -> N.lt(Nat.add(String.length(p),4n),lim):
  +n = String.length(p)
  +k = String.length((p ++ C.nul()) ++ r)
  %Equal.sym(Nat,Nat.add(n,4n),1n+Nat.add(n,3n),N.add_succ(n,3n)) : N.lt(_,lim)
  N.lt_of_le_of_lt(Nat.add(1n+n,3n),Nat.add(k,3n),lim,N.add_le_add_right(1n+n,k,3n,Str.consumes(p,r)),room)

def got(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+ok: Bool,+s: String,+p: String,+r: String,+lim: Nat,
  eq: {s == (p ++ C.nul()) ++ r : String},+store: K.Store<l,t,lim>,+span: K.Span<l,t,i,e,(p ++ C.nul()) ++ r>,
  room: N.lt(Nat.add(String.length(p),4n),lim),cap: N.le(lim,L.pow2(32n)),found: Str.Found<l,t,i,e,ok,p,r>) -> Scan<l,t,i,e,ok,s,lim>:
  Str.ReadNul{+j,+width,step,rest} = found
  +n = U32.sub(j,i)
  +m = Cut.count(l,i,n)
  +u = Cut.tree(l,t,i,n)
  +view = D.transport(l,t,i,e,(p ++ C.nul()) ++ r,p ++ (C.nul() ++ r),P.append_assoc(p,C.nul(),r),span)
  +size = I.length(m,u,p,Slice.slice_text(l,t,i,e,n,p,C.nul() ++ r,lim,store,Equal.sym(Nat,U32.to_nat(n),String.length(p),width),view))
  GotString{m,u,p,r,eq,D.Read{U32.add(j,1),step,rest},Slice.cstr_image(l,t,i,e,j,p,r,lim,store,width,room,cap,span),size}

def classified(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+ok: Bool,+s: String,+lim: Nat,
  +store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,s>,room: N.lt(Nat.add(String.length(s),3n),lim),cap: N.le(lim,L.pow2(32n)),first: Model.First<s>) -> Scan<l,t,i,e,ok,s,lim>:
  match first:
    case Model.NoNul{clean}: NoString{Miss.miss(l,t,i,e,ok,s,lim,store,span,clean)}
    case Model.FoundNul{+p,+r,+eq,clean}:
      +part = D.transport(l,t,i,e,s,(p ++ C.nul()) ++ r,eq,span)
      got(l,t,i,e,ok,s,p,r,lim,eq,store,part,
        space(p,r,lim,(%eq : N.lt(Nat.add(String.length(_),3n),lim); room)),cap,
        Str.found(l,t,i,e,ok,p,r,lim,store,part,clean))

def scan(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+ok: Bool,+s: String,+lim: Nat,
  store: K.Store<l,t,lim>,span: K.Span<l,t,i,e,s>,room: N.lt(Nat.add(String.length(s),3n),lim),cap: N.le(lim,L.pow2(32n))) -> Scan<l,t,i,e,ok,s,lim>:
  classified(l,t,i,e,ok,s,lim,store,span,room,cap,Model.split(s))
