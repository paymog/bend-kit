import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./cursor-compose-proof.bend as Cursor
import ./decode-fields-proof.bend as D
import ./encode-fields-proof.bend as Enc
import ./encode-image-proof.bend as I
import ./encode-word-proof.bend as W
import ./feed-proof.bend as F
import ./startup-wire-model.bend as Start
import ./nul-proof.bend as Z
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import ../lemmas/perfect.bend as KNat
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Names() -> Data: List<&2,+Sigma<U32,_ => T.Tree<U32>>>

def values(xs: Names()) -> List<&1,B.Bytes>:
  match xs:
    case Nil{}: Nil{}
    case Con{Tuple{n,t},tail}: Con{K.bytes(n,t),values(tail)}

def text(xs: Names()) -> String:
  match xs:
    case Nil{}: C.nul()
    case Con{Tuple{n,t},tail}: Start.cstr(n,t) ++ text(tail)

def count(xs: Names()) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{_,tail}: 1n+count(tail)

def valid(xs: Names(),+lim: Nat) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{Tuple{n,t},tail}:
      K.Store<n,t,lim> & {U32.is_eq(n,0) == False{} : Bool} & Z.NulFree(F.octets(n,t)) & N.lt(Nat.add(U32.to_nat(n),4n),lim) & valid(tail,lim)

def readable(xs: Names(),+lim: Nat) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{Tuple{n,t},tail}: K.Store<n,t,lim> & {U32.is_eq(n,0) == False{} : Bool} & Z.NulFree(F.octets(n,t)) & readable(tail,lim)

def prep_cons(+n: U32,+t: T.Tree<U32>,+xs: Names(),+lim: Nat,+store: K.Store<n,t,lim>,nz: {U32.is_eq(n,0) == False{} : Bool},clean: Z.NulFree(F.octets(n,t)),
  room: N.lt(Nat.add(U32.to_nat(n),4n),lim),cap: N.le(lim,L.pow2(32n)),result: I.Pieces<C.names.enc(values(xs)),text(xs),lim> & readable(xs,lim)) ->
  I.Pieces<C.names.enc(values(Con{(n,t),xs})),text(Con{(n,t),xs}),lim> & readable(Con{(n,t),xs},lim):
  (tail,rd) = result
  (I.cons(C.cstr.enc(K.bytes(n,t)),C.names.enc(values(xs)),Start.cstr(n,t),text(xs),lim,Enc.cstr(n,t,lim,store,room,cap),tail),(store,nz,clean,rd))

def prepare(+xs: Names(),+lim: Nat,proof: valid(xs,lim),+room: N.lt(4n,lim),+cap: N.le(lim,L.pow2(32n))) -> I.Pieces<C.names.enc(values(xs)),text(xs),lim> & readable(xs,lim):
  match xs:
    case Nil{}: (I.singleton(C.byte1(0),C.nul(),lim,I.byte(0,lim,room,cap)),Unit{})
    case Con{Tuple{+n,+t},+tail}:
      (store,(nz,(clean,(nr,rest)))) = proof
      prep_cons(n,t,tail,lim,store,nz,clean,nr,cap,prepare(tail,lim,rest,room,cap))

def enough(+xs: Names()) -> N.le(count(xs),String.length(text(xs))):
  match xs:
    case Nil{}: {==}
    case Con{Tuple{+n,+t},+tail}:
      +a = Start.cstr(n,t)
      +q = text(tail)
      %Equal.sym(Nat,String.length(a ++ q),Nat.add(String.length(a),String.length(q)),P.length_append(a,q)) : N.le(1n+count(tail),_)
      N.add_le_add(1n,count(tail),String.length(a),String.length(q),Start.head_room(F.octets(n,t)),enough(tail))

def stopped(f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,-acc: List<&1,B.Bytes>,span: K.Span<l,t,i,e,SNil{}>) ->
  D.Read<List<&1,B.Bytes>,l,t,e,True{},C.strs(f,C.Stop{K.cur(l,t,i,e,True{}),acc}),List.reverse(&1,B.Bytes,acc),SNil{}>:
  match f:
    case 0n: D.returned(List<&1,B.Bytes>,l,t,i,e,True{},List.reverse(&1,B.Bytes,acc),SNil{},span)
    case 1n+_: D.returned(List<&1,B.Bytes>,l,t,i,e,True{},List.reverse(&1,B.Bytes,acc),SNil{},span)

def finish(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,-acc: List<&1,B.Bytes>,store: K.Store<l,t,lim>,room: N.lt(3n,lim),cap: N.le(lim,L.pow2(32n)),span: K.Span<l,t,i,e,C.nul()>) ->
  D.Read<List<&1,B.Bytes>,l,t,e,True{},C.strs(f,C.strs.read(acc,C.cstr(K.cur(l,t,i,e,True{})))),List.reverse(&1,B.Bytes,acc),SNil{}>:
  D.bind(B.Bytes,List<&1,B.Bytes>,l,t,e,True{},C.cstr(K.cur(l,t,i,e,True{})),K.bytes(0,W.seed()),SNil{},r => C.strs(f,C.strs.read(acc,r)),List.reverse(&1,B.Bytes,acc),SNil{},
    D.cstr(l,t,i,e,True{},0,W.seed(),SNil{},lim,store,K.Store{{==},room,cap},span,Unit{}),j => q => stopped(f,l,t,j,e,acc,q))

def go(+f: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+n: U32,+u: T.Tree<U32>,-acc: List<&1,B.Bytes>,-answer: List<&1,B.Bytes>,
  nz: {U32.is_eq(n,0) == False{} : Bool},
  read: D.Read<List<&1,B.Bytes>,l,t,e,True{},C.strs(f,C.strs.read(Con{K.bytes(n,u),acc},C.cstr(K.cur(l,t,i,e,True{})))),answer,SNil{}>) ->
  D.Read<List<&1,B.Bytes>,l,t,e,True{},C.strs(1n+f,C.strs.read(acc,(K.cur(l,t,i,e,True{}),K.bytes(n,u)))),answer,SNil{}>:
  %Equal.sym(Bool,U32.is_eq(n,0),False{},nz) :
    D.Read<List<&1,B.Bytes>,l,t,e,True{},C.strs(1n+f,C.loop.pick(B.Bytes,B.Bytes,_,K.cur(l,t,i,e,True{}),K.bytes(n,u),acc)),answer,SNil{}>
  read

def read(+xs: Names(),+extra: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,-acc: List<&1,B.Bytes>,+store: K.Store<l,t,lim>,
  proof: readable(xs,lim),+room: N.lt(3n,lim),+cap: N.le(lim,L.pow2(32n)),span: K.Span<l,t,i,e,text(xs)>) ->
  D.Read<List<&1,B.Bytes>,l,t,e,True{},C.strs(Nat.add(count(xs),extra),C.strs.read(acc,C.cstr(K.cur(l,t,i,e,True{})))),List.reverse.go(&1,B.Bytes,acc,values(xs)),SNil{}>:
  match xs:
    case Nil{}: finish(extra,l,t,i,e,lim,acc,store,room,cap,span)
    case Con{Tuple{+n,+u},+tail}:
      (dst,(nz,(clean,rest))) = proof
      +f = Nat.add(count(tail),extra)
      +s = text(tail)
      -b = K.bytes(n,u)
      -out = List.reverse.go(&1,B.Bytes,acc,Con{b,values(tail)})
      D.bind(B.Bytes,List<&1,B.Bytes>,l,t,e,True{},C.cstr(K.cur(l,t,i,e,True{})),b,s,r => C.strs(1n+f,C.strs.read(acc,r)),out,SNil{},
        D.cstr(l,t,i,e,True{},n,u,s,lim,store,dst,span,clean),j => q => go(f,l,t,j,e,n,u,acc,out,nz,
          read(tail,extra,l,t,j,e,lim,Con{b,acc},store,rest,room,cap,q)))

def names(+xs: Names(),+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+lim: Nat,store: K.Store<l,t,lim>,
  proof: readable(xs,lim),room: N.lt(3n,lim),cap: N.le(lim,L.pow2(32n)),+span: K.Span<l,t,i,e,text(xs)>) ->
  D.Read<List<&1,B.Bytes>,l,t,e,True{},C.names.dec(K.cur(l,t,i,e,True{})),values(xs),SNil{}>:
  +n = count(xs)
  +s = text(xs)
  +extra = Nat.sub(String.length(s),n)
  -c = K.cur(l,t,i,e,True{})
  %Equal.sym(Nat,U32.to_nat(U32.sub(e,i)),String.length(s),Cursor.left_width(l,t,i,e,s,span)) :
    D.Read<List<&1,B.Bytes>,l,t,e,True{},C.strs(_,C.strs.read(Nil{},C.cstr(c))),values(xs),SNil{}>
  %KNat.add_sub(n,String.length(s),enough(xs)) : D.Read<List<&1,B.Bytes>,l,t,e,True{},C.strs(_,C.strs.read(Nil{},C.cstr(c))),values(xs),SNil{}>
  read(xs,extra,l,t,i,e,lim,Nil{},store,proof,room,cap,span)
