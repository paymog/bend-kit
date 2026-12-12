import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-counted-proof.bend as D
import ./decode-fields-proof.bend as R
import ./decode-values-proof.bend as V
import ./encode-counted-proof.bend as Enc
import ./encode-image-proof.bend as I
import ./encode-lanes-proof.bend as E
import ./decode-frame-proof.bend as F
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def read_item(wide: Bool) -> C.Cur -> C.Cur & U32:
  match wide:
    case True{}: C.u32s
    case False{}: C.u16s
def raw(+wide: Bool,+v: U32) -> String: Bool.pick(String,wide,E.m32(v),E.m16(v))

def text(+wide: Bool,xs: List<&2,U32>) -> String:
  match xs:
    case Nil{}: SNil{}
    case Con{+x,t}: raw(wide,x) ++ text(wide,t)

def fit(+wide: Bool,+v: U32) -> Type:
  match wide:
    case True{}: Unit
    case False{}: {U32.shrn(v,16n) == 0 : U32}

def fits(+wide: Bool,xs: List<&2,U32>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{x,t}: fit(wide,x) & fits(wide,t)

def read(+wide: Bool,+v: U32,+lim: Nat,valid: fit(wide,v)) ->
  @+len: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+end: U32 -> @+ok: Bool -> @+r: String -> K.Store<len,t,lim> -> K.Span<len,t,i,end,raw(wide,v) ++ r> ->
     R.Read<U32,len,t,end,ok,read_item(wide,K.cur(len,t,i,end,ok)),v,r>:
  match wide:
    case True{}: len => t => i => end => ok => r => store => span => V.u32(len,t,i,end,ok,r,lim,v,store,span)
    case False{}: len => t => i => end => ok => r => store => span => V.u16(len,t,i,end,ok,r,lim,v,store,span,valid)

def length(xs: List<&2,U32>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{_,t}: 1n+length(t)

def values(xs: List<&2,U32>) -> List<&1,U32>:
  match xs:
    case Nil{}: Nil{}
    case Con{x,t}: Con{x,values(t)}

type Plan<-wide: Bool,-xs: List<&2,U32>,-lim: Nat> is Type:
  Planned{steps: D.Items<U32,read_item(wide),lim>,linked: D.linked(U32,read_item(wide),lim,steps),
    decoded: {D.values(U32,read_item(wide),lim,steps) == values(xs) : List<&1,U32>},
    size: {D.count(U32,read_item(wide),lim,steps) == length(xs) : Nat},bytes: {D.text(U32,read_item(wide),lim,steps) == text(wide,xs) : String}}

def push(+wide: Bool,+x: U32,+xs: List<&2,U32>,+lim: Nat,valid: fit(wide,x),p: Plan<wide,xs,lim>) -> Plan<wide,Con{x,xs},lim>:
  Planned{xs0,link,xval,xlen,xtext} = p
  Planned{D.ItemThen{raw(wide,x),text(wide,xs),length(xs),x,read(wide,x,lim,valid),xs0},
    (Equal.sym(String,D.text(U32,read_item(wide),lim,xs0),text(wide,xs),xtext),
     Equal.sym(Nat,D.count(U32,read_item(wide),lim,xs0),length(xs),xlen),link),
    Equal.cong(List<&1,U32>,List<&1,U32>,ys => Con{x,ys},D.values(U32,read_item(wide),lim,xs0),values(xs),xval),{==},{==}}

def plan(+wide: Bool,+xs: List<&2,U32>,+lim: Nat,valid: fits(wide,xs)) -> Plan<wide,xs,lim>:
  match xs:
    case Nil{}: Planned{D.NoItems{},Unit{},{==},{==},{==}}
    case Con{+x,+t}:
      (head,tail) = valid
      push(wide,x,t,lim,head,plan(wide,t,lim,tail))

def list_read(~wide: Bool,+xs: List<&2,U32>,+n: U32,+lim: Nat,+l: U32,+t: T.Tree<U32>,+i: U32,+end: U32,+ok: Bool,+tail: String,
  store: K.Store<l,t,lim>,width: {U32.to_nat(n) == length(xs) : Nat},narrow: {U32.shrn(n,16n) == 0 : U32},
  span: K.Span<l,t,i,end,E.m16(n) ++ (text(wide,xs) ++ tail)>,p: Plan<wide,xs,lim>) ->
  R.Read<List<&1,U32>,l,t,end,ok,C.list16(~U32,~read_item(wide),K.cur(l,t,i,end,ok)),values(xs),tail>:
  Planned{steps,valid,vs,ct,st} = p
  %vs : R.Read<List<&1,U32>,l,t,end,ok,C.list16(~U32,~read_item(wide),K.cur(l,t,i,end,ok)),_,tail>
  D.list16(~U32,~read_item(wide),l,t,i,end,ok,lim,tail,store,n,steps,valid,
    (%Equal.sym(Nat,D.count(U32,read_item(wide),lim,steps),length(xs),ct) : {U32.to_nat(n) == _ : Nat}; width),narrow,
    (%Equal.sym(String,D.text(U32,read_item(wide),lim,steps),text(wide,xs),st) : K.Span<l,t,i,end,E.m16(n) ++ (_ ++ tail)>; span))

def packed(+wide: Bool,xs: List<&2,U32>) -> List<&1,B.Bytes>:
  match wide:
    case True{}: C.be32s(xs)
    case False{}: C.be16s(xs)

def packed_item(+wide: Bool,+v: U32) -> B.Bytes:
  match wide:
    case True{}: C.be32(v)
    case False{}: C.be16(v)

def packed_cons(wide: Bool,+x: U32,+xs: List<&2,U32>) -> {packed(wide,Con{x,xs}) == Con{packed_item(wide,x),packed(wide,xs)} : List<&1,B.Bytes>}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def packed_nil(wide: Bool) -> {packed(wide,Nil{}) == Nil{} : List<&1,B.Bytes>}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def img_item(wide: Bool,+v: U32,+lim: Nat,room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> I.Encoded<packed_item(wide,v),raw(wide,v),lim>:
  match wide:
    case True{}: I.be32(v,lim,room,cap)
    case False{}: I.be16(v,lim,N.lt_of_le_of_lt(5n,7n,lim,{==},room),cap)

def pieces(+wide: Bool,+xs: List<&2,U32>,+lim: Nat,+room: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) -> I.Pieces<packed(wide,xs),text(wide,xs),lim>:
  match xs:
    case Nil{}:
      %Equal.sym(List<&1,B.Bytes>,packed(wide,Nil{}),Nil{},packed_nil(wide)) : I.Pieces<_,SNil{},lim>
      I.nil(lim)
    case Con{+x,+tail}:
      %Equal.sym(List<&1,B.Bytes>,packed(wide,xs),Con{packed_item(wide,x),packed(wide,tail)},packed_cons(wide,x,tail)) : I.Pieces<_,text(wide,xs),lim>
      I.cons(packed_item(wide,x),packed(wide,tail),raw(wide,x),text(wide,tail),lim,img_item(wide,x,lim,room,cap),pieces(wide,tail,lim,room,cap))

def count32(+xs: List<&2,U32>) -> U32:
  match xs:
    case Nil{}: 0
    case Con{_,t}: U32.add(count32(t),1)

def count_packed(+wide: Bool,+xs: List<&2,U32>) -> {Enc.count(packed(wide,xs)) == count32(xs) : U32}:
  match xs:
    case Nil{}:
      %Equal.sym(List<&1,B.Bytes>,packed(wide,Nil{}),Nil{},packed_nil(wide)) : {Enc.count(_) == 0 : U32}
      {==}
    case Con{+x,+t}:
      %Equal.sym(List<&1,B.Bytes>,packed(wide,xs),Con{packed_item(wide,x),packed(wide,t)},packed_cons(wide,x,t)) : {Enc.count(_) == count32(xs) : U32}
      %Equal.sym(U32,Enc.count(packed(wide,t)),count32(t),count_packed(wide,t)) : {U32.add(_,1) == count32(xs) : U32}
      {==}

def image(+wide: Bool,+xs: List<&2,U32>,+lim: Nat,+headroom: N.lt(7n,lim),
  room: N.lt(Nat.add(String.length(E.m16(count32(xs)) ++ text(wide,xs)),3n),lim),+cap: N.le(lim,L.pow2(32n))) ->
  I.Encoded<C.n16(packed(wide,xs)),E.m16(count32(xs)) ++ text(wide,xs),lim>:
  Enc.image(packed(wide,xs),count32(xs),text(wide,xs),lim,count_packed(wide,xs),Enc.header(packed(wide,xs)),pieces(wide,xs,lim,headroom,cap),
    N.lt_of_le_of_lt(5n,7n,lim,{==},headroom),room,cap)

def measured(+xs: List<&2,U32>,+lim: Nat,+room: N.lt(length(xs),lim),+cap: N.le(lim,L.pow2(32n))) -> {U32.to_nat(count32(xs)) == length(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_,+t}:
      +n = length(t)
      +small = N.lt_of_le_of_lt(n,1n+n,lim,N.le_add_left(n,1n),room)
      +ct = count32(t)
      +en = measured(t,lim,small,cap)
      +next_room : N.lt(Nat.add(U32.to_nat(ct),1n),lim) = (
        %Equal.sym(Nat,U32.to_nat(ct),n,en) : N.lt(Nat.add(_,1n),lim);
        %Equal.sym(Nat,Nat.add(n,1n),1n+n,N.add_comm(n,1n)) : N.lt(_,lim); room)
      Equal.trans(Nat,U32.to_nat(U32.add(ct,1)),Nat.add(U32.to_nat(ct),1n),1n+n,
        F.bounded_add(ct,1,1n,1n,lim,{==},{==},next_room,cap),
        (%Equal.sym(Nat,U32.to_nat(ct),n,en) : {Nat.add(_,1n) == 1n+n : Nat}; N.add_comm(n,1n)))

def dup(xs: List<&2,U32>) -> {C.dup(values(xs)) == xs : List<&2,U32>}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+tail}:
      Equal.cong(List<&2,U32>,List<&2,U32>,ys => Con{x,ys},C.dup(values(tail)),tail,dup(tail))
