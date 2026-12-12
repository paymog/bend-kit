import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-counted-proof.bend as D
import ./decode-fields-proof.bend as R
import ./decode-frame-proof.bend as Frame
import ./encode-counted-proof.bend as Enc
import ./encode-lanes-proof.bend as W
import ./encode-image-proof.bend as I
import ./back-field-proof.bend as Field
import ./back-wire-proof.bend as Back
import ./frame-header-proof.bend as H
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Fields() -> Data: List<&2,Field.FieldSpec>

def values(xs: Fields()) -> List<&1,C.Field>:
  match xs:
    case Nil{}: Nil{}
    case Con{x,tail}: Con{Field.value(x),values(tail)}

def text(xs: Fields()) -> String:
  match xs:
    case Nil{}: SNil{}
    case Con{x,tail}: Field.raw(x) ++ text(tail)

def length(xs: Fields()) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{_,tail}: 1n+length(tail)

def count(xs: Fields()) -> U32:
  match xs:
    case Nil{}: 0
    case Con{_,tail}: U32.add(count(tail),1)

def count_exact(+xs: Fields(),+lim: Nat,+room: N.lt(length(xs),lim),+cap: N.le(lim,L.pow2(32n))) -> {U32.to_nat(count(xs)) == length(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_,+t}:
      +k = length(t)
      +n = count(t)
      +e = count_exact(t,lim,N.lt_of_le_of_lt(k,1n+k,lim,N.le_add_left(k,1n),room),cap)
      +w : N.lt(Nat.add(U32.to_nat(n),1n),lim) = (%Equal.sym(Nat,U32.to_nat(n),k,e) : N.lt(Nat.add(_,1n),lim); %Equal.sym(Nat,Nat.add(k,1n),1n+k,N.add_comm(k,1n)) : N.lt(_,lim); room)
      Equal.trans(Nat,U32.to_nat(U32.add(n,1)),Nat.add(U32.to_nat(n),1n),1n+k,Frame.bounded_add(n,1,1n,1n,lim,{==},{==},w,cap),
        (%Equal.sym(Nat,U32.to_nat(n),k,e) : {Nat.add(_,1n) == 1n+k : Nat}; N.add_comm(k,1n)))

def count_encoded(+xs: Fields()) -> {Enc.count(C.fields.enc(values(xs))) == count(xs) : U32}:
  match xs:
    case Nil{}: {==}
    case Con{Field.FieldSpec{_,_,_,_,_,_,_,_},+tail}:
      %Equal.sym(U32,Enc.count(C.fields.enc(values(tail))),count(tail),count_encoded(tail)) : {U32.add(_,1) == count(xs) : U32}
      {==}

def valid(xs: Fields(),+lim: Nat) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{x,tail}: Field.legal(x,lim) & valid(tail,lim)

type Plan<-xs: Fields(),-lim: Nat> is Type:
  FieldPlan{items: D.Items<C.Field,C.field,lim>,valid: D.linked(C.Field,C.field,lim,items),pieces: I.Pieces<C.fields.enc(values(xs)),text(xs),lim>,
    selected: {D.values(C.Field,C.field,lim,items) == values(xs) : List<&1,C.Field>},
    width: {D.count(C.Field,C.field,lim,items) == length(xs) : Nat},wire: {D.text(C.Field,C.field,lim,items) == text(xs) : String}}

def cons(+x: Field.FieldSpec,+xs: Fields(),+lim: Nat,
  head: I.Encoded<Field.encoded(x),Field.raw(x),lim> & Field.readable(x,lim),tail: Plan<xs,lim>) -> Plan<Con{x,xs},lim>:
  Field.FieldSpec{+n,+t,+tab,+col,+oid,+sz,+mod,+fmt} = x
  (image,ready) = head
  FieldPlan{items,link,pieces,vs,ct,wire} = tail
  FieldPlan{D.ItemThen{Field.raw(x),text(xs),length(xs),Field.value(x),Field.read(x,lim,ready),items},
    (Equal.sym(String,D.text(C.Field,C.field,lim,items),text(xs),wire),Equal.sym(Nat,D.count(C.Field,C.field,lim,items),length(xs),ct),link),
    I.cons(Field.encoded(x),C.fields.enc(values(xs)),Field.raw(x),text(xs),lim,image,pieces),
    Equal.cong(List<&1,C.Field>,List<&1,C.Field>,ys => Con{Field.value(x),ys},D.values(C.Field,C.field,lim,items),values(xs),vs),{==},{==}}

def plan(+xs: Fields(),+lim: Nat,proof: valid(xs,lim),+headroom: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) -> Plan<xs,lim>:
  match xs:
    case Nil{}: FieldPlan{D.NoItems{},Unit{},I.nil(lim),{==},{==},{==}}
    case Con{+x,+tail}:
      (head,rest) = proof
      cons(x,tail,lim,Field.image(x,lim,head,headroom,cap),plan(tail,lim,rest,headroom,cap))

def wire(+xs: Fields()) -> String: W.m16(count(xs)) ++ text(xs)

def reader(+xs: Fields(),+lim: Nat,items: D.Items<C.Field,C.field,lim>,valid: D.linked(C.Field,C.field,lim,items),
  vs: {D.values(C.Field,C.field,lim,items) == values(xs) : List<&1,C.Field>},ct: {U32.to_nat(count(xs)) == D.count(C.Field,C.field,lim,items) : Nat},
  st: {D.text(C.Field,C.field,lim,items) == text(xs) : String},narrow: {U32.shrn(count(xs),16n) == 0 : U32}) ->
  Frame.BackBody(84,C.RowDescription{values(xs)},wire(xs),lim):
  l => t => i => e => store => span =>
    Back.one(List<&1,C.Field>,l,t,e,C.list16(~C.Field,~C.field,K.cur(l,t,i,e,True{})),values(xs),v => C.RowDescription{v},
      (%vs : R.Read<List<&1,C.Field>,l,t,e,True{},C.list16(~C.Field,~C.field,K.cur(l,t,i,e,True{})),_,SNil{}>;
       D.list16(~C.Field,~C.field,l,t,i,e,True{},lim,SNil{},store,count(xs),items,valid,ct,narrow,
         (%Equal.sym(String,D.text(C.Field,C.field,lim,items),text(xs),st) : K.Span<l,t,i,e,W.m16(count(xs)) ++ (_ ++ SNil{})>;
          %Equal.sym(String,text(xs) ++ SNil{},text(xs),P.append_nil(text(xs))) : K.Span<l,t,i,e,W.m16(count(xs)) ++ _>; span))))

def roundtrip(+xs: Fields(),+lim: Nat,pack: Plan<xs,lim>,headroom: N.lt(5n,lim),room: N.lt(Nat.add(String.length(wire(xs)),3n),lim),+cap: N.le(lim,L.pow2(32n)),
  measured: {U32.to_nat(count(xs)) == length(xs) : Nat},narrow: {U32.shrn(count(xs),16n) == 0 : U32},
  frame_room: N.lt(Nat.add(String.length(wire(xs)),8n),lim),legal: {H.legal(U32.add(Frame.len_of(C.n16(C.fields.enc(values(xs)))),4)) == True{} : Bool}) ->
  Back.next(C.encode.back(C.RowDescription{values(xs)}),C.RowDescription{values(xs)}):
  FieldPlan{items,valid,pieces,vs,ct,st} = pack
  bs = C.fields.enc(values(xs))
  Back.body(84,lim,wire(xs),C.n16(bs),C.RowDescription{values(xs)},frame_room,cap,legal,
    reader(xs,lim,items,valid,vs,(%Equal.sym(Nat,D.count(C.Field,C.field,lim,items),length(xs),ct) : {U32.to_nat(count(xs)) == _ : Nat}; measured),st,narrow),
    Enc.image(bs,count(xs),text(xs),lim,count_encoded(xs),Enc.header(bs),pieces,headroom,room,cap))
