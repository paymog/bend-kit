import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./decode-counted-proof.bend as D
import ./decode-fields-proof.bend as R
import ./decode-values-proof.bend as V
import ./decode-frame-proof.bend as Frame
import ./encode-counted-proof.bend as Enc
import ./encode-fields-proof.bend as E
import ./encode-lanes-proof.bend as W
import ./encode-image-proof.bend as I
import ./feed-proof.bend as F
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Cell is Data:
  SqlNull{}
  SqlValue{len: U32,tree: T.Tree<U32>}

def Cells() -> Data: List<&2,Cell>
def Val() -> Type: Maybe<&1,B.Bytes>

def value(x: Cell) -> Val():
  match x:
    case SqlNull{}: None{}
    case SqlValue{n,t}: Some{K.bytes(n,t)}

def raw(x: Cell) -> String:
  match x:
    case SqlNull{}: W.m32(4294967295)
    case SqlValue{+n,t}: W.m32(n) ++ F.octets(n,t)

def text(xs: Cells()) -> String:
  match xs:
    case Nil{}: SNil{}
    case Con{x,tail}: raw(x) ++ text(tail)

def values(xs: Cells()) -> List<&1,Val()>:
  match xs:
    case Nil{}: Nil{}
    case Con{x,tail}: Con{value(x),values(tail)}

def legal(x: Cell,+lim: Nat) -> Data:
  match x:
    case SqlNull{}: Unit
    case SqlValue{n,t}: +Sigma<K.Store<n,t,lim>, _ => +Sigma<{U32.is_eq(n,4294967295) == False{} : Bool}, _ => N.lt(Nat.add(U32.to_nat(n),7n),lim)>>

def all(xs: Cells(),+lim: Nat) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{x,tail}: legal(x,lim) & all(tail,lim)

def item(x: Cell,+lim: Nat,vd: legal(x,lim)) ->
  @+l: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+e: U32 -> @+ok: Bool -> @+r: String -> K.Store<l,t,lim> -> K.Span<l,t,i,e,raw(x) ++ r> ->
    R.Read<Val(),l,t,e,ok,C.col(K.cur(l,t,i,e,ok)),value(x),r>:
  match x:
    case SqlNull{}: l => t => i => e => ok => r => store => span => V.null(l,t,i,e,ok,r,lim,store,span)
    case SqlValue{+n,+u}:
      (field,(nonnull,_)) = vd
      l => t => i => e => ok => r => store => span => V.some(l,t,i,e,ok,n,u,r,lim,store,field,nonnull,
        R.transport(l,t,i,e,raw(x) ++ r,W.m32(n) ++ (F.octets(n,u) ++ r),P.append_assoc(W.m32(n),F.octets(n,u),r),span))

def encoded_item(x: Cell,+lim: Nat,vd: legal(x,lim),room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n))) -> I.Encoded<C.value(value(x)),raw(x),lim>:
  match x:
    case SqlNull{}: E.null(lim,room,cap)
    case SqlValue{+n,+u}:
      (field,(_,fit)) = vd
      E.some(n,u,lim,field,fit,cap)

def length(xs: Cells()) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{_,tail}: 1n+length(tail)

def count(xs: Cells()) -> U32:
  match xs:
    case Nil{}: 0
    case Con{_,tail}: U32.add(count(tail),1)

def counted(+xs: Cells(),+lim: Nat,+room: N.lt(length(xs),lim),+cap: N.le(lim,L.pow2(32n))) -> {U32.to_nat(count(xs)) == length(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_,+t}:
      +k = length(t)
      +n = count(t)
      +e = counted(t,lim,N.lt_of_le_of_lt(k,1n+k,lim,N.le_add_left(k,1n),room),cap)
      +w : N.lt(Nat.add(U32.to_nat(n),1n),lim) = (%Equal.sym(Nat,U32.to_nat(n),k,e) : N.lt(Nat.add(_,1n),lim); %Equal.sym(Nat,Nat.add(k,1n),1n+k,N.add_comm(k,1n)) : N.lt(_,lim); room)
      Equal.trans(Nat,U32.to_nat(U32.add(n,1)),Nat.add(U32.to_nat(n),1n),1n+k,Frame.bounded_add(n,1,1n,1n,lim,{==},{==},w,cap),
        (%Equal.sym(Nat,U32.to_nat(n),k,e) : {Nat.add(_,1n) == 1n+k : Nat}; N.add_comm(k,1n)))

def count_encoded(+xs: Cells()) -> {Enc.count(C.values(values(xs))) == count(xs) : U32}:
  match xs:
    case Nil{}: {==}
    case Con{+x,+tail}:
      %Equal.sym(U32,Enc.count(C.values(values(tail))),count(tail),count_encoded(tail)) : {U32.add(_,1) == count(xs) : U32}
      {==}

type Plan<-xs: Cells(),-lim: Nat> is Type:
  ColumnPlan{items: D.Items<Val(),C.col,lim>,valid: D.linked(Val(),C.col,lim,items),pieces: I.Pieces<C.values(values(xs)),text(xs),lim>,
    selected: {D.values(Val(),C.col,lim,items) == values(xs) : List<&1,Val()>},
    width: {D.count(Val(),C.col,lim,items) == length(xs) : Nat},wire: {D.text(Val(),C.col,lim,items) == text(xs) : String}}

def cons(+x: Cell,+xs: Cells(),+lim: Nat,+vd: legal(x,lim),room: N.lt(7n,lim),cap: N.le(lim,L.pow2(32n)),r: Plan<xs,lim>) -> Plan<Con{x,xs},lim>:
  ColumnPlan{items,link,pieces,vs,ct,wire} = r
  ColumnPlan{D.ItemThen{raw(x),text(xs),length(xs),value(x),item(x,lim,vd),items},
    (Equal.sym(String,D.text(Val(),C.col,lim,items),text(xs),wire),Equal.sym(Nat,D.count(Val(),C.col,lim,items),length(xs),ct),link),
    I.cons(C.value(value(x)),C.values(values(xs)),raw(x),text(xs),lim,encoded_item(x,lim,vd,room,cap),pieces),
    Equal.cong(List<&1,Val()>,List<&1,Val()>,ys => Con{value(x),ys},D.values(Val(),C.col,lim,items),values(xs),vs),{==},{==}}

def plan(+xs: Cells(),+lim: Nat,valid: all(xs,lim),+room: N.lt(7n,lim),+cap: N.le(lim,L.pow2(32n))) -> Plan<xs,lim>:
  match xs:
    case Nil{}: ColumnPlan{D.NoItems{},Unit{},I.nil(lim),{==},{==},{==}}
    case Con{+x,+tail}:
      (head,rest) = valid
      cons(x,tail,lim,head,room,cap,plan(tail,lim,rest,room,cap))

def wire(+xs: Cells()) -> String: W.m16(count(xs)) ++ text(xs)

def image(+xs: Cells(),+lim: Nat,pieces: I.Pieces<C.values(values(xs)),text(xs),lim>,headroom: N.lt(5n,lim),room: N.lt(Nat.add(String.length(wire(xs)),3n),lim),cap: N.le(lim,L.pow2(32n))) ->
  I.Encoded<C.n16(C.values(values(xs))),wire(xs),lim>:
  Enc.image(C.values(values(xs)),count(xs),text(xs),lim,count_encoded(xs),Enc.header(C.values(values(xs))),pieces,headroom,room,cap)

def ReadList(+xs: Cells(),+lim: Nat) -> Type:
  @+l: U32 -> @+t: T.Tree<U32> -> @+i: U32 -> @+e: U32 -> @+ok: Bool -> @+r: String -> K.Store<l,t,lim> -> K.Span<l,t,i,e,wire(xs) ++ r> ->
    R.Read<List<&1,Val()>,l,t,e,ok,C.list16(~Val(),~C.col,K.cur(l,t,i,e,ok)),values(xs),r>

def reader(+xs: Cells(),+lim: Nat,items: D.Items<Val(),C.col,lim>,valid: D.linked(Val(),C.col,lim,items),
  vs: {D.values(Val(),C.col,lim,items) == values(xs) : List<&1,Val()>},ct: {U32.to_nat(count(xs)) == D.count(Val(),C.col,lim,items) : Nat},
  st: {D.text(Val(),C.col,lim,items) == text(xs) : String},narrow: {U32.shrn(count(xs),16n) == 0 : U32}) -> ReadList(xs,lim):
  l => t => i => e => ok => r => store => span =>
    %vs : R.Read<List<&1,Val()>,l,t,e,ok,C.list16(~Val(),~C.col,K.cur(l,t,i,e,ok)),_,r>
    D.list16(~Val(),~C.col,l,t,i,e,ok,lim,r,store,count(xs),items,valid,ct,narrow,
      (%Equal.sym(String,D.text(Val(),C.col,lim,items),text(xs),st) : K.Span<l,t,i,e,W.m16(count(xs)) ++ (_ ++ r)>;
       R.transport(l,t,i,e,wire(xs) ++ r,W.m16(count(xs)) ++ (text(xs) ++ r),P.append_assoc(W.m16(count(xs)),text(xs),r),span)))

def prepare(+xs: Cells(),+lim: Nat,pack: Plan<xs,lim>,headroom: N.lt(5n,lim),room: N.lt(Nat.add(String.length(wire(xs)),3n),lim),cap: N.le(lim,L.pow2(32n)),
  measured: {U32.to_nat(count(xs)) == length(xs) : Nat},narrow: {U32.shrn(count(xs),16n) == 0 : U32}) ->
  I.Encoded<C.n16(C.values(values(xs))),wire(xs),lim> & ReadList(xs,lim):
  ColumnPlan{items,valid,pieces,vs,ct,st} = pack
  (image(xs,lim,pieces,headroom,room,cap),reader(xs,lim,items,valid,vs,
    (%Equal.sym(Nat,D.count(Val(),C.col,lim,items),length(xs),ct) : {U32.to_nat(count(xs)) == _ : Nat}; measured),st,narrow))
