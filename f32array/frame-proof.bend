import Base
import ./f32array.bend as A
import ./LAWS.bend as Laws
import ./packed-proof.bend as B
import ./codec-bridge.bend as Bridge
import ./codec-model.bend as C
import ./layout-proof.bend as G
import ./allocation-proof.bend as Alloc
import ./trim-proof.bend as Trim
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def covers(+len: U32,+d: Nat) -> Data:
  P.le(Nat.div(Nat.add(U32.to_nat(len),7n),8n),Nat.pow(2n,d))

def logical_slot(+len: U32,+i: Nat,+q: Nat,+r: Nat,hi: P.lt(i,U32.to_nat(len)),
  split: {i == Nat.add(Nat.mul(8n,q),r) : Nat}) -> P.lt(q,Nat.div(Nat.add(U32.to_nat(len),7n),8n)):
  +n = U32.to_nat(len)
  +bound = Nat.div(Nat.add(n,7n),8n)
  +m = Nat.mul(q,8n)
  +lo : P.le(m,i) = (%Equal.sym(Nat,i,Nat.add(Nat.mul(8n,q),r),split) : P.le(m,_)
    %N.mul_comm(8n,q) : P.le(_,Nat.add(Nat.mul(8n,q),r))
    N.le_add_right(Nat.mul(8n,q),r))
  %Equal.sym(Bool,Nat.is_lt(q,bound),Nat.is_lt(m,n),Alloc.ceil_cmp(q,n)) : {_ == True{} : Bool}
  N.lt_of_le_of_lt(m,i,n,lo,hi)

def slot_bound_split(+d: Nat,+len: U32,+i: Nat,+q: Nat,+r: Nat,covers: covers(len,d),hi: P.lt(i,U32.to_nat(len)),
  split: {i == Nat.add(Nat.mul(8n,q),r) : Nat}) -> P.lt(q,Nat.pow(2n,d)):
  N.lt_of_lt_of_le(q,Nat.div(Nat.add(U32.to_nat(len),7n),8n),Nat.pow(2n,d),logical_slot(len,i,q,r,hi,split),covers)

def slot_bound(+d: Nat,+len: U32,+i: U32,h: covers(len,d),hi: P.lt(U32.to_nat(i),U32.to_nat(len))) -> P.lt(U32.to_nat(B.slot(i)),Nat.pow(2n,d)):
  slot_bound_split(d,len,U32.to_nat(i),U32.to_nat(B.slot(i)),U32.to_nat(B.offset(i)),h,hi,G.split3(i))

def read_bounds(+d: Nat,+len: U32,n: Nat,+i: U32,+cover: covers(len,d),bounds: Trim.LogicalBounds(n,i,len)) -> Bridge.ListBounds(d,n,i):
  match n:
    case 0n: Unit{}
    case 1n++p:
      (h,b) = bounds
      (slot_bound(d,len,i,cover,h),read_bounds(d,len,p,(i - 1 : U32),cover,b))

def get_ok(+len: U32,+d: Nat,+xs: List<&2,A.Cell>,+i: U32,hd: P.lt(d,32n),hi: P.lt(U32.to_nat(B.slot(i)),Nat.pow(2n,d))) ->
  {Laws.value(A.get.if(True{},len,B.heap(d,xs),i)) == Some{C.peek(xs,i)} : Maybe<&2,F32>}:
  %Equal.sym(Array<A.Cell> & F32,A.peek(B.heap(d,xs),i),(B.heap(d,xs),C.peek(xs,i)),Bridge.peek_model(d,xs,i,hd,hi)) :
    {Laws.value(A.get.some(len,_)) == Some{C.peek(xs,i)} : Maybe<&2,F32>}
  {==}

def frame_written(jok: Bool,+len: U32,+d: Nat,+xs: List<&2,A.Cell>,+i: U32,+j: U32,+v: F32,
  +ej: {U32.is_lt(j,len) == jok : Bool},hn: {Nat.is_eq(U32.to_nat(i),U32.to_nat(j)) == False{} : Bool},
  +hd: P.lt(d,32n),+hc: P.le(Nat.pow(2n,d),B.size(xs)),cover: covers(len,d)) ->
  {Laws.value(A.get.if(jok,len,B.heap(d,B.update(xs,i,v)),j)) == Laws.value(A.get.if(jok,len,B.heap(d,xs),j)) : Maybe<&2,F32>}:
  match jok:
    case False{}: {==}
    case True{}:
      +a = U32.to_nat(B.slot(j))
      +b = Nat.pow(2n,d)
      +h = L.u32_is_lt_nat(j,len)
      +jcap = slot_bound(d,len,j,cover,(%h : {_ == True{} : Bool}; ej))
      +jx = N.lt_of_lt_of_le(a,b,B.size(xs),jcap,hc)
      +e = get_ok(len,d,B.update(xs,i,v),j,hd,jcap)
      +f = get_ok(len,d,xs,j,hd,jcap)
      +left = Laws.value(A.get.if(True{},len,B.heap(d,B.update(xs,i,v)),j))
      +right = Laws.value(A.get.if(True{},len,B.heap(d,xs),j))
      +u = C.peek(B.update(xs,i,v),j)
      +w = C.peek(xs,j)
      Equal.trans(Maybe<&2,F32>,left,Some{u},right,e,
        Equal.trans(Maybe<&2,F32>,Some{u},Some{w},right,
          Equal.cong(F32,Maybe<&2,F32>,x => Some{x},u,w,B.peek_frame(xs,i,j,v,hn,jx)),Equal.sym(Maybe<&2,F32>,right,Some{w},f)))

def frame_if(iok: Bool,+len: U32,+d: Nat,+xs: List<&2,A.Cell>,+i: U32,+j: U32,+v: F32,
  ei: {U32.is_lt(i,len) == iok : Bool},hn: {U32.is_eq(i,j) == False{} : Bool},
  +hd: P.lt(d,32n),+hc: P.le(Nat.pow(2n,d),B.size(xs)),+cover: covers(len,d)) ->
  {Laws.at(A.set.if(iok,len,B.heap(d,xs),i,v),j) == Laws.at(A.F32Array{len,B.heap(d,xs)},j) : Maybe<&2,F32>}:
  match iok:
    case False{}: {==}
    case True{}:
      +h = L.u32_is_lt_nat(i,len)
      +icap = slot_bound(d,len,i,cover,(%h : {_ == True{} : Bool}; ei))
      %B.poke(d,xs,i,v,hd,icap,hc) : {Laws.value(A.get.if(U32.is_lt(j,len),len,_,j)) == Laws.at(A.F32Array{len,B.heap(d,xs)},j) : Maybe<&2,F32>}
      frame_written(U32.is_lt(j,len),len,d,xs,i,j,v,{==},(%B.word_eq(i,j) : {_ == False{} : Bool}; hn),hd,hc,cover)

def frame(+len: U32,+d: Nat,+xs: List<&2,A.Cell>,+i: U32,+j: U32,+v: F32,
  hn: {U32.is_eq(i,j) == False{} : Bool},hd: P.lt(d,32n),hc: P.le(Nat.pow(2n,d),B.size(xs)),cover: covers(len,d)) ->
  {Laws.at(A.set(A.F32Array{len,B.heap(d,xs)},i,v),j) == Laws.at(A.F32Array{len,B.heap(d,xs)},j) : Maybe<&2,F32>}:
  frame_if(U32.is_lt(i,len),len,d,xs,i,j,v,{==},hn,hd,hc,cover)

def by_representation(+len: U32,-buf: Array<A.Cell>,valid: Laws.PackedBuffer(len,buf),+i: U32,+j: U32,+v: F32,hn: {U32.is_eq(i,j) == False{} : Bool}) ->
  {Laws.at(A.set(A.F32Array{len,buf},i,v),j) == Laws.at(A.F32Array{len,buf},j) : Maybe<&2,F32>}:
  match valid:
    case Tuple{+d,Tuple{+xs,Tuple{e,Tuple{hd,Tuple{hc,cover}}}}}:
      %e : {Laws.at(A.set(A.F32Array{len,_},i,v),j) == Laws.at(A.F32Array{len,_},j) : Maybe<&2,F32>}
      frame(len,d,xs,i,j,v,hn,hd,hc,cover)

def well_packed(a: A.F32Array,valid: Laws.Packed(a),+i: U32,+j: U32,+v: F32,hn: {U32.is_eq(i,j) == False{} : Bool}) ->
  {Laws.at(A.set(a,i,v),j) == Laws.at(a,j) : Maybe<&2,F32>}:
  match a:
    case A.F32Array{+len,buf}: by_representation(len,buf,valid,i,j,v,hn)
