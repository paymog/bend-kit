import Base
import ./f32array.bend as A
import ./LAWS.bend as Laws
import ./codec-bridge.bend as Bridge
import ./codec-model.bend as C
import ./packed-proof.bend as B
import ./frame-proof.bend as F
import ./list-view-proof.bend as View
import ./trace-layout.bend as Trace
import ../lemmas/lemmas.bend as L
import ../lemmas/perfect.bend as P

def gather_view(+len: U32,+d: Nat,+xs: List<&2,A.Cell>,hd: P.lt(d,32n),cover: F.covers(len,d)) ->
  {A.to_list(A.F32Array{len,B.heap(d,xs)}) == View.gather(View.Packed{xs},U32.to_nat(len),Nil{}) : List<&2,F32>}:
  +n = U32.to_nat(len)
  Equal.trans(List<&2,F32>,A.to_list(A.F32Array{len,B.heap(d,xs)}),C.to_list(len,xs),View.gather(View.Packed{xs},n,Nil{}),
    Bridge.to_list_model(len,d,xs,hd,F.read_bounds(d,len,n,(len - 1 : U32),cover,Trace.logical_bounds(len))),View.read_top(len,n,xs,{==}))

def gather_lookup(ok: Bool,+len: U32,+d: Nat,+xs: List<&2,A.Cell>,+i: U32,
  e: {U32.is_lt(i,len) == ok : Bool},hd: P.lt(d,32n),cover: F.covers(len,d)) ->
  {Laws.value(A.get.if(ok,len,B.heap(d,xs),i)) == Laws.lookup_if(ok,View.gather(View.Packed{xs},U32.to_nat(len),Nil{}),U32.to_nat(i)) : Maybe<&2,F32>}:
  match ok:
    case False{}: {==}
    case True{}:
      +p = U32.to_nat(i)
      +n = U32.to_nat(len)
      +g = View.gather(View.Packed{xs},n,Nil{})
      +h : P.lt(p,n) = (%L.u32_is_lt_nat(i,len) : {_ == True{} : Bool}; e)
      +value = View.nth(g,p)
      +pick = C.peek(xs,i)
      +eq = Equal.trans(F32,value,View.observe(View.Packed{xs},p),pick,View.gather_point(n,View.Packed{xs},p,Nil{},h),
        Equal.cong(U32,F32,k => C.peek(xs,k),U32.from_nat(p),i,L.u32_from_to_nat(i)))
      Equal.trans(Maybe<&2,F32>,Laws.value(A.get.if(True{},len,B.heap(d,xs),i)),Some{pick},Some{value},
        F.get_ok(len,d,xs,i,hd,F.slot_bound(d,len,i,cover,h)),Equal.cong(F32,Maybe<&2,F32>,x => Some{x},pick,value,Equal.sym(F32,value,pick,eq)))

def get(+len: U32,+d: Nat,+xs: List<&2,A.Cell>,+i: U32,+hd: P.lt(d,32n),+cover: F.covers(len,d)) ->
  {Laws.at(A.F32Array{len,B.heap(d,xs)},i) == Laws.lookup(A.to_list(A.F32Array{len,B.heap(d,xs)}),U32.to_nat(i)) : Maybe<&2,F32>}:
  +p = U32.to_nat(i)
  +n = U32.to_nat(len)
  +g = View.gather(View.Packed{xs},n,Nil{})
  %Equal.sym(List<&2,F32>,A.to_list(A.F32Array{len,B.heap(d,xs)}),g,gather_view(len,d,xs,hd,cover)) :
    {Laws.at(A.F32Array{len,B.heap(d,xs)},i) == Laws.lookup(_,p) : Maybe<&2,F32>}
  %Equal.sym(Nat,View.length(g),n,
    Equal.trans(Nat,View.length(g),Nat.add(n,0n),n,View.gather_length(View.Packed{xs},n,Nil{}),Equal.sym(Nat,n,Nat.add(n,0n),P.add_zero(n)))) :
    {Laws.at(A.F32Array{len,B.heap(d,xs)},i) == Laws.lookup_if(Nat.is_lt(p,_),g,p) : Maybe<&2,F32>}
  %L.u32_is_lt_nat(i,len) : {Laws.at(A.F32Array{len,B.heap(d,xs)},i) == Laws.lookup_if(_,g,p) : Maybe<&2,F32>}
  gather_lookup(U32.is_lt(i,len),len,d,xs,i,{==},hd,cover)

def by_representation(+len: U32,-buf: Array<A.Cell>,valid: Laws.PackedBuffer(len,buf),+i: U32) ->
  {Laws.at(A.F32Array{len,buf},i) == Laws.lookup(A.to_list(A.F32Array{len,buf}),U32.to_nat(i)) : Maybe<&2,F32>}:
  match valid:
    case Tuple{+d,Tuple{+xs,Tuple{e,Tuple{hd,Tuple{_,cover}}}}}:
      %e : {Laws.at(A.F32Array{len,_},i) == Laws.lookup(A.to_list(A.F32Array{len,_}),U32.to_nat(i)) : Maybe<&2,F32>}
      get(len,d,xs,i,hd,cover)

def well_packed(a: A.F32Array,valid: Laws.Packed(a),+i: U32) ->
  {Laws.at(a,i) == Laws.lookup(A.to_list(a),U32.to_nat(i)) : Maybe<&2,F32>}:
  match a:
    case A.F32Array{+len,buf}: by_representation(len,buf,valid,i)
