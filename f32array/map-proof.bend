import Base
import ./f32array.bend as A
import ./LAWS.bend as Laws
import ./packed-proof.bend as B
import ./frame-proof.bend as F
import ./codec-model.bend as C
import ./layout-proof.bend as G
import ./allocation-proof.bend as Alloc
import ./trace-layout.bend as Trace
import ./trim-proof.bend as Trim
import ./list-view-proof.bend as V
import ./list-build-proof.bend as Build
import ./list-roundtrip-proof.bend as Size
import ./list-access-proof.bend as Access
import ./map-cells-proof.bend as M
import ./map-lane-proof.bend as Lane
import ./map-view-proof.bend as View
import ../lemmas/lemmas.bend as L
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def trim_index(part: Bool,+len: U32,+d: Nat,e: {U32.is_ne(B.offset(len),0) == part : Bool},cover: F.covers(len,d)) -> Trim.TrimIndex(part,len,d):
  match part:
    case False{}: Unit{}
    case True{}:
      +q = U32.to_nat(B.slot(len))
      +r = U32.to_nat(B.offset(len))
      +n = U32.to_nat(len)
      +x = Nat.mul(8n,q)
      +need = Nat.div(Nat.add(n,7n),8n)
      +tail = Trace.nonzero_positive(r,B.offset(len),{==},e)
      +greater : P.lt(Nat.mul(q,8n),n) =
        (%Equal.sym(Nat,n,Nat.add(x,r),G.split3(len)) : P.lt(Nat.mul(q,8n),_)
         %N.mul_comm(8n,q) : P.lt(_,Nat.add(x,r))
         Trace.positive_add(x,r,tail))
      +h : P.lt(q,need) = (%Equal.sym(Bool,Nat.is_lt(q,need),Nat.is_lt(Nat.mul(q,8n),n),Alloc.ceil_cmp(q,n)) : {_ == True{} : Bool}; greater)
      N.lt_of_lt_of_le(q,need,Nat.pow(2n,d),h,cover)

def trim(+len: U32,+d: Nat,+xs: List<&2,A.Cell>,+hd: P.lt(d,32n),hc: P.le(Nat.pow(2n,d),B.size(xs)),+cover: F.covers(len,d)) ->
  {A.to_list(A.F32Array{len,A.trim(B.heap(d,xs),len)}) == A.to_list(A.F32Array{len,B.heap(d,xs)}) : List<&2,F32>}:
  +partial = U32.is_ne(B.offset(len),0)
  +n = U32.to_nat(len)
  +j = (len - 1 : U32)
  Trim.trim_if_model(partial,len,d,xs,hd,hc,trim_index(partial,len,d,{==},cover),
    F.read_bounds(d,len,n,j,cover,Trace.logical_bounds(len)),F.read_bounds(d,len,n,j,cover,Trace.logical_bounds(len)),Trace.logical_bounds(len))

def observe_cells(~f: F32 -> F32,+m: Nat,+xs: List<&2,A.Cell>,+i: U32,h: P.lt(U32.to_nat(B.slot(i)),m),
  room: P.le(m,B.size(xs)),fit: P.le(m,L.pow2(30n))) -> {C.peek(M.run(~f,m,xs,0),i) == f(C.peek(xs,i)) : F32}:
  +q = U32.to_nat(B.slot(i))
  +out = M.run(~f,m,xs,0)
  +old = M.read(xs,q)
  +mapped = A.map.cell(~f,old)
  +e : {M.read(out,q) == mapped : A.Cell} = M.point(~f,m,xs,0,q,h,room,fit)
  Equal.trans(F32,C.peek(out,i),A.lane(mapped,B.offset(i)),f(C.peek(xs,i)),
    Equal.cong(A.Cell,F32,x => A.lane(x,B.offset(i)),M.read(out,q),mapped,e),Lane.lane(~f,old,i))

def observation(~f: F32 -> F32,+len: U32,+xs: List<&2,A.Cell>,+i: U32,hi: P.lt(U32.to_nat(i),U32.to_nat(len)),
  exact: {U32.to_nat(A.cells(len)) == Nat.div(Nat.add(U32.to_nat(len),7n),8n) : Nat},
  room: P.le(U32.to_nat(A.cells(len)),B.size(xs)),fit: P.le(U32.to_nat(A.cells(len)),L.pow2(30n))) ->
  {C.peek(M.run(~f,U32.to_nat(A.cells(len)),xs,0),i) == f(C.peek(xs,i)) : F32}:
  +q = U32.to_nat(B.slot(i))
  +r = U32.to_nat(B.offset(i))
  +m = U32.to_nat(A.cells(len))
  +h : P.lt(q,m) = (%Equal.sym(Nat,m,Nat.div(Nat.add(U32.to_nat(len),7n),8n),exact) : P.lt(q,_); F.logical_slot(len,U32.to_nat(i),q,r,hi,G.split3(i)))
  observe_cells(~f,m,xs,i,h,room,fit)

def matches(~f: F32 -> F32,n: Nat,+len: U32,+xs: List<&2,A.Cell>,+count: P.le(n,U32.to_nat(len)),
  +exact: {U32.to_nat(A.cells(len)) == Nat.div(Nat.add(U32.to_nat(len),7n),8n) : Nat},
  +room: P.le(U32.to_nat(A.cells(len)),B.size(xs)),+fit: P.le(U32.to_nat(A.cells(len)),L.pow2(30n))) ->
  View.Agreement(~f,n,V.Packed{xs},V.Packed{M.run(~f,U32.to_nat(A.cells(len)),xs,0)}):
  match n:
    case 0n: Unit{}
    case 1n++p:
      +limit = U32.to_nat(len)
      +w = U32.from_nat(p)
      +bound = N.lt_of_lt_of_le(p,1n+p,limit,N.lt_succ_self(p),count)
      +h = G.move_lt(U32.to_nat(w),p,limit,Build.address(p,len,bound),bound)
      (observation(~f,len,xs,w,h,exact,room,fit),matches(~f,p,len,xs,N.le_of_lt(p,limit,bound),exact,room,fit))

def core(~f: F32 -> F32,+len: U32,+d: Nat,+xs: List<&2,A.Cell>,+hd: P.lt(d,32n),
  +hc: P.le(Nat.pow(2n,d),B.size(xs)),+cover: F.covers(len,d),+h: P.lt(Nat.add(U32.to_nat(len),7n),L.pow2(32n))) ->
  {A.to_list(A.map(~f,A.F32Array{len,B.heap(d,xs)})) == View.map_list(~f,A.to_list(A.F32Array{len,B.heap(d,xs)})) : List<&2,F32>}:
  +n = U32.to_nat(len)
  +m = U32.to_nat(A.cells(len))
  +cap = Nat.pow(2n,d)
  +fit = Size.cells_bound(len,h)
  +exact = Size.cells_exact(len,h)
  +bound : P.le(m,cap) = (%Equal.sym(Nat,m,Nat.div(Nat.add(n,7n),8n),exact) : P.le(_,cap); cover)
  +out = M.run(~f,m,xs,0)
  +l = V.gather(V.Packed{out},n,Nil{})
  +r = V.gather(V.Packed{xs},n,Nil{})
  +p = View.agree(~f,n,V.Packed{xs},V.Packed{out},Nil{},matches(~f,n,len,xs,N.le_refl(n),exact,N.le_trans(m,cap,B.size(xs),bound,hc),fit))
  +source = A.to_list(A.F32Array{len,B.heap(d,xs)})
  +expected = View.map_list(~f,source)
  +mapped = A.to_list(A.F32Array{len,B.heap(d,out)})
  +after = A.to_list(A.F32Array{len,A.trim(A.map.go(~f,m,B.heap(d,xs),0),len)})
  +trimmed = A.to_list(A.F32Array{len,A.trim(B.heap(d,out),len)})
  +phase = Equal.cong(Array<A.Cell>,List<&2,F32>,a => A.to_list(A.F32Array{len,A.trim(a,len)}),A.map.go(~f,m,B.heap(d,xs),0),B.heap(d,out),
    M.bridge(~f,m,d,xs,0,hd,hc,bound,fit))
  +tail = Equal.trans(List<&2,F32>,trimmed,mapped,l,trim(len,d,out,hd,M.run_keeps_size(~f,m,xs,0,cap,hc),cover),Access.gather_view(len,d,out,hd,cover))
  +finish = Equal.cong(List<&2,F32>,List<&2,F32>,a => View.map_list(~f,a),r,source,Equal.sym(List<&2,F32>,source,r,Access.gather_view(len,d,xs,hd,cover)))
  Equal.trans(List<&2,F32>,after,l,expected,Equal.trans(List<&2,F32>,after,trimmed,l,phase,tail),
    Equal.trans(List<&2,F32>,l,View.map_list(~f,r),expected,p,finish))

def by_representation(~f: F32 -> F32,+len: U32,-buf: Array<A.Cell>,valid: Laws.PackedBuffer(len,buf),h: P.lt(Nat.add(U32.to_nat(len),7n),L.pow2(32n))) ->
  {A.to_list(A.map(~f,A.F32Array{len,buf})) == View.map_list(~f,A.to_list(A.F32Array{len,buf})) : List<&2,F32>}:
  match valid:
    case Tuple{+d,Tuple{+xs,Tuple{e,Tuple{hd,Tuple{hc,cover}}}}}:
      %e : {A.to_list(A.map(~f,A.F32Array{len,_})) == View.map_list(~f,A.to_list(A.F32Array{len,_})) : List<&2,F32>}
      core(~f,len,d,xs,hd,hc,cover,h)

def well_packed(~f: F32 -> F32,a: A.F32Array,valid: Laws.Packed(a),h: P.lt(Nat.add(U32.to_nat(Laws.len(a)),7n),L.pow2(32n))) ->
  {A.to_list(A.map(~f,a)) == View.map_list(~f,A.to_list(a)) : List<&2,F32>}:
  match a:
    case A.F32Array{+len,buf}: by_representation(~f,len,buf,valid,h)
