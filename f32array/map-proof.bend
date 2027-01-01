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
import ./map-observe-proof.bend as O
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

def observation(~f: F32 -> F32,+len: U32,+m: Nat,+xs: List<&2,A.Cell>,+i: U32,+cap: Nat,
  ec: {cap == L.pow2(30n) : Nat},hi: P.lt(U32.to_nat(i),U32.to_nat(len)),
  exact: {m == Nat.div(Nat.add(U32.to_nat(len),7n),8n) : Nat},room: P.le(m,B.size(xs)),fit: P.le(m,cap)) ->
  {C.peek(M.run(~f,m,xs,0),i) == f(C.peek(xs,i)) : F32}:
  +q = U32.to_nat(B.slot(i))
  +r = U32.to_nat(B.offset(i))
  +want = Nat.div(Nat.add(U32.to_nat(len),7n),8n)
  O.observe_cells(~f,m,xs,i,cap,ec,
    (%Equal.sym(Nat,m,want,exact) : P.lt(q,_); F.logical_slot(len,U32.to_nat(i),q,r,hi,G.split3(i))),room,fit)

def matches(~f: F32 -> F32,n: Nat,+len: U32,+m: Nat,+xs: List<&2,A.Cell>,+cap: Nat,
  +ec: {cap == L.pow2(30n) : Nat},+count: P.le(n,U32.to_nat(len)),+exact: {m == Nat.div(Nat.add(U32.to_nat(len),7n),8n) : Nat},
  +room: P.le(m,B.size(xs)),+fit: P.le(m,cap)) ->
  View.Agreement(~f,n,V.Packed{xs},V.Packed{M.run(~f,m,xs,0)}):
  match n:
    case 0n: Unit{}
    case 1n++p:
      +limit = U32.to_nat(len)
      +w = U32.from_nat(p)
      +bound = N.lt_of_lt_of_le(p,1n+p,limit,N.lt_succ_self(p),count)
      +h = G.move_lt(U32.to_nat(w),p,limit,Build.address(p,len,bound),bound)
      (observation(~f,len,m,xs,w,cap,ec,h,exact,room,fit),matches(~f,p,len,m,xs,cap,ec,N.le_of_lt(p,limit,bound),exact,room,fit))

def model_result(~f: F32 -> F32,+len: U32,+d: Nat,+xs: List<&2,A.Cell>,+out: List<&2,A.Cell>,
  +hd: P.lt(d,32n),+cover: F.covers(len,d),size: P.le(Nat.pow(2n,d),B.size(out)),
  matched: View.Agreement(~f,U32.to_nat(len),V.Packed{xs},V.Packed{out})) ->
  {A.to_list(A.F32Array{len,A.trim(B.heap(d,out),len)}) == View.map_list(~f,A.to_list(A.F32Array{len,B.heap(d,xs)})) : List<&2,F32>}:
  +n = U32.to_nat(len)
  +l = V.gather(V.Packed{out},n,Nil{})
  +r = V.gather(V.Packed{xs},n,Nil{})
  +source = A.to_list(A.F32Array{len,B.heap(d,xs)})
  +mapped = A.to_list(A.F32Array{len,B.heap(d,out)})
  +trimmed = A.to_list(A.F32Array{len,A.trim(B.heap(d,out),len)})
  Equal.trans(List<&2,F32>,trimmed,mapped,View.map_list(~f,source),trim(len,d,out,hd,size,cover),
    Equal.trans(List<&2,F32>,mapped,l,View.map_list(~f,source),Access.gather_view(len,d,out,hd,cover),
      Equal.trans(List<&2,F32>,l,View.map_list(~f,r),View.map_list(~f,source),
        View.agree(~f,n,V.Packed{xs},V.Packed{out},Nil{},matched),
        Equal.cong(List<&2,F32>,List<&2,F32>,a => View.map_list(~f,a),r,source,Equal.sym(List<&2,F32>,source,r,Access.gather_view(len,d,xs,hd,cover))))))

def loop_bridge(~f: F32 -> F32,+m: Nat,+d: Nat,+xs: List<&2,A.Cell>,+cell_cap: Nat,
  ec: {cell_cap == L.pow2(30n) : Nat},hd: P.lt(d,32n),hc: P.le(Nat.pow(2n,d),B.size(xs)),
  bound: P.le(m,Nat.pow(2n,d)),fit: P.le(m,cell_cap)) ->
  {A.map.go(~f,m,B.heap(d,xs),0) == B.heap(d,M.run(~f,m,xs,0)) : Array<A.Cell>}:
  +count = Nat.add(U32.to_nat(0),m)
  room : P.le(count,L.pow2(30n)) = (%ec : P.le(count,_); Trace.move_le(count,m,cell_cap,{==},fit))
  M.bridge(~f,m,d,xs,0,hd,hc,Trace.move_le(count,m,Nat.pow(2n,d),{==},bound),room)

def core_at(~f: F32 -> F32,+len: U32,+m: Nat,+d: Nat,+xs: List<&2,A.Cell>,+cell_cap: Nat,
  +ec: {cell_cap == L.pow2(30n) : Nat},+hd: P.lt(d,32n),+hc: P.le(Nat.pow(2n,d),B.size(xs)),+cover: F.covers(len,d),
  +exact: {m == Nat.div(Nat.add(U32.to_nat(len),7n),8n) : Nat},+fit: P.le(m,cell_cap)) ->
  {A.to_list(A.F32Array{len,A.trim(A.map.go(~f,m,B.heap(d,xs),0),len)}) == View.map_list(~f,A.to_list(A.F32Array{len,B.heap(d,xs)})) : List<&2,F32>}:
  +n = U32.to_nat(len)
  +cap = Nat.pow(2n,d)
  +out = M.run(~f,m,xs,0)
  +bound : P.le(m,cap) = (%Equal.sym(Nat,m,Nat.div(Nat.add(n,7n),8n),exact) : P.le(_,cap); cover)
  %Equal.sym(Array<A.Cell>,A.map.go(~f,m,B.heap(d,xs),0),B.heap(d,out),loop_bridge(~f,m,d,xs,cell_cap,ec,hd,hc,bound,fit)) :
    {A.to_list(A.F32Array{len,A.trim(_,len)}) == View.map_list(~f,A.to_list(A.F32Array{len,B.heap(d,xs)})) : List<&2,F32>}
  model_result(~f,len,d,xs,out,hd,cover,M.run_keeps_size(~f,m,xs,0,cap,hc),
    matches(~f,n,len,m,xs,cell_cap,ec,N.le_refl(n),exact,P.le_trans(m,cap,B.size(xs),bound,hc),fit))

def core(~f: F32 -> F32,+len: U32,+d: Nat,+xs: List<&2,A.Cell>,hd: P.lt(d,32n),
  hc: P.le(Nat.pow(2n,d),B.size(xs)),cover: F.covers(len,d),+h: P.lt(Nat.add(U32.to_nat(len),7n),L.pow2(32n))) ->
  {A.to_list(A.map(~f,A.F32Array{len,B.heap(d,xs)})) == View.map_list(~f,A.to_list(A.F32Array{len,B.heap(d,xs)})) : List<&2,F32>}:
  core_at(~f,len,U32.to_nat(A.cells(len)),d,xs,L.pow2(30n),{==},hd,hc,cover,Size.cells_exact(len,h),Size.cells_bound(len,h))

def by_representation(~f: F32 -> F32,+len: U32,-buf: Array<A.Cell>,valid: Laws.PackedBuffer(len,buf),h: P.lt(Nat.add(U32.to_nat(len),7n),L.pow2(32n))) ->
  {A.to_list(A.map(~f,A.F32Array{len,buf})) == View.map_list(~f,A.to_list(A.F32Array{len,buf})) : List<&2,F32>}:
  match valid:
    case Tuple{+d,Tuple{+xs,Tuple{e,Tuple{hd,Tuple{hc,cover}}}}}:
      %e : {A.to_list(A.map(~f,A.F32Array{len,_})) == View.map_list(~f,A.to_list(A.F32Array{len,_})) : List<&2,F32>}
      core(~f,len,d,xs,hd,hc,cover,h)

def with_limit(~f: F32 -> F32,a: A.F32Array,valid: Laws.Packed(a),+limit: Nat,word_limit: {limit == L.pow2(32n) : Nat},
  h: P.lt(Nat.add(U32.to_nat(Laws.len(a)),7n),limit)) ->
  {A.to_list(A.map(~f,a)) == View.map_list(~f,A.to_list(a)) : List<&2,F32>}:
  match a:
    case A.F32Array{+len,buf}:
      by_representation(~f,len,buf,valid,(%word_limit : P.lt(Nat.add(U32.to_nat(len),7n),_); h))
