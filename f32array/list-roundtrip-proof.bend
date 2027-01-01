import Base
import ./f32array.bend as A
import ./codec-model.bend as C
import ./codec-bridge.bend as Bridge
import ./packed-proof.bend as B
import ./layout-proof.bend as G
import ./trace-layout.bend as Trace
import ./allocation-proof.bend as Alloc
import ./list-view-proof.bend as View
import ./list-build-proof.bend as Build
import ./frame-proof.bend as F
import ../lemmas/lemmas.bend as L
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def cells_exact(+n: U32,h: P.lt(Nat.add(U32.to_nat(n),7n),L.pow2(32n))) ->
  {U32.to_nat(A.cells(n)) == Nat.div(Nat.add(U32.to_nat(n),7n),8n) : Nat}:
  +k = (n + 7 : U32)
  Equal.trans(Nat,U32.to_nat(A.cells(n)),Nat.div(U32.to_nat(k),8n),Nat.div(Nat.add(U32.to_nat(n),7n),8n),
    G.shr3_nat(k),G.divide8_equal(U32.to_nat(k),Nat.add(U32.to_nat(n),7n),
      G.add7_exact(n,G.nat_lt(Nat.add(U32.to_nat(n),7n),L.pow2(32n),h))))

def cells_bound(+n: U32,h: P.lt(Nat.add(U32.to_nat(n),7n),L.pow2(32n))) -> P.le(U32.to_nat(A.cells(n)),L.pow2(30n)):
  +len = U32.to_nat(n)
  +max = L.pow2(32n)
  +base = L.pow2(29n)
  +count = Nat.div(Nat.add(len,7n),8n)
  +fit = Alloc.weaken_lt(len,max,G.proof_lt(len,max,L.u32_to_nat_lt(n)))
  +low = Alloc.ceil_pow_bound(29n,len,fit)
  +e = cells_exact(n,h)
  %Equal.sym(Nat,U32.to_nat(A.cells(n)),count,e) : P.le(_,L.pow2(30n))
  P.le_trans(count,base,L.pow2(30n),low,Alloc.pow_le(29n,30n,{==}))

def capacity(+n: U32,+h: P.lt(Nat.add(U32.to_nat(n),7n),L.pow2(32n))) -> F.covers(n,Alloc.cell_depth(n)):
  %cells_exact(n,h) : P.le(_,Alloc.cell_capacity(n))
  Alloc.depth_covers(A.cells(n),cells_bound(n,h))

def matches(n: Nat,+xs: List<&2,F32>,+out: List<&2,A.Cell>,+len: U32,+d: Nat,
  +h: P.le(Nat.pow(2n,d),B.size(out)),+cover: F.covers(len,d),+count: P.le(View.length(xs),U32.to_nat(len)),size: P.le(n,View.length(xs))) ->
  View.Agreement(n,View.Packed{Build.writes(xs,out,0n)},View.Listed{xs}):
  match n:
    case 0n: Unit{}
    case 1n++p:
      +q = View.length(xs)
      +lt = N.lt_of_lt_of_le(p,1n+p,q,N.lt_succ_self(p),size)
      (Build.point(xs,out,0n,p,len,d,h,cover,count,lt),matches(p,xs,out,len,d,h,cover,count,N.le_of_lt(p,q,lt)))

def model(+xs: List<&2,F32>,+out: List<&2,A.Cell>,+len: U32,+d: Nat,+e: {U32.to_nat(len) == View.length(xs) : Nat},
  +h: P.le(Nat.pow(2n,d),B.size(out)),+cover: F.covers(len,d)) -> {C.to_list(len,Build.writes(xs,out,0n)) == xs : List<&2,F32>}:
  +r = Build.writes(xs,out,0n)
  +n = View.length(xs)
  +bound = Trace.move_le(n,U32.to_nat(len),U32.to_nat(len),Equal.sym(Nat,U32.to_nat(len),n,e),N.le_refl(U32.to_nat(len)))
  +a = View.gather(View.Packed{r},n,Nil{})
  +b = View.gather(View.Listed{xs},n,Nil{})
  +proof = View.agree(n,View.Packed{r},View.Listed{xs},Nil{},matches(n,xs,out,len,d,h,cover,bound,N.le_refl(n)))
  Equal.trans(List<&2,F32>,C.to_list(len,r),a,xs,View.read_top(len,n,r,e),
    Equal.trans(List<&2,F32>,a,b,xs,proof,Equal.trans(List<&2,F32>,b,View.append(xs,Nil{}),xs,View.gather_list(xs,Nil{}),View.empty_tail(xs))))

def packed(+xs: List<&2,F32>,+len: U32,+d: Nat,+out: List<&2,A.Cell>,+e: {U32.to_nat(len) == View.length(xs) : Nat},
  +hd: P.lt(d,32n),+hc: P.le(Nat.pow(2n,d),B.size(out)),+cover: F.covers(len,d)) ->
  {A.to_list(A.F32Array{len,A.from_list.go(xs,B.heap(d,out),0)}) == xs : List<&2,F32>}:
  +r = Build.writes(xs,out,0n)
  +bound = Trace.move_le(View.length(xs),U32.to_nat(len),U32.to_nat(len),Equal.sym(Nat,U32.to_nat(len),View.length(xs),e),N.le_refl(U32.to_nat(len)))
  %Equal.sym(Array<A.Cell>,A.from_list.go(xs,B.heap(d,out),0),B.heap(d,r),Build.build(xs,out,0n,len,d,hd,hc,cover,bound)) :
    {A.to_list(A.F32Array{len,_}) == xs : List<&2,F32>}
  %Equal.sym(List<&2,F32>,A.to_list(A.F32Array{len,B.heap(d,r)}),C.to_list(len,r),
    Bridge.to_list_model(len,d,r,hd,F.read_bounds(d,len,U32.to_nat(len),(len - 1 : U32),cover,Trace.logical_bounds(len)))) : {_ == xs : List<&2,F32>}
  model(xs,out,len,d,e,hc,cover)

def roundtrip(+xs: List<&2,F32>,+h: P.lt(Nat.add(View.length(xs),7n),L.pow2(32n))) -> {A.to_list(A.from_list(xs)) == xs : List<&2,F32>}:
  +len = A.count(xs,0)
  +n = View.length(xs)
  +d = Alloc.cell_depth(len)
  +cap = Alloc.cell_capacity(len)
  +out = Alloc.replicate(A.Cell,A.zero(),cap)
  +e = Build.count0(xs,Trace.sum_left_bound(n,7n,L.pow2(32n),h))
  +fit : P.lt(Nat.add(U32.to_nat(len),7n),L.pow2(32n)) = (%Equal.sym(Nat,U32.to_nat(len),n,e) : P.lt(Nat.add(_,7n),L.pow2(32n)); h)
  +hc : P.le(cap,B.size(out)) = (%Equal.sym(Nat,B.size(out),cap,Alloc.replicate_len(A.Cell,A.zero(),cap)) : P.le(cap,_); N.le_refl(cap))
  %Equal.sym(Array<A.Cell>,A.alloc(len),B.heap(d,out),Alloc.alloc_cells(len)) : {A.to_list(A.F32Array{len,A.from_list.go(xs,_,0)}) == xs : List<&2,F32>}
  packed(xs,len,d,out,e,Alloc.depth_bound(A.cells(len),cells_bound(len,fit)),hc,capacity(len,fit))

def with_limit(+xs: List<&2,F32>,+lim: Nat,e: {lim == L.pow2(32n) : Nat},h: P.lt(Nat.add(View.length(xs),7n),lim)) ->
  {A.to_list(A.from_list(xs)) == xs : List<&2,F32>}:
  roundtrip(xs,G.upper_rw(Nat.add(View.length(xs),7n),lim,L.pow2(32n),e,h))
