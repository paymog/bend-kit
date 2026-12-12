import Base
import ./f32array.bend as F
import ./LAWS.bend as Laws
import ./fold-view-proof.bend as V
import ./fold-loop-proof.bend as Loop
import ./list-view-proof.bend as ListView
import ./list-access-proof.bend as Access
import ./packed-proof.bend as B
import ./frame-proof.bend as Frame
import ./allocation-proof.bend as Alloc
import ./layout-proof.bend as G
import ../lemmas/perfect.bend as P
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def ceiling_fit(+len: U32) -> P.le(Nat.div(Nat.add(U32.to_nat(len),7n),8n),L.pow2(30n)):
  +n = U32.to_nat(len)
  +word = L.pow2(32n)
  +cells = L.pow2(29n)
  +ceil = Nat.div(Nat.add(n,7n),8n)
  P.le_trans(ceil,cells,L.pow2(30n),Alloc.ceil_pow_bound(29n,n,Alloc.weaken_lt(n,word,G.proof_lt(n,word,L.u32_to_nat_lt(len)))),Alloc.pow_le(29n,30n,{==}))

def packed_value(~A: Data,~f: A -> F32 -> A,+len: U32,+d: Nat,+xs: List<&2,F.Cell>,+acc: A,
  hd: P.lt(d,32n),cover: Frame.covers(len,d)) ->
  {V.scan(~A,~f,ListView.Packed{xs},U32.to_nat(len),0n,acc) == Laws.fold_list(~A,~f,F.to_list(F.F32Array{len,B.heap(d,xs)}),acc) : A}:
  +n = U32.to_nat(len)
  +src : ListView.Source = ListView.Packed{xs}
  +p = V.prefix(~A,~f,src,n,acc)
  +g = ListView.gather(src,n,Nil{})
  +ls = F.to_list(F.F32Array{len,B.heap(d,xs)})
  Equal.trans(A,V.scan(~A,~f,src,n,0n,acc),p,Laws.fold_list(~A,~f,ls,acc),V.scan_prefix(~A,~f,src,n,acc),
    Equal.trans(A,p,Laws.fold_list(~A,~f,g,acc),Laws.fold_list(~A,~f,ls,acc),
      Equal.sym(A,Laws.fold_list(~A,~f,g,acc),p,V.gather(~A,~f,src,n,acc,Nil{})),
      Equal.cong(List<&2,F32>,A,z => Laws.fold_list(~A,~f,z,acc),g,ls,
        Equal.sym(List<&2,F32>,ls,g,Access.gather_view(len,d,xs,hd,cover)))))

def packed(~A: Data,~f: A -> F32 -> A,+len: U32,+d: Nat,+xs: List<&2,F.Cell>,+acc: A,+hd: P.lt(d,32n),+cover: Frame.covers(len,d)) ->
  {F.fold(~A,~f,F.F32Array{len,B.heap(d,xs)},acc) ==
    (F.F32Array{len,B.heap(d,xs)},Laws.fold_list(~A,~f,F.to_list(F.F32Array{len,B.heap(d,xs)}),acc)) : F.F32Array & A}:
  +src : ListView.Source = ListView.Packed{xs}
  +n = U32.to_nat(B.slot(len))
  +k = B.offset(len)
  +r = U32.to_nat(k)
  +width = U32.to_nat(len)
  +span = Loop.span(n,r)
  +e = G.split3(len)
  +seen = V.scan(~A,~f,src,span,0n,acc)
  step = Loop.go(~A,~f,n,r,len,d,xs,0,k,acc,L.pow2(30n),{==},{==},hd,cover,ceiling_fit(len),
    (%e : P.le(_,width); N.le_refl(width)),G.bound3(len))
  +result = Laws.fold_list(~A,~f,F.to_list(F.F32Array{len,B.heap(d,xs)}),acc)
  %Equal.sym(Array<F.Cell> & A,F.fold.go(~A,~f,n,k,Array.get(F.Cell,B.heap(d,xs),0),0,acc),(B.heap(d,xs),seen),step) :
    {F.fold.fin(A,len,_) == (F.F32Array{len,B.heap(d,xs)},result) : F.F32Array & A}
  Equal.cong(A,F.F32Array & A,z => (F.F32Array{len,B.heap(d,xs)},z),seen,result,
    (%e : {V.scan(~A,~f,src,_,0n,acc) == result : A}; packed_value(~A,~f,len,d,xs,acc,hd,cover)))

def packed_buffer(~A: Data,~f: A -> F32 -> A,+len: U32,-buf: Array<F.Cell>,+acc: A,valid: Laws.PackedBuffer(len,buf)) ->
  {F.fold(~A,~f,F.F32Array{len,buf},acc) == (F.F32Array{len,buf},Laws.fold_list(~A,~f,F.to_list(F.F32Array{len,buf}),acc)) : F.F32Array & A}:
  match valid:
    case Tuple{+d,Tuple{+xs,Tuple{e,Tuple{hd,Tuple{_,cover}}}}}:
      %e : {F.fold(~A,~f,F.F32Array{len,_},acc) == (F.F32Array{len,_},Laws.fold_list(~A,~f,F.to_list(F.F32Array{len,_}),acc)) : F.F32Array & A}
      packed(~A,~f,len,d,xs,acc,hd,cover)

def well_packed(~A: Data,~f: A -> F32 -> A,a: F.F32Array,+acc: A,valid: Laws.Packed(a)) ->
  {F.fold(~A,~f,a,acc) == (a,Laws.fold_list(~A,~f,F.to_list(a),acc)) : F.F32Array & A}:
  match a:
    case F.F32Array{+len,buf}: packed_buffer(~A,~f,len,buf,acc,valid)
