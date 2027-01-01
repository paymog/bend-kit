import Base
import ./f32array.bend as A
import ./packed-proof.bend as B
import ./allocation-proof.bend as Alloc
import ./list-roundtrip-proof.bend as Round
import ../lemmas/lemmas.bend as L
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def fresh(+n: U32) -> List<&2,A.Cell>:
  Alloc.replicate(A.Cell,A.zero(),Alloc.cell_capacity(n))

def heap(+n: U32) -> {A.alloc(n) == B.heap(Alloc.cell_depth(n),fresh(n)) : Array<A.Cell>}:
  Alloc.alloc_cells(n)

def size(+n: U32) -> P.le(Alloc.cell_capacity(n),B.size(fresh(n))):
  +d = Alloc.cell_capacity(n)
  %Equal.sym(Nat,B.size(fresh(n)),d,Alloc.replicate_len(A.Cell,A.zero(),d)) : P.le(d,_)
  N.le_refl(d)

def depth(+n: U32,fit: P.lt(Nat.add(U32.to_nat(n),7n),L.pow2(32n))) -> P.lt(Alloc.cell_depth(n),32n):
  Alloc.depth_bound(A.cells(n),Round.cells_bound(n,fit))
