import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./array-proof.bend as A
import ./huff-count-proof.bend as Count
import ./huff-reserve-proof.bend as R

# A live root slot points to a fully allocated secondary block.
type Owner<-word: U32, -count: Nat, -width: Nat> is Data:
  Free{empty: {word == 0 : U32}}
  Live{rank: Nat, base: U32, ptr: {word == R.pointer(base) : U32}, packed: {U32.to_nat(base) == Nat.mul(rank, width) : Nat}, room: N.lt(rank, count)}

def weaken(+word: U32, +count: Nat, +width: Nat, h: Owner<word, count, width>) -> Owner<word, 1n+count, width>:
  match h:
    case Free{e}: Free{e}
    case Live{+rank, base, ptr, packed, room}:
      Live{rank, base, ptr, packed, N.lt_succ_of_le(rank, count, N.le_of_lt(rank, count, room))}

def put(same: Bool, +i: U32, +j: U32, +d: Nat, +t: A.Tree, +base: U32, +count: Nat, +width: Nat,
    eq: {U32.is_eq(i, j) == same : Bool}, sh: A.shape(d, t), depth: N.lt(d, 32n),
    hi: N.lt(U32.to_nat(i), L.pow2(d)), hj: N.lt(U32.to_nat(j), L.pow2(d)),
    packed: {U32.to_nat(base) == Nat.mul(count, width) : Nat}, h: Owner<A.get(t, j), count, width>) ->
    Owner<A.get(A.set(t, i, R.pointer(base)), j), 1n+count, width>:
  match same:
    case False{}:
      %Equal.sym(U32, A.get(A.set(t, i, R.pointer(base)), j), A.get(t, j), A.frame(d, t, i, j, R.pointer(base), sh, depth, hi, hj, eq)) :
        Owner<_, 1n+count, width>
      weaken(A.get(t, j), count, width, h)
    case True{}:
      %Equal.sym(U32, i, j, Count.same_index(i, j, eq)) : Owner<A.get(A.set(t, _, R.pointer(base)), j), 1n+count, width>
      Live{count, base, A.get_set(t, j, R.pointer(base)), packed, N.lt_succ_of_le(count, count, N.le_refl(count))}

type Allocation<-word: U32, -count: Nat, -width: Nat> is Data:
  Allocated{rank: Nat, base: U32, ptr: {word == R.pointer(base) : U32}, packed: {U32.to_nat(base) == Nat.mul(rank, width) : Nat}, room: N.lt(rank, count)}

def occupied(+word: U32, +count: Nat, +width: Nat, h: Owner<word, count, width>, nz: {U32.is_eq(word, 0) == False{} : Bool}) ->
    Allocation<word, count, width>:
  match h:
    case Free{empty}:
      bad : {True{} == False{} : Bool} = (%empty : {U32.is_eq(_, 0) == False{} : Bool}; nz)
      Empty.absurd(Allocation<word, count, width>, N.internal_false_ne_true(Equal.sym(Bool, True{}, False{}, bad)))
    case Live{rank, base, ptr, packed, room}:
      Allocated{rank, base, ptr, packed, room}
