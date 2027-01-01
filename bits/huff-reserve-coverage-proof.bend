import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-reserve-proof.bend as R
import ./huff-reserve-frame-proof.bend as F
import ./huff-reserve-plan-proof.bend as P
import ./huff-reserve-lookup-proof.bend as Lookup
import ./huff-root-slots-proof.bend as Slots

def Occupied(+r: R.Layout, +j: U32) -> Data:
  {U32.is_eq(A.get(F.tree(r), j), 0) == False{} : Bool}

def seen_at(+msb: Bool, +root: U32, +len: U32, +code: U32, +j: U32) -> Type:
  {U32.is_gt(len, root) == True{} : Bool} & {B.prefix(msb, root, len, code) == j : U32}

def visits(es: List<&2, B.Encoding>, +msb: Bool, +root: U32, +j: U32) -> Type:
  match es:
    case Nil{}: Empty
    case Con{B.Encoding{s, len, code}, tail}:
      Result<&1, &1, visits(tail, msb, root, j), seen_at(msb, root, len, code, j)>

def install(empty: Bool, +j: U32, +w: U32, +used: U32, +t: A.Tree, e: {U32.is_eq(A.get(t, j), 0) == empty : Bool}) ->
    Occupied(R.claim(empty, j, w, used, t), j):
  match empty:
    case False{}: e
    case True{}:
      %Equal.sym(U32, A.get(A.set(t, j, R.pointer(used)), j), R.pointer(used), A.get_set(t, j, R.pointer(used))) :
        {U32.is_eq(_, 0) == False{} : Bool}
      Slots.flag(U32.is_eq(R.pointer(used), 0), used, {==})

def head(+msb: Bool, +root: U32, +max: U32, +len: U32, +code: U32, +j: U32, +t: A.Tree, +used: U32, witness: seen_at(msb, root, len, code, j)) ->
    Occupied(R.reserve(U32.is_gt(len, root), msb, root, max, len, code, t, used), j):
  (long, at) = witness
  %Equal.sym(Bool, U32.is_gt(len, root), True{}, long) : Occupied(R.reserve(_, msb, root, max, len, code, t, used), j)
  %Equal.sym(U32, B.prefix(msb, root, len, code), j, at) : Occupied(R.enter(_, R.size(root, max), used, t), j)
  install(U32.is_eq(A.get(t, j), 0), j, R.size(root, max), used, t, {==})

def keep_one(long: Bool, +msb: Bool, +root: U32, +max: U32, +len: U32, +code: U32, +d: Nat, +t: A.Tree, +used: U32, +j: U32,
    sh: A.shape(d, t), hd: N.lt(d, 32n), hi: Lookup.root_bound(long, d, B.prefix(msb, root, len, code)), hj: N.lt(U32.to_nat(j), L.pow2(d)),
    +nz: Occupied(R.Reserved{t, used}, j)) -> Occupied(R.reserve(long, msb, root, max, len, code, t, used), j):
  match long:
    case False{}: nz
    case True{}:
      +i = B.prefix(msb, root, len, code)
      +w = R.size(root, max)
      %Equal.sym(U32, A.get(F.tree(R.enter(i, w, used, t)), j), A.get(t, j), Lookup.enter_frame(d, i, j, w, used, t, sh, hd, hi, hj, nz)) :
        {U32.is_eq(_, 0) == False{} : Bool}
      nz

def cover(es: List<&2, B.Encoding>, +msb: Bool, +root: U32, +max: U32, +r: R.Layout, +d: Nat, +j: U32,
    sh: A.shape(d, F.tree(r)), +hd: N.lt(d, 32n), +hj: N.lt(U32.to_nat(j), L.pow2(d)), limits: Lookup.bounded(es, msb, root, d),
    found: Result<&1, &1, visits(es, msb, root, j), Occupied(r, j)>) -> Occupied(P.run(es, msb, root, max, r), j):
  match es r limits found:
    case Nil{} R.Reserved{t, used} Unit{} Done{nz}: nz
    case Nil{} R.Reserved{t, used} Unit{} Fail{bad}: Empty.absurd(Occupied(R.Reserved{t, used}, j), bad)
    case Con{B.Encoding{s, +len, +code}, +tail} R.Reserved{+t, +used} Tuple{hi, more} Done{+nz}:
      +long = U32.is_gt(len, root)
      +next = R.reserve(long, msb, root, max, len, code, t, used)
      Lookup.carry(d, t, Occupied(P.run(tail, msb, root, max, next), j), A.shape_copy(d, t, sh),
        sh1 => sh2 => cover(tail, msb, root, max, next, d, j, Lookup.reserve_shape(long, msb, root, max, len, code, t, used, d, sh1), hd, hj, more,
          Done{keep_one(long, msb, root, max, len, code, d, t, used, j, sh2, hd, hi, hj, nz)}))
    case Con{B.Encoding{s, +len, +code}, tail} R.Reserved{+t, +used} Tuple{hi, more} Fail{Done{here}}:
      +long = U32.is_gt(len, root)
      +next = R.reserve(long, msb, root, max, len, code, t, used)
      cover(tail, msb, root, max, next, d, j, Lookup.reserve_shape(long, msb, root, max, len, code, t, used, d, sh), hd, hj, more,
        Done{head(msb, root, max, len, code, j, t, used, here)})
    case Con{B.Encoding{s, +len, +code}, tail} R.Reserved{+t, +used} Tuple{hi, more} Fail{Fail{later}}:
      +long = U32.is_gt(len, root)
      +next = R.reserve(long, msb, root, max, len, code, t, used)
      cover(tail, msb, root, max, next, d, j, Lookup.reserve_shape(long, msb, root, max, len, code, t, used, d, sh), hd, hj, more, Fail{later})
