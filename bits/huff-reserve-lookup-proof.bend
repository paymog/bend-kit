import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-count-proof.bend as Count
import ./huff-reserve-proof.bend as R
import ./huff-reserve-frame-proof.bend as Frame
import ./huff-reserve-plan-proof.bend as Plan
import ./huff-root-slots-proof.bend as Slots

def frame_at(same: Bool, +d: Nat, +i: U32, +j: U32, +width: U32, +used: U32, +t: A.Tree,
    e: {U32.is_eq(i, j) == same : Bool}, sh: A.shape(d, t), depth: N.lt(d, 32n),
    hi: N.lt(U32.to_nat(i), L.pow2(d)), hj: N.lt(U32.to_nat(j), L.pow2(d)), nz: {U32.is_eq(A.get(t, j), 0) == False{} : Bool}) ->
    {A.get(Frame.tree(R.enter(i, width, used, t)), j) == A.get(t, j) : U32}:
  match same:
    case False{}:
      Frame.other(U32.is_eq(A.get(t, i), 0), d, i, j, width, used, t, sh, depth, hi, hj, e)
    case True{}:
      %Equal.sym(U32, i, j, Count.same_index(i, j, e)) : {A.get(Frame.tree(R.enter(_, width, used, t)), j) == A.get(t, j) : U32}
      %Equal.sym(R.Layout, R.enter(j, width, used, t), R.Reserved{t, used}, Frame.already(j, width, used, t, nz)) :
        {A.get(Frame.tree(_), j) == A.get(t, j) : U32}
      {==}

def enter_frame(+d: Nat, +i: U32, +j: U32, +width: U32, +used: U32, +t: A.Tree,
    sh: A.shape(d, t), depth: N.lt(d, 32n), hi: N.lt(U32.to_nat(i), L.pow2(d)), hj: N.lt(U32.to_nat(j), L.pow2(d)),
    nz: {U32.is_eq(A.get(t, j), 0) == False{} : Bool}) -> {A.get(Frame.tree(R.enter(i, width, used, t)), j) == A.get(t, j) : U32}:
  frame_at(U32.is_eq(i, j), d, i, j, width, used, t, {==}, sh, depth, hi, hj, nz)

def pointer_kept(+d: Nat, +i: U32, +j: U32, +width: U32, +used: U32, +t: A.Tree, +base: U32,
    sh: A.shape(d, t), depth: N.lt(d, 32n), hi: N.lt(U32.to_nat(i), L.pow2(d)), hj: N.lt(U32.to_nat(j), L.pow2(d)),
    +at: {A.get(t, j) == R.pointer(base) : U32}) -> {A.get(Frame.tree(R.enter(i, width, used, t)), j) == R.pointer(base) : U32}:
  nz : {U32.is_eq(A.get(t, j), 0) == False{} : Bool} =
    (%Equal.sym(U32, A.get(t, j), R.pointer(base), at) : {U32.is_eq(_, 0) == False{} : Bool}; Slots.flag(U32.is_eq(R.pointer(base), 0), base, {==}))
  Equal.trans(U32, A.get(Frame.tree(R.enter(i, width, used, t)), j), A.get(t, j), R.pointer(base),
    enter_frame(d, i, j, width, used, t, sh, depth, hi, hj, nz), at)

def root_bound(long: Bool, +d: Nat, +index: U32) -> Type:
  match long:
    case False{}: Unit
    case True{}: N.lt(U32.to_nat(index), L.pow2(d))

def bounded(es: List<&2, B.Encoding>, +msb: Bool, +root: U32, +d: Nat) -> Type:
  match es:
    case Nil{}: Unit
    case Con{B.Encoding{s, +len, code}, tail}:
      root_bound(U32.is_gt(len, root), d, B.prefix(msb, root, len, code)) & bounded(tail, msb, root, d)

def reserve_shape(long: Bool, +msb: Bool, +root: U32, +max: U32, +len: U32, +code: U32, +t: A.Tree, +used: U32, +d: Nat,
    sh: A.shape(d, t)) -> A.shape(d, Frame.tree(R.reserve(long, msb, root, max, len, code, t, used))):
  match long:
    case False{}: sh
    case True{}:
      +i = B.prefix(msb, root, len, code)
      Frame.claim_shape(U32.is_eq(A.get(t, i), 0), d, i, R.size(root, max), used, t, sh)

def reserve_frame(long: Bool, +msb: Bool, +root: U32, +max: U32, +len: U32, +code: U32, +t: A.Tree, +used: U32, +d: Nat, +j: U32, +base: U32,
    sh: A.shape(d, t), depth: N.lt(d, 32n), hi: root_bound(long, d, B.prefix(msb, root, len, code)), hj: N.lt(U32.to_nat(j), L.pow2(d)),
    +at: {A.get(t, j) == R.pointer(base) : U32}) -> {A.get(Frame.tree(R.reserve(long, msb, root, max, len, code, t, used)), j) == R.pointer(base) : U32}:
  match long:
    case False{}: at
    case True{}: pointer_kept(d, B.prefix(msb, root, len, code), j, R.size(root, max), used, t, base, sh, depth, hi, hj, at)

def carry(+d: Nat, +t: A.Tree, result: Type, shapes: A.shape(d, t) & A.shape(d, t),
    next: A.shape(d, t) -> A.shape(d, t) -> result) -> result:
  (sh1, sh2) = shapes
  next(sh1, sh2)

def keep(es: List<&2, B.Encoding>, +msb: Bool, +root: U32, +max: U32, +r: R.Layout, +d: Nat, +j: U32, +base: U32,
    sh: A.shape(d, Frame.tree(r)), +depth: N.lt(d, 32n), +hj: N.lt(U32.to_nat(j), L.pow2(d)), bounds: bounded(es, msb, root, d),
    +at: {A.get(Frame.tree(r), j) == R.pointer(base) : U32}) ->
    {A.get(Frame.tree(Plan.run(es, msb, root, max, r)), j) == R.pointer(base) : U32}:
  match es r:
    case Nil{} R.Reserved{t, used}: at
    case Con{B.Encoding{s, +len, +code}, tail} R.Reserved{+t, +used}:
      (hi, rest) = bounds
      +long = U32.is_gt(len, root)
      +next = R.reserve(long, msb, root, max, len, code, t, used)
      carry(d, t, {A.get(Frame.tree(Plan.run(tail, msb, root, max, next)), j) == R.pointer(base) : U32}, A.shape_copy(d, t, sh),
        sh1 => sh2 => keep(tail, msb, root, max, next, d, j, base,
          reserve_shape(long, msb, root, max, len, code, t, used, d, sh1), depth, hj, rest,
          reserve_frame(long, msb, root, max, len, code, t, used, d, j, base, sh2, depth, hi, hj, at)))

# The first claim installs the exact base used by every later visit to the prefix.
def claimed(+tail: List<&2, B.Encoding>, +msb: Bool, +root: U32, +max: U32, +t: A.Tree, +used: U32, +d: Nat, +j: U32,
    sh: A.shape(d, t), depth: N.lt(d, 32n), hj: N.lt(U32.to_nat(j), L.pow2(d)), bounds: bounded(tail, msb, root, d),
    +empty: {U32.is_eq(A.get(t, j), 0) == True{} : Bool}) ->
    {A.get(Frame.tree(Plan.run(tail, msb, root, max, R.enter(j, R.size(root, max), used, t))), j) == R.pointer(used) : U32}:
  +width = R.size(root, max)
  +next = R.enter(j, width, used, t)
  shape : A.shape(d, Frame.tree(next)) =
    (%Equal.sym(Bool, U32.is_eq(A.get(t, j), 0), True{}, empty) :
      A.shape(d, Frame.tree(R.claim(_, j, width, used, t))); A.set_shape(d, t, j, R.pointer(used), sh))
  keep(tail, msb, root, max, next, d, j, used, shape, depth, hj, bounds, Frame.same(j, width, used, t, empty))
