import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./array-proof.bend as A
import ./huff-count-proof.bend as Count
import ./huff-reserve-fresh-proof.bend as Fresh
import ./bits.bend as B
import ./huff-reserve-proof.bend as R
import ./huff-reserve-frame-proof.bend as F
import ./huff-reserve-ledger-proof.bend as Ledger
import ./huff-reserve-lookup-proof.bend as Lookup
import ./huff-reserve-plan-proof.bend as Plan
import ./huff-root-slots-proof.bend as Slots
import ./huff-secondary-index-proof.bend as Index

def transport(+a: U32, +b: U32, +x: U32, +y: U32, ex: {x == a : U32}, ey: {y == b : U32}, h: Fresh.Apart(a, b)) -> Fresh.Apart(x, y):
  %Equal.sym(U32, x, a, ex) : Fresh.Apart(_, y)
  %Equal.sym(U32, y, b, ey) : Fresh.Apart(a, _)
  h

def equal_write(+t: A.Tree, +target: U32, +q: U32, +v: U32, e: {U32.is_eq(target, q) == True{} : Bool}) ->
    {A.get(A.set(t, target, v), q) == v : U32}:
  %Equal.sym(U32, target, q, Count.same_index(target, q, e)) : {A.get(A.set(t, _, v), q) == v : U32}
  A.get_set(t, q, v)

def collision(+target: U32, +x: U32, +y: U32, ex: {U32.is_eq(target, x) == True{} : Bool}, ey: {U32.is_eq(target, y) == True{} : Bool},
    ne: {U32.is_eq(x, y) == False{} : Bool}) -> Empty:
  +same = Equal.trans(U32, x, target, y, Equal.sym(U32, target, x, Count.same_index(target, x, ex)), Count.same_index(target, y, ey))
  stuck : {U32.is_eq(y, y) == False{} : Bool} = (%same : {U32.is_eq(_, y) == False{} : Bool}; ne)
  yes : {U32.is_eq(y, y) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_eq(y, y), Nat.is_eq(U32.to_nat(y), U32.to_nat(y)), L.u32_is_eq_nat(y, y)) : {_ == True{} : Bool}; N.is_eq_refl(U32.to_nat(y)))
  N.internal_false_ne_true(Equal.trans(Bool, False{}, U32.is_eq(y, y), True{}, Equal.sym(Bool, U32.is_eq(y, y), False{}, stuck), yes))

def after(bx: Bool, by: Bool, +t: A.Tree, +d: Nat, +target: U32, +x: U32, +y: U32, +v: U32,
    ex: {U32.is_eq(target, x) == bx : Bool}, ey: {U32.is_eq(target, y) == by : Bool}, different: {U32.is_eq(x, y) == False{} : Bool},
    sh: A.shape(d, t) & A.shape(d, t), +hd: N.lt(d, 32n), +ht: N.lt(U32.to_nat(target), L.pow2(d)),
    hx: N.lt(U32.to_nat(x), L.pow2(d)), hy: N.lt(U32.to_nat(y), L.pow2(d)),
    prior: Fresh.Apart(A.get(t, x), A.get(t, y)), left: {v == A.get(t, x) : U32} -> Empty, right: {v == A.get(t, y) : U32} -> Empty) ->
    Fresh.Apart(A.get(A.set(t, target, v), x), A.get(A.set(t, target, v), y)):
  match bx by sh:
    case False{} False{} Tuple{sx, sy}:
      transport(A.get(t, x), A.get(t, y), A.get(A.set(t, target, v), x), A.get(A.set(t, target, v), y),
        A.frame(d, t, target, x, v, sx, hd, ht, hx, ex), A.frame(d, t, target, y, v, sy, hd, ht, hy, ey), prior)
    case True{} False{} Tuple{sx, sy}:
      transport(v, A.get(t, y), A.get(A.set(t, target, v), x), A.get(A.set(t, target, v), y),
        equal_write(t, target, x, v, ex), A.frame(d, t, target, y, v, sy, hd, ht, hy, ey), eq => nz => right(eq))
    case False{} True{} Tuple{sx, sy}:
      transport(A.get(t, x), v, A.get(A.set(t, target, v), x), A.get(A.set(t, target, v), y),
        A.frame(d, t, target, x, v, sx, hd, ht, hx, ex), equal_write(t, target, y, v, ey), eq => nz => left(Equal.sym(U32, A.get(t, x), v, eq)))
    case True{} True{} Tuple{sx, sy}:
      Empty.absurd(Fresh.Apart(A.get(A.set(t, target, v), x), A.get(A.set(t, target, v), y)), collision(target, x, y, ex, ey, different))

type Separate<-r: R.Layout, -w: U32, -d: Nat, -x: U32, -y: U32> is Type:
  Both{left: Ledger.Ledger<r, w, d, x>, right: Ledger.Ledger<r, w, d, y>, apart: Fresh.Apart(A.get(F.tree(r), x), A.get(F.tree(r), y))}

def start(+w: U32, +d: Nat, +x: U32, +y: U32) -> Separate<R.Reserved{A.zeros(d), 0}, w, d, x, y>:
  Both{Ledger.start(w, d, x), Ledger.start(w, d, y),
    eq => nz => N.internal_false_ne_true(Equal.sym(Bool, True{}, False{}, (%A.zeros_get(d, x) : {U32.is_eq(_, 0) == False{} : Bool}; nz)))}

def new_for(+t: A.Tree, +used: U32, +w: U32, +d: Nat, +j: U32, +cap: Nat,
    pointer_eq: {L.pow2(U32.to_nat(27)) == cap : Nat}, fits: N.lt(Nat.mul(L.pow2(d), U32.to_nat(w)), cap), pos: N.lt(0n, U32.to_nat(w)),
    state: Ledger.Ledger<R.Reserved{t, used}, w, d, j>, eq: {R.pointer(used) == A.get(t, j) : U32}) -> Empty:
  Ledger.Has{+count, +packed, total, sh, owner} = state
  +size = Nat.mul(L.pow2(d), U32.to_nat(w))
  +used_fit = Index.used_le(used, count, Slots.free(t), L.pow2(d), U32.to_nat(w), packed, total)
  Fresh.fresh(A.get(t, j), used, count, U32.to_nat(w), cap, pointer_eq, N.lt_of_le_of_lt(U32.to_nat(used), size, cap, used_fit, fits), packed, pos, owner, eq)

def write(+t: A.Tree, +used: U32, +w: U32, +d: Nat, +i: U32, +x: U32, +y: U32, +limit: Nat, +cap: Nat,
    +modulus: {L.pow2(32n) == limit : Nat}, +pointer_eq: {L.pow2(U32.to_nat(27)) == cap : Nat},
    +fits: N.lt(Nat.mul(L.pow2(d), U32.to_nat(w)), limit), +ptr_fit: N.lt(Nat.mul(L.pow2(d), U32.to_nat(w)), cap), +pos: N.lt(0n, U32.to_nat(w)),
    +hd: N.lt(d, 32n), +hi: N.lt(U32.to_nat(i), L.pow2(d)), +hx: N.lt(U32.to_nat(x), L.pow2(d)), +hy: N.lt(U32.to_nat(y), L.pow2(d)),
    +empty: {U32.is_eq(A.get(t, i), 0) == True{} : Bool}, ne: {U32.is_eq(x, y) == False{} : Bool}, sh: A.shape(d, t),
    lx: Ledger.Ledger<R.Reserved{t, used}, w, d, x> & Ledger.Ledger<R.Reserved{t, used}, w, d, x>,
    ly: Ledger.Ledger<R.Reserved{t, used}, w, d, y> & Ledger.Ledger<R.Reserved{t, used}, w, d, y>,
    apart: Fresh.Apart(A.get(t, x), A.get(t, y))) -> Separate<R.claim(True{}, i, w, used, t), w, d, x, y>:
  (x1, x2) = lx
  (y1, y2) = ly
  +v = R.pointer(used)
  distinct : Fresh.Apart(A.get(A.set(t, i, v), x), A.get(A.set(t, i, v), y)) =
    after(U32.is_eq(i, x), U32.is_eq(i, y), t, d, i, x, y, v, {==}, {==}, ne, A.shape_copy(d, t, sh), hd, hi, hx, hy, apart,
      eq => new_for(t, used, w, d, x, cap, pointer_eq, ptr_fit, pos, x1, eq),
      eq => new_for(t, used, w, d, y, cap, pointer_eq, ptr_fit, pos, y1, eq))
  Both{Ledger.enter(True{}, i, x, used, w, d, t, limit, empty, modulus, fits, hd, hi, hx, x2),
    Ledger.enter(True{}, i, y, used, w, d, t, limit, empty, modulus, fits, hd, hi, hy, y2), distinct}

def enter(empty: Bool, +t: A.Tree, +used: U32, +w: U32, +d: Nat, +i: U32, +x: U32, +y: U32, +limit: Nat, +cap: Nat,
    modulus: {L.pow2(32n) == limit : Nat}, pointer_eq: {L.pow2(U32.to_nat(27)) == cap : Nat},
    fits: N.lt(Nat.mul(L.pow2(d), U32.to_nat(w)), limit), ptr_fit: N.lt(Nat.mul(L.pow2(d), U32.to_nat(w)), cap), pos: N.lt(0n, U32.to_nat(w)),
    hd: N.lt(d, 32n), hi: N.lt(U32.to_nat(i), L.pow2(d)), hx: N.lt(U32.to_nat(x), L.pow2(d)), hy: N.lt(U32.to_nat(y), L.pow2(d)),
    e: {U32.is_eq(A.get(t, i), 0) == empty : Bool}, ne: {U32.is_eq(x, y) == False{} : Bool}, sh: A.shape(d, t),
    state: Separate<R.Reserved{t, used}, w, d, x, y>) -> Separate<R.claim(empty, i, w, used, t), w, d, x, y>:
  match empty state:
    case False{} h: h
    case True{} Both{left, right, apart}:
      +r : R.Layout = R.Reserved{t, used}
      write(t, used, w, d, i, x, y, limit, cap, modulus, pointer_eq, fits, ptr_fit, pos, hd, hi, hx, hy, e, ne, sh,
        Ledger.copy(r, w, d, x, left), Ledger.copy(r, w, d, y, right), apart)

def reserve(long: Bool, +msb: Bool, +root: U32, +max: U32, +len: U32, +code: U32, +t: A.Tree, +used: U32, +d: Nat,
    +x: U32, +y: U32, +limit: Nat, +cap: Nat, modulus: {L.pow2(32n) == limit : Nat}, pointer_eq: {L.pow2(U32.to_nat(27)) == cap : Nat},
    fits: N.lt(Nat.mul(L.pow2(d), U32.to_nat(R.size(root, max))), limit), ptr_fit: N.lt(Nat.mul(L.pow2(d), U32.to_nat(R.size(root, max))), cap),
    pos: N.lt(0n, U32.to_nat(R.size(root, max))), hd: N.lt(d, 32n), hi: Lookup.root_bound(long, d, B.prefix(msb, root, len, code)),
    hx: N.lt(U32.to_nat(x), L.pow2(d)), hy: N.lt(U32.to_nat(y), L.pow2(d)), ne: {U32.is_eq(x, y) == False{} : Bool}, sh: A.shape(d, t),
    state: Separate<R.Reserved{t, used}, R.size(root, max), d, x, y>) -> Separate<R.reserve(long, msb, root, max, len, code, t, used), R.size(root, max), d, x, y>:
  match long:
    case False{}: state
    case True{}:
      +i = B.prefix(msb, root, len, code)
      enter(U32.is_eq(A.get(t, i), 0), t, used, R.size(root, max), d, i, x, y, limit, cap,
        modulus, pointer_eq, fits, ptr_fit, pos, hd, hi, hx, hy, {==}, ne, sh, state)

def run(es: List<&2, B.Encoding>, +msb: Bool, +root: U32, +max: U32, +r: R.Layout, +d: Nat,
    +x: U32, +y: U32, +limit: Nat, +cap: Nat, +modulus: {L.pow2(32n) == limit : Nat}, +pointer_eq: {L.pow2(U32.to_nat(27)) == cap : Nat},
    +fits: N.lt(Nat.mul(L.pow2(d), U32.to_nat(R.size(root, max))), limit), +ptr_fit: N.lt(Nat.mul(L.pow2(d), U32.to_nat(R.size(root, max))), cap),
    +pos: N.lt(0n, U32.to_nat(R.size(root, max))), +hd: N.lt(d, 32n), +hx: N.lt(U32.to_nat(x), L.pow2(d)), +hy: N.lt(U32.to_nat(y), L.pow2(d)),
    +ne: {U32.is_eq(x, y) == False{} : Bool}, bounds: Lookup.bounded(es, msb, root, d), sh: A.shape(d, F.tree(r)),
    state: Separate<r, R.size(root, max), d, x, y>) -> Separate<Plan.run(es, msb, root, max, r), R.size(root, max), d, x, y>:
  match es r:
    case Nil{} R.Reserved{t, used}: state
    case Con{B.Encoding{s, +len, +code}, +tail} R.Reserved{+t, +used}:
      (hi, rest) = bounds
      +long = U32.is_gt(len, root)
      +next = R.reserve(long, msb, root, max, len, code, t, used)
      Lookup.carry(d, t, Separate<Plan.run(tail, msb, root, max, next), R.size(root, max), d, x, y>, A.shape_copy(d, t, sh),
        a => b => run(tail, msb, root, max, next, d, x, y, limit, cap, modulus, pointer_eq, fits, ptr_fit, pos, hd, hx, hy, ne, rest,
          Lookup.reserve_shape(long, msb, root, max, len, code, t, used, d, a),
          reserve(long, msb, root, max, len, code, t, used, d, x, y, limit, cap, modulus, pointer_eq, fits, ptr_fit, pos, hd, hi, hx, hy, ne, b, state)))