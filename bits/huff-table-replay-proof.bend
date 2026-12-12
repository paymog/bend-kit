import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-assign-proof.bend as Assign
import ./huff-assignment-live-proof.bend as Live
import ./huff-build-proof.bend as Build
import ./huff-count-proof.bend as Count
import ./huff-cursor-frame-proof.bend as Frame
import ./huff-cursors-proof.bend as C
import ./huff-depth-proof.bend as Depth
import ./huff-length-proof.bend as Len
import ./huff-program-proof.bend as Program
import ./huff-protected-root-fold-proof.bend as Valid
import ./huff-reservation-catalog-proof.bend as Catalog
import ./huff-reserve-plan-proof.bend as Res
import ./huff-reserve-proof.bend as R
import ./huff-table-limits-proof.bend as Limit

def min_small_case(lt: Bool, +a: U32, +b: U32, eq: {U32.is_lt(a, b) == lt : Bool}, h: N.le(U32.to_nat(a), U32.to_nat(b))) ->
    {Bool.pick(U32, lt, a, b) == a : U32}:
  match lt:
    case True{}: {==}
    case False{}: L.u32_to_nat_inj(b, a, N.le_antisymm(U32.to_nat(b), U32.to_nat(a), Limit.not_below(a, b, eq), h))

def min_small(+a: U32, +b: U32, le: N.le(U32.to_nat(a), U32.to_nat(b))) -> {U32.min(a, b) == a : U32}:
  match a b:
    case U32{+x} U32{+y}: min_small_case(U32.is_lt(U32{x}, U32{y}), U32{x}, U32{y}, {==}, le)

def min_large_case(test: Bool, +a: U32, +b: U32, eq: {U32.is_lt(a, b) == test : Bool}, h: N.lt(U32.to_nat(b), U32.to_nat(a))) ->
    {Bool.pick(U32, test, a, b) == b : U32}:
  match test:
    case False{}: {==}
    case True{}:
      +x = U32.to_nat(a)
      +y = U32.to_nat(b)
      Empty.absurd({a == b : U32}, N.lt_irrefl(x)(N.lt_trans(x, y, x, Limit.below(a, b, eq), h)))

def min_large(+a: U32, +b: U32, h: N.lt(U32.to_nat(b), U32.to_nat(a))) -> {U32.min(a, b) == b : U32}:
  match a b:
    case U32{+x} U32{+y}: min_large_case(U32.is_lt(U32{x}, U32{y}), U32{x}, U32{y}, {==}, h)

def planned(small: Bool, +xs: List<&2, B.Code>, +n: A.Tree, +msb: Bool, +root: U32, +max: U32) -> Assign.Tables:
  match small:
    case True{}: Assign.Tables{A.zeros(U32.to_nat(root)), A.zeros(0n)}
    case False{}: Live.initial(Catalog.booked(C.ordered(xs, n), msb, root, max))

def cursors_shape(+xs: List<&2, B.Code>, +n: A.Tree, ready: {C.build(xs) == C.CursorTable{n, True{}} : C.Cursors}) -> A.shape(5n, n):
  %ready : A.shape(5n, Frame.tree(_))
  Frame.shape(17n, 1, 0, 0, 1, True{}, A.zeros(5n), Count.table(xs, A.zeros(5n)), A.zeros_shape(5n))

def booked(+xs: List<&2, B.Code>, +n: A.Tree, +msb: Bool, +root: U32, +max: U32, +limit: Nat, valid: Valid.Valid<xs, n, limit>) ->
    {R.run(xs, msb, root, max, n, Catalog.initial(root)) == Catalog.booked(C.ordered(xs, n), msb, root, max) : R.Layout}:
  Valid.Accepted{word, fit, lengths, +ready} = valid
  Res.exact(xs, msb, root, max, n, n, Catalog.initial(root), cursors_shape(xs, n, ready), cursors_shape(xs, n, ready), {==}, Len.bounded(xs, lengths))

def big_reserved(+xs: List<&2, B.Code>, +n: A.Tree, +msb: Bool, +root: U32, +max: U32, r: R.Layout) ->
    {Build.reserved(msb, max, root, xs, n, r) == Assign.run(xs, msb, root, max, Program.with_cursors(n, Live.initial(r))) : Assign.Tables}:
  match r:
    case R.Reserved{t, used}: {==}

def large(+xs: List<&2, B.Code>, +n: A.Tree, +msb: Bool, +max: U32, +limit: Nat, valid: Valid.Valid<xs, n, limit>) ->
    {Build.tables(False{}, msb, max, xs, n) == Program.run(C.ordered(xs, n), msb, U32.min(max, 9), max, planned(False{}, xs, n, msb, U32.min(max, 9), max)) : Assign.Tables}:
  +root = U32.min(max, 9)
  +r = Catalog.booked(C.ordered(xs, n), msb, root, max)
  %Equal.sym(R.Layout, R.run(xs, msb, root, max, n, Catalog.initial(root)), r, booked(xs, n, msb, root, max, limit, valid)) :
    {Build.reserved(msb, max, root, xs, n, _) == Program.run(C.ordered(xs, n), msb, root, max, Live.initial(r)) : Assign.Tables}
  Equal.trans(Assign.Tables, Build.reserved(msb, max, root, xs, n, r), Assign.run(xs, msb, root, max, Program.with_cursors(n, Live.initial(r))),
    Program.run(C.ordered(xs, n), msb, root, max, Live.initial(r)), big_reserved(xs, n, msb, root, max, r), Program.exact(xs, msb, root, max, n, Live.initial(r)))

def small(+xs: List<&2, B.Code>, +n: A.Tree, +msb: Bool, +max: U32, h: N.le(U32.to_nat(max), 9n)) ->
    {Build.tables(True{}, msb, max, xs, n) == Program.run(C.ordered(xs, n), msb, U32.min(max, 9), max, planned(True{}, xs, n, msb, U32.min(max, 9), max)) : Assign.Tables}:
  %Equal.sym(U32, U32.min(max, 9), max, min_small(max, 9, h)) :
    {Build.tables(True{}, msb, max, xs, n) == Program.run(C.ordered(xs, n), msb, _, max, planned(True{}, xs, n, msb, _, max)) : Assign.Tables}
  Program.exact(xs, msb, max, max, n, planned(True{}, xs, n, msb, max, max))
