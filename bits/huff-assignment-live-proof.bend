import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-assign-proof.bend as Assign
import ./huff-assignment-frame-proof.bend as Frame
import ./huff-block-slots-proof.bend as Block
import ./huff-canonical-entry-proof.bend as E
import ./huff-cursors-proof.bend as C
import ./huff-plan-membership-proof.bend as M
import ./huff-plan-reserve-proof.bend as P
import ./huff-prefix-state-proof.bend as Trace
import ./huff-protected-root-fold-proof.bend as Valid
import ./huff-reservation-catalog-proof.bend as Catalog
import ./huff-reserve-account-proof.bend as Account
import ./huff-reserve-frame-proof.bend as RF
import ./huff-table-limits-proof.bend as Limit
import ./huff-reserve-proof.bend as R

def width(+root: U32, +max: U32) -> Nat:
  L.pow2(U32.to_nat(U32.sub(max, root)))

def initial(+r: R.Layout) -> Assign.Tables:
  Assign.Tables{RF.tree(r), A.zeros(Catalog.depth(r))}

def key_fit(+xs: List<&2, B.Code>, +msb: Bool, +root: U32, +len: U32, +code: U32, +rank: Nat,
    long: {U32.is_gt(len, root) == True{} : Bool}, cert: E.Entry<xs, len, code, rank>) -> N.lt(U32.to_nat(B.prefix(msb, root, len, code)), L.pow2(U32.to_nat(root))):
  P.prefix(True{}, msb, root, len, code, xs, rank, long, cert)

def entry(+xs: List<&2, B.Code>, +cursor: A.Tree, +msb: Bool, +root: U32, +sym: U32, +len: U32, +code: U32, +i: Nat, +limit: Nat, +cap: Nat, +fuel_cap: Nat,
    +dim: Catalog.Geometry<root, B.lens.max(xs, 0), limit, cap, fuel_cap>, width_eq: {U32.to_nat(R.size(root, B.lens.max(xs, 0))) == width(root, B.lens.max(xs, 0)) : Nat},
    +valid: Valid.Valid<xs, cursor, limit>, long: {U32.is_gt(len, root) == True{} : Bool},
    fit: N.lt(U32.to_nat(B.prefix(msb, root, len, code)), L.pow2(U32.to_nat(root))), at: M.At(~B.Encoding, C.ordered(xs, cursor), i, B.Encoding{sym, len, code})) ->
    Block.Live<A.get(RF.tree(Catalog.booked(C.ordered(xs, cursor), msb, root, B.lens.max(xs, 0))), B.prefix(msb, root, len, code)),
      Account.used(Catalog.booked(C.ordered(xs, cursor), msb, root, B.lens.max(xs, 0))), width(root, B.lens.max(xs, 0)),
      Catalog.depth(Catalog.booked(C.ordered(xs, cursor), msb, root, B.lens.max(xs, 0))), limit>:
  +es = C.ordered(xs, cursor)
  +max = B.lens.max(xs, 0)
  +r = Catalog.booked(es, msb, root, max)
  +key = B.prefix(msb, root, len, code)
  %width_eq : Block.Live<A.get(RF.tree(r), key), Account.used(r), _, Catalog.depth(r), limit>
  Catalog.live(es, msb, root, max, key, limit, cap, fuel_cap, dim, fit,
    (P.all(es, Nil{}, xs, cursor, limit, msb, root, valid, {==}), P.all(es, Nil{}, xs, cursor, limit, msb, root, valid, {==})),
    P.visit(es, i, msb, root, sym, len, code, at, long))

def current(+xs: List<&2, B.Code>, +cursor: A.Tree, +msb: Bool, +root: U32, +len: U32, +code: U32, +i: Nat, +limit: Nat, +cap: Nat, +fuel_cap: Nat, +log: Trace.Trace<xs>,
    +valid: Valid.Valid<xs, cursor, limit>, dims: Catalog.Geometry<root, B.lens.max(xs, 0), limit, cap, fuel_cap>,
    +word: {L.pow2(32n) == limit : Nat}, +hd: N.lt(U32.to_nat(root), 32n), enough: N.lt(Nat.double(L.pow2(U32.to_nat(root))), limit),
    +long: {U32.is_gt(len, root) == True{} : Bool}, +cert: E.Entry<xs, len, code, M.count_before(C.ordered(xs, cursor), i, len)>) ->
    {A.get(Frame.table(False{}, Trace.state(xs, log, msb, root, initial(Catalog.booked(C.ordered(xs, cursor), msb, root, B.lens.max(xs, 0))))), B.prefix(msb, root, len, code)) ==
      A.get(RF.tree(Catalog.booked(C.ordered(xs, cursor), msb, root, B.lens.max(xs, 0))), B.prefix(msb, root, len, code)) : U32}:
  +es = C.ordered(xs, cursor)
  +max = B.lens.max(xs, 0)
  +r = Catalog.booked(es, msb, root, max)
  +rank = M.count_before(es, i, len)
  +d = U32.to_nat(root)
  +lo : N.lt(U32.to_nat(root), U32.to_nat(len)) = P.length_long(root, len, long)
  +fit : N.lt(U32.to_nat(B.prefix(msb, root, len, code)), L.pow2(d)) = key_fit(xs, msb, root, len, code, rank, long, cert)
  sh : A.shape(d, Frame.table(False{}, initial(r))) =
    Catalog.shape(es, msb, root, max, limit, cap, fuel_cap, dims, P.all(es, Nil{}, xs, cursor, limit, msb, root, valid, {==}))
  Trace.stable(xs, log, msb, root, initial(r), len, code, rank, limit, word, lo, hd, enough, sh, fit, cert)

def max16(+xs: List<&2, B.Code>, +cursor: A.Tree, +limit: Nat, accept: Valid.Valid<xs, cursor, limit>) -> N.le(U32.to_nat(B.lens.max(xs, 0)), 16n):
  Valid.Accepted{word, fit, widths, ready} = accept
  E.max_fits(xs, widths)

def twice_root(+xs: List<&2, B.Code>, +cursor: A.Tree, +root: U32, +limit: Nat,
    word: {L.pow2(32n) == limit : Nat}, le: N.le(U32.to_nat(root), U32.to_nat(B.lens.max(xs, 0))), valid: Valid.Valid<xs, cursor, limit>) ->
    N.lt(Nat.double(L.pow2(U32.to_nat(root))), limit):
  +d = U32.to_nat(root)
  Limit.double_fit(d, limit, word, N.le_trans(d, U32.to_nat(B.lens.max(xs, 0)), 16n, le, max16(xs, cursor, limit, valid)))
