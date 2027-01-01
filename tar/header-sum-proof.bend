import Base
import ./tar.bend as Tar
import ./header-proof.bend as H
import ./checksum-proof.bend as Sum
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def bounded.sum(+f: Nat, +t: Tree.Tree<U32>, +cap: Nat,
  end: MNat.lt(Nat.add(0n, Nat.mul(f, 1020n)), cap), wide: MNat.le(cap, Lemmas.pow2(32n)),
  b2: MNat.lt(510n, cap), b3: MNat.lt(765n, cap), b4: MNat.lt(1020n, cap)) ->
  {U32.to_nat(H.sum(f, t, 0, 0)) == Nat.add(U32.to_nat(0), Sum.plain.sum(f, t, 0)) : Nat}:
  Sum.sum.exact(f, t, 0, 0, 0n, cap, {==}, end, wide, b2, b3, b4)

def bounded.header(+f: Nat, +t: Tree.Tree<U32>, +cap: Nat, +ef: {f == Lemmas.pow2(7n) : Nat},
  +ec: {cap == Lemmas.pow2(18n) : Nat}) ->
  {U32.to_nat(H.sum(f, t, 0, 0)) == Nat.add(U32.to_nat(0), Sum.plain.sum(f, t, 0)) : Nat}:
  bounded.sum(f, t, cap, Sum.header.sum.limit(f, cap, ef, ec), Sum.cap.width(cap, ec),
    Sum.cap.bound(510n, cap, ec, {==}), Sum.cap.bound(765n, cap, ec, {==}), Sum.cap.bound(1020n, cap, ec, {==}))

def HeaderSum(+t: Tree.Tree<U32>, +v: U32, +outside: Nat) -> Type:
  {U32.to_nat(v) == Nat.add(U32.to_nat(Tar.wsum(Tree.read(U32, t, 37))),
    Nat.add(U32.to_nat(Tar.wsum(Tree.read(U32, t, 38))), outside)) : Nat}

def partition.header(+f: Nat, +t: Tree.Tree<U32>, ef: {f == 128n : Nat}) ->
  {Sum.plain.sum(f, t, 0) == Nat.add(U32.to_nat(Tar.wsum(Tree.read(U32, t, 37))),
    Nat.add(U32.to_nat(Tar.wsum(Tree.read(U32, t, 38))), Sum.outside.sum(t))) : Nat}:
  %Equal.sym(Nat, f, 128n, ef) :
    {Sum.plain.sum(_, t, 0) == Nat.add(U32.to_nat(Tar.wsum(Tree.read(U32, t, 37))),
      Nat.add(U32.to_nat(Tar.wsum(Tree.read(U32, t, 38))), Sum.outside.sum(t))) : Nat}
  Sum.partition(37n, 89n, t, 0)

def exact.header(+f: Nat, +cap: Nat, +t: Tree.Tree<U32>, +ef: {f == 128n : Nat}, +ec: {cap == Lemmas.pow2(18n) : Nat}) ->
  HeaderSum(t, H.sum(f, t, 0, 0), Sum.outside.sum(t)):
  +v = H.sum(f, t, 0, 0)
  +a = U32.to_nat(Tar.wsum(Tree.read(U32, t, 37)))
  +b = U32.to_nat(Tar.wsum(Tree.read(U32, t, 38)))
  Equal.trans(Nat, U32.to_nat(v), Sum.plain.sum(f, t, 0), Nat.add(a, Nat.add(b, Sum.outside.sum(t))),
    bounded.header(f, t, cap, ef, ec), partition.header(f, t, ef))

def header.positive(+t: Tree.Tree<U32>, +s: U32, +outside: Nat, +cap: Nat, +ec: {cap == Lemmas.pow2(18n) : Nat},
  exact: HeaderSum(t, s, outside), space: {U32.and(U32.shrn(Tree.read(U32, t, 38), 24n), 255) == 32 : U32}) ->
  {U32.is_eq(s, 0) == False{} : Bool}:
  Sum.header.nonzero(s, U32.to_nat(Tar.wsum(Tree.read(U32, t, 37))), Tree.read(U32, t, 38), outside, cap, exact, space,
    Sum.cap.width(cap, ec), Sum.cap.bound(510n, cap, ec, {==}), Sum.cap.bound(765n, cap, ec, {==}), Sum.cap.bound(1020n, cap, ec, {==}))

def space.sum(+w: U32, e: {w == 538976288 : U32}) -> {U32.to_nat(Tar.wsum(w)) == 128n : Nat}:
  Equal.cong(U32, Nat, x => U32.to_nat(Tar.wsum(x)), w, 538976288, e)

def checksum.revised(+t: Tree.Tree<U32>, +r: Tree.Tree<U32>, +before: U32, +after: U32, +src: Nat, +dst: Nat,
  old: HeaderSum(t, before, src), new: HeaderSum(r, after, dst),
  left: {Tree.read(U32, t, 37) == 538976288 : U32}, right: {Tree.read(U32, t, 38) == 538976288 : U32},
  outside: {src == dst : Nat}) ->
  {U32.add(U32.sub(U32.sub(after, Tar.wsum(Tree.read(U32, r, 37))), Tar.wsum(Tree.read(U32, r, 38))), 256) == before : U32}:
  +x = Tar.wsum(Tree.read(U32, t, 37))
  +y = Tar.wsum(Tree.read(U32, t, 38))
  Sum.adjusted(after, Tar.wsum(Tree.read(U32, r, 37)), Tar.wsum(Tree.read(U32, r, 38)), before, src, dst, new,
    Sum.spaced(U32.to_nat(before), U32.to_nat(x), U32.to_nat(y), src, old,
      space.sum(Tree.read(U32, t, 37), left), space.sum(Tree.read(U32, t, 38), right)), outside)
