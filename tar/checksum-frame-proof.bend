import Base
import ./checksum-proof.bend as Sum
import ./header-proof.bend as Header
import ../bytes/append-proof.bend as Packed
import ../bits/array-proof.bend as Bound
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def poke.word(+t: Tree.Tree<U32>, +j: U32, +v: U32) -> U32:
  +old = Tree.read(U32, t, U32.shrn(j, 2n))
  +s = Bytes.shift(j)
  U32.or(U32.and(old, U32.xor(U32.shln(255, s), 4294967295)), U32.shln(Bytes.b8(v), s))

def poke.other(+t: Tree.Tree<U32>, +j: U32, +k: U32, +v: U32, apart: {Packed.apart(t, U32.shrn(j, 2n), k) == True{} : Bool}) ->
  {Tree.read(U32, Packed.poke(t, j, v), k) == Tree.read(U32, t, k) : U32}:
  Packed.read_set_other(t, U32.shrn(j, 2n), k, poke.word(t, j, v), apart)

def poke.apart(+t: Tree.Tree<U32>, +j: U32, +k: U32, +i: U32, +v: U32, apart: {Packed.apart(t, k, i) == True{} : Bool}) ->
  {Packed.apart(Packed.poke(t, j, v), k, i) == True{} : Bool}:
  %Equal.sym(Bool, Packed.apart(Packed.poke(t, j, v), k, i), Packed.apart(t, k, i), Packed.apart_set(t, U32.shrn(j, 2n), k, i, poke.word(t, j, v))) : {_ == True{} : Bool}
  apart

def OctApart(f: Nat, +t: Tree.Tree<U32>, +j: U32, +k: U32) -> Type:
  match f:
    case 0n:
      Unit
    case 1n+p:
      {Packed.apart(t, U32.shrn(j, 2n), k) == True{} : Bool} & OctApart(p, t, U32.sub(j, 1), k)

def oct.apart(f: Nat, +t: Tree.Tree<U32>, +j: U32, +i: U32, +k: U32, +v: U32, h: OctApart(f, t, j, k)) ->
  OctApart(f, Packed.poke(t, i, v), j, k):
  match f:
    case 0n:
      Unit{}
    case 1n+ +p:
      (h1, h2) = h
      (poke.apart(t, i, U32.shrn(j, 2n), k, v, h1), oct.apart(p, t, U32.sub(j, 1), i, k, v, h2))

def oct.other(f: Nat, +t: Tree.Tree<U32>, +j: U32, +k: U32, +v: U32, apart: OctApart(f, t, j, k)) ->
  {Tree.read(U32, Header.oct(f, t, j, v), k) == Tree.read(U32, t, k) : U32}:
  match f:
    case 0n:
      {==}
    case 1n+ +p:
      (head, rest) = apart
      +c = U32.add(48, U32.and(v, 7))
      +next = Packed.poke(t, j, c)
      +i = U32.sub(j, 1)
      +r = U32.shrn(v, 3n)
      Equal.trans(U32, Tree.read(U32, Header.oct(p, next, i, r), k), Tree.read(U32, next, k), Tree.read(U32, t, k),
        oct.other(p, next, i, k, r, oct.apart(p, t, i, j, k, c, rest)), poke.other(t, j, k, c, head))

def checksum.other(+t: Tree.Tree<U32>, +v: U32, +k: U32, +left: {Packed.apart(t, 37, k) == True{} : Bool}, +right: {Packed.apart(t, 38, k) == True{} : Bool}) ->
  {Tree.read(U32, Sum.checksum.tree(t, v), k) == Tree.read(U32, t, k) : U32}:
  +l = poke.apart(t, 154, 37, k, 0, left)
  +r = poke.apart(t, 154, 38, k, 0, right)
  +b = Packed.poke(t, 154, 0)
  Equal.trans(U32, Tree.read(U32, Sum.checksum.tree(t, v), k), Tree.read(U32, b, k), Tree.read(U32, t, k),
    oct.other(6n, b, 153, k, v, (r, r, l, l, l, l, Unit{})), poke.other(t, 154, k, 0, right))

type Side is Data:
  Before{}
  After{}

def Outside(side: Side, +k: U32, +f: Nat) -> Data:
  match side:
    case Before{}:
      MNat.le(Nat.add(f, U32.to_nat(k)), 37n)
    case After{}:
      MNat.lt(38n, U32.to_nat(k))

def apart.before(+k: U32, +f: Nat, h: MNat.le(1n+Nat.add(f, U32.to_nat(k)), 37n)) ->
  MNat.lt(U32.to_nat(k), 37n):
  +kn = U32.to_nat(k)
  MNat.lt_of_lt_of_le(kn, 1n+Nat.add(f, kn), 37n, MNat.lt_of_le_of_lt(kn, Nat.add(f, kn), 1n+Nat.add(f, kn),
    MNat.le_add_left(kn, f), MNat.lt_succ_self(Nat.add(f, kn))), h)

def apart.checksum(side: Side, +k: U32, +f: Nat, +h: Outside(side, k, 1n+f)) ->
  {37 != k : U32} & {38 != k : U32}:
  match side:
    case Before{}:
      +p = apart.before(k, f, h)
      (e => Packed.u32_ne_gt(37, k, p, e),
        e => Packed.u32_ne_gt(38, k, MNat.lt_trans(U32.to_nat(k), 37n, 38n, p, {==}), e))
    case After{}:
      (e => Packed.u32_ne_gt(k, 37, MNat.lt_trans(37n, 38n, U32.to_nat(k), {==}, h), Equal.sym(U32, 37, k, e)),
        e => Packed.u32_ne_gt(k, 38, h, Equal.sym(U32, 38, k, e)))

def outside.next(side: Side, +k: U32, +f: Nat, ek: {U32.to_nat(U32.add(k, 1)) == 1n+U32.to_nat(k) : Nat}, h: Outside(side, k, 1n+f)) ->
  Outside(side, U32.add(k, 1), f):
  match side:
    case Before{}:
      %Equal.sym(Nat, U32.to_nat(U32.add(k, 1)), 1n+U32.to_nat(k), ek) : MNat.le(Nat.add(f, _), 37n)
      %Equal.sym(Nat, Nat.add(f, 1n+U32.to_nat(k)), 1n+Nat.add(f, U32.to_nat(k)), MNat.add_succ(f, U32.to_nat(k))) : MNat.le(_, 37n)
      h
    case After{}:
      %Equal.sym(Nat, U32.to_nat(U32.add(k, 1)), 1n+U32.to_nat(k), ek) : MNat.lt(38n, _)
      MNat.lt_trans(38n, U32.to_nat(k), 1n+U32.to_nat(k), h, MNat.lt_succ_self(U32.to_nat(k)))

def ne.bool(same: Bool, +a: U32, +b: U32, e: {U32.is_eq(a, b) == same : Bool}, ne: {a != b : U32}) ->
  {U32.is_eq(a, b) == False{} : Bool}:
  match same:
    case False{}:
      e
    case True{}:
      Empty.absurd({U32.is_eq(a, b) == False{} : Bool}, ne(Packed.u32_eq_true(a, b, e)))

def word.outside(+d: Nat, +t: Tree.Tree<U32>, +v: U32, +k: U32, +hd: MNat.lt(d, 32n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d)),
  +h38: MNat.lt(38n, Lemmas.pow2(d)), shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
  ne: {37 != k : U32} & {38 != k : U32}) ->
  {Tree.read(U32, t, k) == Tree.read(U32, Sum.checksum.tree(t, v), k) : U32}:
  (hl, hr) = shape
  (nl, nr) = ne
  +h37 = MNat.lt_trans(37n, 38n, Lemmas.pow2(d), {==}, h38)
  Equal.sym(U32, Tree.read(U32, Sum.checksum.tree(t, v), k), Tree.read(U32, t, k),
    checksum.other(t, v, k, Packed.apart_bounded(d, t, 37, k, hl, hd, h37, hk, ne.bool(U32.is_eq(37, k), 37, k, {==}, nl)),
      Packed.apart_bounded(d, t, 38, k, hr, hd, h38, hk, ne.bool(U32.is_eq(38, k), 38, k, {==}, nr))))

def words.next(+k: U32, +f: Nat, +limit: Nat,
  e: {U32.to_nat(U32.add(k, 1)) == 1n+U32.to_nat(k) : Nat}, end: MNat.le(1n+Nat.add(f, U32.to_nat(k)), limit)) ->
  MNat.le(Nat.add(f, U32.to_nat(U32.add(k, 1))), limit):
  +n = U32.to_nat(k)
  %Equal.sym(Nat, U32.to_nat(U32.add(k, 1)), 1n+n, e) : MNat.le(Nat.add(f, _), limit)
  %Equal.sym(Nat, Nat.add(f, 1n+n), 1n+Nat.add(f, n), MNat.add_succ(f, n)) : MNat.le(_, limit)
  end

def word.next(+k: U32, +f: Nat, +limit: Nat, hu: MNat.lt(limit, Lemmas.pow2(32n)), end: MNat.le(1n+Nat.add(f, U32.to_nat(k)), limit)) ->
  {U32.to_nat(U32.add(k, 1)) == 1n+U32.to_nat(k) : Nat}:
  +n = U32.to_nat(k)
  +h = MNat.le_trans(1n+n, 1n+Nat.add(f, n), limit, MNat.succ_le_succ(n, Nat.add(f, n), MNat.le_add_left(n, f)), end)
  Packed.add_one_nat(k, MNat.lt_of_le_of_lt(1n+n, limit, Lemmas.pow2(32n), h, hu))

def words.outside(f: Nat, +side: Side, +d: Nat, +limit: Nat, +t: Tree.Tree<U32>, +v: U32, +k: U32,
  shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 32n), +hl: MNat.le(limit, Lemmas.pow2(d)),
  +hu: MNat.lt(limit, Lemmas.pow2(32n)), +h38: MNat.lt(38n, Lemmas.pow2(d)),
  +outside: Outside(side, k, f), +end: MNat.le(Nat.add(f, U32.to_nat(k)), limit)) ->
  Sum.WordsSame(f, t, Sum.checksum.tree(t, v), k):
  match f shape:
    case 0n _:
      Unit{}
    case 1n+ +p Tuple{sh, rest}:
      +n = U32.to_nat(k)
      +cap = Lemmas.pow2(d)
      +b = Nat.add(p, n)
      +at = MNat.lt_of_lt_of_le(n, 1n+b, cap,
        MNat.lt_of_le_of_lt(n, b, 1n+b, MNat.le_add_left(n, p), MNat.lt_succ_self(b)), MNat.le_trans(1n+b, limit, cap, end, hl))
      +e : {U32.to_nat(U32.add(k, 1)) == 1n+n : Nat} = word.next(k, p, limit, hu, end)
      (word.outside(d, t, v, k, hd, at, h38, Bound.shape_copy(d, Packed.as_bits(t), sh), apart.checksum(side, k, p, outside)),
        words.outside(p, side, d, limit, t, v, U32.add(k, 1), Bound.shape_copy(d, Packed.as_bits(t), rest),
          hd, hl, hu, h38, outside.next(side, k, p, e, outside), words.next(k, p, limit, e, end)))
