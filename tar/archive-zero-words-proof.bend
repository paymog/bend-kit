import Base
import ./archive-bounds-proof.bend as B
import ./terminator-proof.bend as End
import ./window-proof.bend as W
import ./window-relocate-proof.bend as Rel
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as M
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/lane-proof.bend as Lane
import ../bytes/ops-proof.bend as Ops
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Zeros(+t: Tree.Tree<U32>, +p: U32) -> Data:
  Lane.Zero(Lane.drop_s(Nat.mul(U32.to_nat(p), 4n), M.bytes_of(t)))

def word_next(+p: U32, e: {U32.to_nat(U32.add(p, 1)) == Nat.add(U32.to_nat(p), 1n) : Nat}) ->
    {Nat.mul(U32.to_nat(U32.add(p, 1)), 4n) == Nat.add(Nat.mul(U32.to_nat(p), 4n), 4n) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.add(p, 1)), Nat.add(U32.to_nat(p), 1n), e) : {Nat.mul(_, 4n) == Nat.add(Nat.mul(U32.to_nat(p), 4n), 4n) : Nat}
  N.add_mul(U32.to_nat(p), 1n, 4n)

def pieces(+t: Tree.Tree<U32>, +p: U32, +s: String, e: {Nat.mul(U32.to_nat(U32.add(p, 1)), 4n) == Nat.add(Nat.mul(U32.to_nat(p), 4n), 4n) : Nat},
    +all: {s == Lane.drop_s(Nat.mul(U32.to_nat(p), 4n), M.bytes_of(t)) : String},
    split: +Sigma<Lane.Zero(M.take_s(4n, s)), _ => Lane.Zero(Lane.drop_s(4n, s))>) ->
    Lane.Zero(W.window(Nat.mul(U32.to_nat(p), 4n), 4n, M.bytes_of(t))) & Zeros(t, U32.add(p, 1)):
  (a, b) = split
  +q = Nat.mul(U32.to_nat(p), 4n)
  +raw = M.bytes_of(t)
  (%all : Lane.Zero(M.take_s(4n, _)); a,
   (%Equal.sym(Nat, Nat.mul(U32.to_nat(U32.add(p, 1)), 4n), Nat.add(q, 4n), e) : Lane.Zero(Lane.drop_s(_, raw));
    %Equal.sym(String, Lane.drop_s(Nat.add(q, 4n), raw), Lane.drop_s(4n, Lane.drop_s(q, raw)), Pad.drop_add(q, 4n, raw)) : Lane.Zero(_);
    %all : Lane.Zero(Lane.drop_s(4n, _)); b))

def split_zero(+t: Tree.Tree<U32>, +p: U32, e: {U32.to_nat(U32.add(p, 1)) == Nat.add(U32.to_nat(p), 1n) : Nat}, z: Zeros(t, p)) ->
    Lane.Zero(W.window(Nat.mul(U32.to_nat(p), 4n), 4n, M.bytes_of(t))) & Zeros(t, U32.add(p, 1)):
  +s = Lane.drop_s(Nat.mul(U32.to_nat(p), 4n), M.bytes_of(t))
  +a = M.take_s(4n, s)
  +b = Lane.drop_s(4n, s)
  pieces(t, p, s, word_next(p, e), {==}, M.zero_split(a, b, Ops.zero_rw(a ++ b, s, M.take_drop(4n, s), z)))

def zero_word(+d: Nat, +t: Tree.Tree<U32>, +p: U32, sh: Shape.shape(d, Packed.as_bits(t)),
    hd: N.lt(d, 31n), hi: N.lt(U32.to_nat(p), L.pow2(d)),
    z: Lane.Zero(W.window(Nat.mul(U32.to_nat(p), 4n), 4n, M.bytes_of(t)))) -> {Tree.read(U32, t, p) == 0 : U32}:
  +v = Tree.read(U32, t, p)
  +s = W.window(Nat.mul(U32.to_nat(p), 4n), 4n, M.bytes_of(t))
  Lane.zero_word(4n, v, Lane.full(v), Ops.zero_rw(Lane.lanes(4n, v), s, Ops.word_lanes(d, t, p, M.triple(d, t, sh), hd, hi), z))

def fits_next(+k: Nat, +p: U32, +cap: Nat, +e: {U32.to_nat(U32.add(p, 1)) == Nat.add(U32.to_nat(p), 1n) : Nat},
    h: N.le(Nat.add(U32.to_nat(p), 1n+k), cap)) -> N.le(Nat.add(U32.to_nat(U32.add(p, 1)), k), cap):
  +n = U32.to_nat(p)
  %Equal.sym(Nat, U32.to_nat(U32.add(p, 1)), Nat.add(n, 1n), e) : N.le(Nat.add(_, k), cap)
  %Equal.sym(Nat, Nat.add(Nat.add(n, 1n), k), Nat.add(n, Nat.add(1n, k)), N.add_assoc(n, 1n, k)) : N.le(_, cap)
  h
def cons_zero(+k: Nat, +d: Nat, +t: Tree.Tree<U32>, +p: U32,
    sh: Shape.shape(d, Packed.as_bits(t)), hd: N.lt(d, 31n), lt: N.lt(U32.to_nat(p), L.pow2(d)),
    parts: Lane.Zero(W.window(Nat.mul(U32.to_nat(p), 4n), 4n, M.bytes_of(t))) & Zeros(t, U32.add(p, 1)),
    next: Zeros(t, U32.add(p, 1)) -> End.ZeroWords(k, t, U32.add(p, 1))) -> End.ZeroWords(1n+k, t, p):
  (h, rest) = parts
  (zero_word(d, t, p, sh, hd, lt, h), next(rest))

def one_fits(+p: U32, +cap: U32, lt: N.lt(U32.to_nat(p), U32.to_nat(cap))) ->
    N.le(Nat.add(U32.to_nat(p), 1n), U32.to_nat(cap)):
  +x = U32.to_nat(p)
  +s : {Nat.add(x, 1n) == 1n+x : Nat} =
    Equal.trans(Nat, Nat.add(x, 1n), 1n+Nat.add(x, 0n), 1n+x, N.add_succ(x, 0n),
      Equal.cong(Nat, Nat, y => 1n+y, Nat.add(x, 0n), x, N.add_zero(x)))
  %Equal.sym(Nat, Nat.add(x, 1n), 1n+x, s) : N.le(_, U32.to_nat(cap))
  N.succ_le_of_lt(x, U32.to_nat(cap), lt)

def zero_words(left: Nat, +d: Nat, +t: Tree.Tree<U32>, +p: U32, +limit: U32,
    sh: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)), +hd: N.lt(d, 31n),
    +cap: N.le(U32.to_nat(limit), L.pow2(d)), +count: N.le(Nat.add(U32.to_nat(p), left), U32.to_nat(limit)),
    z: Zeros(t, p)) -> End.ZeroWords(left, t, p):
  match left:
    case 0n: Unit{}
    case 1n+ +k:
      (a, b) = sh
      +n = U32.to_nat(p)
      +r = U32.to_nat(limit)
      +lt = Rel.current(n, k, r, Rel.bump(n, k, r, count))
      +e = B.exact(p, 1, limit, one_fits(p, limit, lt))
      cons_zero(k, d, t, p, a, hd, N.lt_of_lt_of_le(n, r, L.pow2(d), lt, cap), split_zero(t, p, e, z),
        rest => zero_words(k, d, t, U32.add(p, 1), limit, Shape.shape_copy(d, Packed.as_bits(t), b), hd, cap, fits_next(k, p, r, e, count), rest))
