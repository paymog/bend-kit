import Base
import ./overwrite-window-proof.bend as Over
import ./pax-record-write-proof.bend as Record
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Bytes
import ../bytes/canonical-model.bend as M
import ../bytes/copy-model.bend as Copy
import ../bytes/lane-proof.bend as Lane
import ../bytes/ops-proof.bend as Ops
import ../bytes/reverse-proof.bend as R
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Canon(+n: U32, +t: Tree.Tree<U32>) -> Data:
  {Bytes.canonical(Bytes.Bytes{n, Tree.reify(U32, t)}) == True{} : Bool}

def zero(+n: U32, +t: Tree.Tree<U32>, +lim: Nat, +room: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +hu: N.le(lim, L.pow2(32n)), +c: Canon(n, t)) ->
    Lane.Zero(Lane.drop_s(U32.to_nat(n), M.bytes_of(t))):
  +d = Bytes.depth(Bytes.words(n))
  +ck = M.and_right(U32.is_le(n, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t), n), c)
  M.canon_zero(d, t, n, U32.is_lt(n, M.half_u(d)), {==}, M.triple(d, t, R.shape_of_canon(d, t, n, ck)), R.depth_of(n, lim, room, hu), ck)

def copied(+n: U32, +t: Tree.Tree<U32>, +r: Tree.Tree<U32>, +offset: U32, +body: String, +lim: Nat,
    +room: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +cap: N.le(U32.to_nat(offset), String.length(M.bytes_of(t))), +fit: N.le(Nat.add(U32.to_nat(offset), String.length(body)), U32.to_nat(n)),
    sh: Shape.shape(Bytes.depth(Bytes.words(n)), Packed.as_bits(r)), len: {M.bytes_of(r) == Copy.over(M.bytes_of(t), U32.to_nat(offset), body) : String},
    c: Canon(n, t)) -> Canon(n, r):
  +m = U32.to_nat(n)
  +b = M.bytes_of(t)
  +x = M.bytes_of(r)
  +p = U32.to_nat(offset)
  z : Lane.Zero(Lane.drop_s(m, x)) =
    (%Equal.sym(String, x, Copy.over(b, p, body), len) : Lane.Zero(Lane.drop_s(m, _));
     Ops.zero_rw(Lane.drop_s(m, Copy.over(b, p, body)), Lane.drop_s(m, b), Over.tail_at(b, p, body, m, cap, fit), zero(n, t, lim, room, hu, c)))
  R.canonical_tree(n, r, lim, room, hu, sh, z)

def copy_layout(+nl: U32, +s: Tree.Tree<U32>, +rl: U32, +t: Tree.Tree<U32>, +p: U32,
    +d: Nat, +lim: Nat, sh: Shape.shape(d, Packed.as_bits(s)), th: Shape.shape(Bytes.depth(Bytes.words(rl)), Packed.as_bits(t)),
    +hl: N.lt(Nat.add(U32.to_nat(rl), 3n), lim), +hu: N.le(lim, L.pow2(32n)), +sd: N.lt(d, 31n),
    +src: N.le(U32.to_nat(nl), Nat.mul(L.pow2(d), 4n)), +fit: N.le(Nat.add(U32.to_nat(p), U32.to_nat(nl)), U32.to_nat(rl))) ->
    {M.bytes_of(Packed.copy(nl, s, t, 0, p)) == Copy.over(M.bytes_of(t), U32.to_nat(p), M.take_s(U32.to_nat(nl), M.bytes_of(s))) : String}:
  +dd = Bytes.depth(Bytes.words(rl))
  +p2 = Nat.add(U32.to_nat(p), U32.to_nat(nl))
  +d2 = Nat.mul(L.pow2(dd), 4n)
  +rl_n = U32.to_nat(rl)
  +nl_n = U32.to_nat(nl)
  +all = N.lt_of_le_of_lt(rl_n, Nat.add(rl_n, 3n), lim, N.le_add_right(rl_n, 3n), hl)
  Copy.copy_model(nl, d, dd, s, t, 0, p, sh, th, sd, R.depth_of(rl, lim, hl, hu), src,
    N.le_trans(p2, rl_n, d2, fit, R.cap_of(rl, lim, hl, hu)), lim, hu,
    N.lt_of_le_of_lt(nl_n, p2, lim, N.le_add_left(nl_n, U32.to_nat(p)), N.lt_of_le_of_lt(p2, rl_n, lim, fit, all)),
    N.lt_of_le_of_lt(p2, rl_n, lim, fit, all))

def shape(+n: U32, +t: Tree.Tree<U32>, +c: Canon(n, t)) -> Shape.shape(Bytes.depth(Bytes.words(n)), Packed.as_bits(t)):
  +d = Bytes.depth(Bytes.words(n))
  R.shape_of_canon(d, t, n, M.and_right(U32.is_le(n, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t), n), c))

def record(+nl: U32, +s: Tree.Tree<U32>, +rl: U32, +d: U32, +lim: Nat,
    +hn: N.lt(Nat.add(U32.to_nat(nl), 3n), lim), +hr: N.lt(Nat.add(U32.to_nat(rl), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +fit: N.le(Nat.add(U32.to_nat(U32.add(d, 6)), U32.to_nat(nl)), U32.to_nat(rl)),
    +name: Canon(nl, s), +shell: Canon(rl, Record.shell(rl, d))) ->
    Canon(rl, Record.tree(nl, rl, d, s)) &
    {M.bytes_of(Record.tree(nl, rl, d, s)) == Copy.over(M.bytes_of(Record.shell(rl, d)), U32.to_nat(U32.add(d, 6)), M.take_s(U32.to_nat(nl), M.bytes_of(s))) : String}:
  +p = U32.add(d, 6)
  +a = Record.shell(rl, d)
  +t = Record.tree(nl, rl, d, s)
  +ds = Bytes.depth(Bytes.words(nl))
  +dt = Bytes.depth(Bytes.words(rl))
  +cap_s = R.cap_of(nl, lim, hn, hu)
  +cap_t = R.cap_of(rl, lim, hr, hu)
  +ss = M.bytes_of(s)
  +tt = M.bytes_of(a)
  +body = M.take_s(U32.to_nat(nl), ss)
  +len_b : {String.length(body) == U32.to_nat(nl) : Nat} =
    M.length_take(U32.to_nat(nl), ss,
      (%Equal.sym(Nat, String.length(ss), Nat.mul(L.pow2(ds), 4n), M.len_bytes(ds, s, shape(nl, s, name))) : N.le(U32.to_nat(nl), _); cap_s))
  +eq = copy_layout(nl, s, rl, a, p, ds, lim, shape(nl, s, name), shape(rl, a, shell), hr, hu, R.depth_of(nl, lim, hn, hu), cap_s, fit)
  +front : N.le(U32.to_nat(p), String.length(tt)) =
    (%Equal.sym(Nat, String.length(tt), Nat.mul(L.pow2(dt), 4n), M.len_bytes(dt, a, shape(rl, a, shell))) : N.le(U32.to_nat(p), _);
     N.le_trans(U32.to_nat(p), U32.to_nat(rl), Nat.mul(L.pow2(dt), 4n),
       N.le_trans(U32.to_nat(p), Nat.add(U32.to_nat(p), U32.to_nat(nl)), U32.to_nat(rl), N.le_add_right(U32.to_nat(p), U32.to_nat(nl)), fit), cap_t))
  (copied(rl, a, t, p, body, lim, hr, hu, front,
    (%Equal.sym(Nat, String.length(body), U32.to_nat(nl), len_b) : N.le(Nat.add(U32.to_nat(p), _), U32.to_nat(rl)); fit),
    Packed.copy_shape(dt, nl, s, a, 0, p, shape(rl, a, shell)), eq, shell), eq)
