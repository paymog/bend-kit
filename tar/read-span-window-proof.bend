import Base
import ./archive-bounds-proof.bend as B
import ./header-proof.bend as H
import ./archive-copy-proof.bend as A
import ./archive-grow-proof.bend as G
import ./archive-window-bridge-proof.bend as Bridge
import ./window-proof.bend as W
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/reverse-proof.bend as R
import ../bytes/canonical-model.bend as M
import ../bytes/decimal-proof.bend as D
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/lane-proof.bend as Lane
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def text(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}: SNil{}
    case x <> t: SCon{Chr{x}, text(t)}

def uncons(s: String, +k: Nat, h: N.le(1n+k, String.length(s))) ->
    {M.take_s(1n+k, s) == SCon{Chr{Lane.head_byte(s)}, M.take_s(k, Lane.drop_s(1n, s))} : String}:
  match s:
    case SNil{}: Empty.absurd({SNil{} == SCon{Chr{0}, M.take_s(k, SNil{})} : String}, D.false_true(h))
    case SCon{Chr{_}, _}: {==}

def head_one(s: String) -> {Lane.head_byte(s) == Lane.head_byte(M.take_s(1n, s)) : U32}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{_}, _}: {==}

def split(+s: String, +n: Nat, +k: Nat, fit: N.le(1n+k, String.length(Lane.drop_s(n, s)))) ->
    {W.window(n, 1n+k, s) == SCon{Chr{Lane.head_byte(W.window(n, 1n, s))}, W.window(Nat.add(n, 1n), k, s)} : String}:
  +r = Lane.drop_s(n, s)
  %Equal.sym(String, Lane.drop_s(Nat.add(n, 1n), s), Lane.drop_s(1n, r), Pad.drop_add(n, 1n, s)) :
    {W.window(n, 1n+k, s) == SCon{Chr{Lane.head_byte(W.window(n, 1n, s))}, M.take_s(k, _)} : String}
  %head_one(r) : {W.window(n, 1n+k, s) == SCon{Chr{_}, M.take_s(k, Lane.drop_s(1n, r))} : String}
  uncons(r, k, fit)

def next(+p: Nat, +k: Nat, +n: Nat, cap: N.le(Nat.add(p, 1n+k), n)) -> N.le(Nat.add(Nat.add(p, 1n), k), n):
  %Equal.sym(Nat, Nat.add(Nat.add(p, 1n), k), Nat.add(p, Nat.add(1n, k)), N.add_assoc(p, 1n, k)) : N.le(_, n)
  cap

def drop_room(+p: Nat, +n: Nat, +s: String, fit: N.le(Nat.add(p, n), String.length(s))) -> N.le(n, String.length(Lane.drop_s(p, s))):
  %Equal.sym(Nat, String.length(Lane.drop_s(p, s)), Nat.sub(String.length(s), p), M.length_drop(p, s)) : N.le(n, _)
  %N.add_sub_cancel(n, p) : N.le(_, Nat.sub(String.length(s), p))
  N.sub_le_sub_right(Nat.add(n, p), String.length(s), (%N.add_comm(p, n) : N.le(_, String.length(s)); fit), p)

def span(xs: List<&2, U32>, +d: Nat, +t: Tree.Tree<U32>, +p: U32, +limit: U32,
    sh: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)), +hd: N.lt(d, 31n),
    +cap: N.le(U32.to_nat(limit), Nat.mul(L.pow2(d), 4n)), +fit: N.le(Nat.add(U32.to_nat(p), H.span.len(xs)), U32.to_nat(limit)),
    +size: {String.length(M.bytes_of(t)) == Nat.mul(L.pow2(d), 4n) : Nat},
    read: H.ReadSpan(xs, t, p)) -> {W.window(U32.to_nat(p), H.span.len(xs), M.bytes_of(t)) == text(xs) : String}:
  match xs sh read:
    case Nil{} _ _: {==}
    case +x <> +tail Tuple{a, b} Tuple{here, rest}:
      +q = U32.to_nat(p)
      +k = H.span.len(tail)
      +n = U32.to_nat(limit)
      +c = Nat.mul(L.pow2(d), 4n)
      +s = M.bytes_of(t)
      +q1 = U32.add(p, 1)
      +r = Nat.add(q, 1n)
      +ab = N.le_trans(Nat.add(q, 1n+k), n, c, fit, cap)
      +rc : N.le(r, n) = N.le_trans(r, Nat.add(r, k), n, N.le_add_right(r, k), next(q, k, n, fit))
      +en = B.exact(p, 1, limit, rc)
      +pos = N.lt_of_lt_of_le(q, Nat.add(q, 1n+k), c,
        (%Equal.sym(Nat, Nat.add(q, 1n+k), 1n+Nat.add(q, k), N.add_succ(q, k)) : N.lt(q, _);
         N.lt_of_le_of_lt(q, Nat.add(q, k), 1n+Nat.add(q, k), N.le_add_right(q, k), N.lt_succ_self(Nat.add(q, k)))), ab)
      +hd_s = W.byte(d, t, p, M.triple(d, t, a), hd, pos)
      +inside = drop_room(q, 1n+k, s,
        (%Equal.sym(Nat, String.length(s), c, size) : N.le(Nat.add(q, 1n+k), _); ab))
      +ek : N.le(Nat.add(U32.to_nat(q1), k), n) =
        (%Equal.sym(Nat, U32.to_nat(q1), r, en) : N.le(Nat.add(_, k), n); next(q, k, n, fit))
      %Equal.sym(String, W.window(q, 1n+k, s), SCon{Chr{Lane.head_byte(W.window(q, 1n, s))}, W.window(r, k, s)}, split(s, q, k, inside)) : {_ == text(xs) : String}
      %hd_s : {SCon{Chr{_}, W.window(r, k, s)} == text(xs) : String}
      %Equal.sym(U32, Packed.peek(t, p), x, here) : {SCon{Chr{_}, W.window(r, k, s)} == text(xs) : String}
      %en : {SCon{Chr{x}, W.window(_, k, s)} == text(xs) : String}
      Equal.cong(String, String, v => SCon{Chr{x}, v}, W.window(U32.to_nat(q1), k, s), text(tail),
        span(tail, d, t, q1, limit, Shape.shape_copy(d, Packed.as_bits(t), b), hd, cap, ek, size, rest))

def content(+xs: List<&2, U32>, +len: U32, +t: Tree.Tree<U32>, +p: U32, +limit: Nat,
    +canon: {G.Canon(len, t) == True{} : Bool}, +room: N.lt(Nat.add(U32.to_nat(len), 3n), limit),
    +hu: N.le(limit, L.pow2(32n)), +fit: N.le(Nat.add(U32.to_nat(p), H.span.len(xs)), U32.to_nat(len)),
    read: H.ReadSpan(xs, t, p)) -> {W.window(U32.to_nat(p), H.span.len(xs), A.content(len, t)) == text(xs) : String}:
  +d = Local.depth(Local.words(len))
  +n = H.span.len(xs)
  +start = U32.to_nat(p)
  %Equal.sym(String, W.window(start, n, A.content(len, t)), W.window(start, n, M.bytes_of(t)),
    Bridge.from_content(t, len, start, n, limit, G.shape(len, t, canon), room, hu, fit)) : {_ == text(xs) : String}
  span(xs, d, t, p, len, Shape.shape_copy(d, Packed.as_bits(t), G.shape(len, t, canon)), R.depth_of(len, limit, room, hu),
    R.cap_of(len, limit, room, hu), fit, M.len_bytes(d, t, G.shape(len, t, canon)), read)
