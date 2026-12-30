import Base
import ./csv.bend as C
import ./concat-strings-proof.bend as Count
import ./quote-pieces-proof.bend as Q
import ./render-pieces-proof.bend as Render
import ./roundtrip-model.bend as M
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as P
import ../bytes/buffer-contract.bend as Laws
import ../bytes/buffer-proof.bend as B
import ../bytes/hub-concat-proof.bend as H
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as T
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Inline runs copy to the same offsets as concat's boxed buffers.
def emit(+xs: List<&2, String>, dst: Array<U32>, +i: U32) ->
    {C.enc.emit(Q.pieces(xs), dst, i) == Bytes.concat.go(M.bytes.row(xs), dst, i) : Array<U32>}:
  match xs:
    case Nil{}: {==}
    case Con{+s, +rest}:
      +n = Local.count(s, 0)
      a = T.reify(U32, P.from_string(s))
      %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Bytes.Bytes{n, a}, Hub.from_string.tree(s)) :
        {C.enc.emit(C.enc.add(_, Q.pieces(rest)), dst, i) == Bytes.concat.go(_ <> M.bytes.row(rest), dst, i) : Array<U32>}
      emit(rest, Bytes.dst(Bytes.copy(n, a, dst, 0, i)), U32.add(i, n))

def total(+xs: List<&2, String>, +n: U32, +lim: Nat, +fit: N.le(lim, L.pow2(32n)),
    +bound: N.lt(Nat.add(Count.width(xs), 3n), lim), size: {U32.to_nat(n) == Count.width(xs) : Nat}, good: Count.Good(xs)) ->
    {Bytes.concat.total(M.bytes.row(xs), 0) == (M.bytes.row(xs), n) : List<&1, Bytes.Bytes> & U32}:
  (canon, +width, text) = good
  +ys = Count.image(xs)
  +m = Laws.total(B.rl(ys))
  +h : N.lt(m, lim) = (%Equal.sym(Nat, m, Count.width(xs), width) : N.lt(_, lim);
    N.lt_of_le_of_lt(Count.width(xs), Nat.add(Count.width(xs), 3n), lim, N.le_add_right(Count.width(xs), 3n), bound))
  +same = L.u32_to_nat_inj(B.tsum(ys, 0), n, Equal.trans(Nat, U32.to_nat(B.tsum(ys, 0)), m, U32.to_nat(n), B.tsum_nat(ys, 0, lim, fit, h),
    Equal.trans(Nat, m, Count.width(xs), U32.to_nat(n), width, Equal.sym(Nat, U32.to_nat(n), Count.width(xs), size))))
  %Equal.sym(List<&1, Bytes.Bytes>, M.bytes.row(xs), H.buffers(ys), Count.image.hub(xs)) :
    {Bytes.concat.total(_, 0) == (_, n) : List<&1, Bytes.Bytes> & U32}
  %same : {Bytes.concat.total(H.buffers(ys), 0) == (H.buffers(ys), _) : List<&1, Bytes.Bytes> & U32}
  H.total(ys, 0)

def prefix(+xs: List<&2, String>, +acc: List<&2, String>) -> N.le(Count.width(acc), Count.width(List.reverse.go(&2, String, xs, acc))):
  match xs:
    case Nil{}: N.le_refl(Count.width(acc))
    case Con{+x, +rest}:
      N.le_trans(Count.width(acc), Count.width(x <> acc), Count.width(List.reverse.go(&2, String, rest, x <> acc)),
        N.le_add_left(Count.width(acc), String.length(x)), prefix(rest, x <> acc))

# n measures the already reversed prefix. The final document bound covers each addition.
def join(+xs: List<&2, String>, +acc: List<&2, String>, +n: U32, +lim: Nat, +fit: N.le(lim, L.pow2(32n)),
    +bound: N.lt(Nat.add(Count.width(List.reverse.go(&2, String, xs, acc)), 3n), lim),
    size: {U32.to_nat(n) == Count.width(acc) : Nat}, good: Count.Good(List.reverse.go(&2, String, xs, acc))) ->
    {C.enc.join(Q.pieces(xs), Q.pieces(acc), n) == Bytes.concat(M.bytes.row(List.reverse.go(&2, String, xs, acc))) : Bytes.Bytes}:
  match xs:
    case Nil{}:
      %Equal.sym(List<&1, Bytes.Bytes> & U32, Bytes.concat.total(M.bytes.row(acc), 0), (M.bytes.row(acc), n), total(acc, n, lim, fit, bound, size, good)) :
        {C.enc.join(C.Stop{}, Q.pieces(acc), n) == Bytes.concat.of(_) : Bytes.Bytes}
      Equal.cong(Array<U32>, Bytes.Bytes, a => Bytes.Bytes{n, a}, C.enc.emit(Q.pieces(acc), Bytes.alloc(n), 0),
        Bytes.concat.go(M.bytes.row(acc), Bytes.alloc(n), 0), emit(acc, Bytes.alloc(n), 0))
    case Con{+s, +rest}:
      +l = Local.count(s, 0)
      +w = Count.width(s <> acc)
      +small = Count.subbound(w, Count.width(List.reverse.go(&2, String, rest, s <> acc)), lim, prefix(rest, s <> acc), bound)
      +head = Count.count(s, lim, fit, Count.subbound(String.length(s), w, lim, N.le_add_right(String.length(s), Count.width(acc)), small))
      +sum = Nat.add(U32.to_nat(l), U32.to_nat(n))
      +eq : {sum == w : Nat} = (%Equal.sym(Nat, U32.to_nat(l), String.length(s), head) : {Nat.add(_, U32.to_nat(n)) == w : Nat};
        Equal.cong(Nat, Nat, k => Nat.add(String.length(s), k), U32.to_nat(n), Count.width(acc), size))
      +room : N.lt(sum, L.pow2(32n)) = (%Equal.sym(Nat, sum, w, eq) : N.lt(_, L.pow2(32n));
        N.lt_of_lt_of_le(w, lim, L.pow2(32n), N.lt_of_le_of_lt(w, Nat.add(w, 3n), lim, N.le_add_right(w, 3n), small), fit))
      -out = Bytes.concat(M.bytes.row(List.reverse.go(&2, String, rest, s <> acc)))
      -b : Bytes.Bytes = Bytes.Bytes{l, T.reify(U32, P.from_string(s))}
      +e = Hub.from_string.tree(s)
      %Equal.sym(Bytes.Bytes, Bytes.from_string(s), b, e) : {C.enc.join(C.enc.add(_, Q.pieces(rest)), Q.pieces(acc), n) == out : Bytes.Bytes}
      %e : {C.enc.join(Q.pieces(rest), C.enc.add(_, Q.pieces(acc)), U32.add(l, n)) == out : Bytes.Bytes}
      join(rest, s <> acc, U32.add(l, n), lim, fit, bound, Equal.trans(Nat, U32.to_nat(U32.add(l, n)), sum, w, L.u32_add_nat(l, n, room), eq), good)

def render(+xs: List<&2, String>, +lim: Nat, +fit: N.le(lim, L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(Q.render(xs, SNil{})), 3n), lim), octets: Count.OctetPieces(xs)) ->
    {C.enc.join(Q.pieces(xs), C.Stop{}, 0) == Bytes.from_string(Q.render(xs, SNil{})) : Bytes.Bytes}:
  +rev = List.reverse(&2, String, xs)
  +front = Q.forward(rev, SNil{})
  +out = Q.render(xs, SNil{})
  +text = Q.rendering(xs, Nil{}, SNil{})
  +room : N.lt(Nat.add(Count.width(rev), 3n), lim) =
    (%Render.width(rev) : N.lt(Nat.add(_, 3n), lim); %Equal.sym(String, front, out, text) : N.lt(Nat.add(String.length(_), 3n), lim); bound)
  +hs = Render.reverse.octets(xs, Nil{}, octets, Unit{})
  %text : {C.enc.join(Q.pieces(xs), C.Stop{}, 0) == Bytes.from_string(_) : Bytes.Bytes}
  Equal.trans(Bytes.Bytes, C.enc.join(Q.pieces(xs), C.Stop{}, 0), Bytes.concat(M.bytes.row(rev)), Bytes.from_string(front),
    join(xs, Nil{}, 0, lim, fit, room, {==}, Count.good(rev, lim, fit, room, hs)), Count.exact(rev, lim, fit, room, hs))
