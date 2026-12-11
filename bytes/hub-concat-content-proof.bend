import Base
import ./bytes.bend as L
import ./LAWS.bend as Laws
import ./PROOF.bend as Proof
import ./buffer-proof.bend as B
import ./hub-proof.bend as H
import ./reverse-proof.bend as R
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as N
import ./hub-concat-proof.bend as C

def len.local(+ys: List<&2, C.Piece()>, +limit: Nat, h: N.lt(Laws.total(B.rl(ys)), limit), fits: N.le(limit, Lemmas.pow2(32n))) ->
  {Laws.blen(L.concat(B.rl(ys))) == Laws.total(B.rl(ys)) : Nat}:
  +n = B.tsum(ys, 0)
  %Equal.sym(List<&1, L.Bytes> & U32, L.concat.total(B.rl(ys), 0), (B.rl(ys), n), B.concat_total(ys, 0)) :
    {Laws.blen(L.concat.of(_)) == Laws.total(B.rl(ys)) : Nat}
  B.tsum_nat(ys, 0, limit, fits, h)

def local.repack(x: L.Bytes, h: {L.canonical(x) == True{} : Bool}, +limit: Nat,
  bound: N.lt(Nat.add(Laws.blen(x), 3n), limit), fits: N.le(limit, Lemmas.pow2(32n))) ->
  {L.from_string(L.to_string(x)) == x : L.Bytes}:
  L.Bytes{+n, a} = x
  R.reverse(n, a, h, limit, bound, fits)

def exact.content(x: L.Bytes, +len: Nat, +text: String, +limit: Nat, +bound: N.lt(Nat.add(len, 3n), limit),
  fits: N.le(limit, Lemmas.pow2(32n)), xlen: {Laws.blen(x) == len : Nat},
  h: {L.to_string(x) == text : String} & {L.canonical(x) == True{} : Bool}) -> {x == L.from_string(text) : L.Bytes}:
  (same, canon) = h
  lim : N.lt(Nat.add(Laws.blen(x), 3n), limit) =
    (%Equal.sym(Nat, Laws.blen(x), len, xlen) : N.lt(Nat.add(_, 3n), limit); bound)
  %same : {x == L.from_string(_) : L.Bytes}
  Equal.sym(L.Bytes, L.from_string(L.to_string(x)), x, local.repack(x, canon, limit, lim, fits))

def lift(-out: Bytes.Bytes, -loc: L.Bytes, +text: String, same: {out == H.to_hub(loc) : Bytes.Bytes},
  good: {loc == L.from_string(text) : L.Bytes}) -> {out == Bytes.from_string(text) : Bytes.Bytes}:
  %Equal.sym(Bytes.Bytes, out, H.to_hub(loc), same) : {_ == Bytes.from_string(text) : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(text), H.to_hub(L.from_string(text)), H.from_string.same(text)) : {H.to_hub(loc) == _ : Bytes.Bytes}
  Equal.cong(L.Bytes, Bytes.Bytes, v => H.to_hub(v), loc, L.from_string(text), good)

def exact(+ys: List<&2, C.Piece()>, +limit: Nat, good: Laws.all_canonical(B.rl(ys)), +bound: N.lt(Nat.add(Laws.total(B.rl(ys)), 3n), limit),
  +fits: N.le(limit, Lemmas.pow2(32n))) -> {Bytes.concat(C.buffers(ys)) == Bytes.from_string(Laws.cat(B.rl(ys))) : Bytes.Bytes}:
  +text = Laws.cat(B.rl(ys))
  lift(Bytes.concat(C.buffers(ys)), L.concat(B.rl(ys)), text, C.concat(ys),
    exact.content(L.concat(B.rl(ys)), Laws.total(B.rl(ys)), text, limit, bound, fits,
      len.local(ys, limit, N.lt_of_le_of_lt(Laws.total(B.rl(ys)), Nat.add(Laws.total(B.rl(ys)), 3n), limit, N.le_add_right(Laws.total(B.rl(ys)), 3n), bound), fits),
      B.concat_tree(ys, limit, good, bound, fits)))
