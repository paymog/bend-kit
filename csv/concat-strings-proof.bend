import Base
import ./quote-pieces-proof.bend as Q
import ./roundtrip-model.bend as M
import ../bytes/bytes.bend as L
import ../bytes/buffer-contract.bend as Laws
import ../bytes/buffer-proof.bend as B
import ../bytes/append-proof.bend as P
import ../bytes/reverse-proof.bend as R
import ../bytes/hub-proof.bend as H
import ../bytes/hub-concat-proof.bend as C
import ../bytes/hub-concat-content-proof.bend as K
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as N

def image(xs: List<&2, String>) -> List<&2, C.Piece()>:
  match xs:
    case Nil{}: Nil{}
    case Con{+s, t}: (L.count(s, 0), P.from_string(s)) <> image(t)

def image.hub(+xs: List<&2, String>) -> {M.bytes.row(xs) == C.buffers(image(xs)) : List<&1, Bytes.Bytes>}:
  match xs:
    case Nil{}: {==}
    case Con{+s, +t}:
      %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Bytes.Bytes{L.count(s, 0), T.reify(U32, P.from_string(s))}, H.from_string.tree(s)) :
        {_ <> M.bytes.row(t) == Bytes.Bytes{L.count(s, 0), T.reify(U32, P.from_string(s))} <> C.buffers(image(t)) : List<&1, Bytes.Bytes>}
      Equal.cong(List<&1, Bytes.Bytes>, List<&1, Bytes.Bytes>, r => Bytes.Bytes{L.count(s, 0), T.reify(U32, P.from_string(s))} <> r,
        M.bytes.row(t), C.buffers(image(t)), image.hub(t))

def width(xs: List<&2, String>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{s, rest}: Nat.add(String.length(s), width(rest))

def OctetPieces(xs: List<&2, String>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+s, t}: +Sigma<{P.mask(s) == s : String}, _ => OctetPieces(t)>

def Good(+xs: List<&2, String>) -> Type:
  Laws.all_canonical(B.rl(image(xs))) & {Laws.total(B.rl(image(xs))) == width(xs) : Nat} & {Laws.cat(B.rl(image(xs))) == Q.forward(xs, SNil{}) : String}

def subbound(+a: Nat, +b: Nat, +n: Nat, h: N.le(a, b), bound: N.lt(Nat.add(b, 3n), n)) -> N.lt(Nat.add(a, 3n), n):
  N.lt_of_le_of_lt(Nat.add(a, 3n), Nat.add(b, 3n), n, N.add_le_add_right(a, b, 3n, h), bound)

def count(+s: String, +limit: Nat, fit: N.le(limit, Lemmas.pow2(32n)), bound: N.lt(Nat.add(String.length(s), 3n), limit)) -> {U32.to_nat(L.count(s, 0)) == String.length(s) : Nat}:
  +n = String.length(s)
  %N.add_zero(n) : {U32.to_nat(L.count(s, 0)) == _ : Nat}
  P.count_nat(s, 0, limit, fit, (%Equal.sym(Nat, Nat.add(n, 0n), n, N.add_zero(n)) : N.lt(_, limit); N.lt_of_le_of_lt(n, Nat.add(n, 3n), limit, N.le_add_right(n, 3n), bound)))

def good.head(+s: String, +xs: List<&2, String>, +limit: Nat, +fit: N.le(limit, Lemmas.pow2(32n)), +bound: N.lt(Nat.add(String.length(s), 3n), limit),
  oct: {P.mask(s) == s : String}, h: Good(xs)) -> Good(s <> xs):
  match h:
    case Tuple{canon, Tuple{size, text}}:
      +l = Laws.total(B.rl(image(xs)))
      +n = L.count(s, 0)
      +es = P.from_bridge(s)
      hs : {L.canonical(L.Bytes{n, T.reify(U32, P.from_string(s))}) == True{} : Bool} = (%es : {L.canonical(_) == True{} : Bool}; R.canonical_from_string(s, limit, bound, fit))
      rs : {L.to_string(L.Bytes{n, T.reify(U32, P.from_string(s))}) == s : String} =
        (%es : {L.to_string(_) == s : String}; Equal.trans(String, L.to_string(L.from_string(s)), P.mask(s), s, P.canonical_roundtrip(s, limit, bound, fit), oct))
      ((hs, canon),
        (%Equal.sym(Nat, U32.to_nat(n), String.length(s), count(s, limit, fit, bound)) : {Nat.add(_, l) == Nat.add(String.length(s), width(xs)) : Nat};
          Equal.cong(Nat, Nat, q => Nat.add(String.length(s), q), l, width(xs), size)),
        (%Equal.sym(String, L.to_string(L.Bytes{n, T.reify(U32, P.from_string(s))}), s, rs) : {_ ++ Laws.cat(B.rl(image(xs))) == s ++ Q.forward(xs, SNil{}) : String};
          Equal.cong(String, String, q => s ++ q, Laws.cat(B.rl(image(xs))), Q.forward(xs, SNil{}), text)))

def good(+xs: List<&2, String>, +limit: Nat, +fit: N.le(limit, Lemmas.pow2(32n)), +bound: N.lt(Nat.add(width(xs), 3n), limit), h: OctetPieces(xs)) -> Good(xs):
  match xs:
    case Nil{}: (Unit{}, {==}, {==})
    case Con{+s, +rest}:
      (head, others) = h
      +a = String.length(s)
      +b = width(rest)
      good.head(s, rest, limit, fit, subbound(a, Nat.add(a, b), limit, N.le_add_right(a, b), bound), head,
        good(rest, limit, fit, subbound(b, Nat.add(a, b), limit, N.le_add_left(b, a), bound), others))

def exact.map(-xs: List<&1, Bytes.Bytes>, -ys: List<&1, Bytes.Bytes>, +actual: String, +expected: String,
  source: {xs == ys : List<&1, Bytes.Bytes>}, text: {actual == expected : String},
  out: {Bytes.concat(ys) == Bytes.from_string(actual) : Bytes.Bytes}) -> {Bytes.concat(xs) == Bytes.from_string(expected) : Bytes.Bytes}:
  %Equal.sym(List<&1, Bytes.Bytes>, xs, ys, source) : {Bytes.concat(_) == Bytes.from_string(expected) : Bytes.Bytes}
  %text : {Bytes.concat(ys) == Bytes.from_string(_) : Bytes.Bytes}
  out

def exact.with(+xs: List<&2, String>, +limit: Nat, +fit: N.le(limit, Lemmas.pow2(32n)), +bound: N.lt(Nat.add(width(xs), 3n), limit), result: Good(xs)) ->
  {Bytes.concat(M.bytes.row(xs)) == Bytes.from_string(Q.forward(xs, SNil{})) : Bytes.Bytes}:
  match result:
    case Tuple{canonical, Tuple{size, text}}:
      exact.map(M.bytes.row(xs), C.buffers(image(xs)), Laws.cat(B.rl(image(xs))), Q.forward(xs, SNil{}),
        image.hub(xs), text, K.exact(image(xs), limit, canonical, (%Equal.sym(Nat, Laws.total(B.rl(image(xs))), width(xs), size) : N.lt(Nat.add(_, 3n), limit); bound), fit))

def exact(+xs: List<&2, String>, +limit: Nat, +fit: N.le(limit, Lemmas.pow2(32n)), +bound: N.lt(Nat.add(width(xs), 3n), limit), h: OctetPieces(xs)) ->
  {Bytes.concat(M.bytes.row(xs)) == Bytes.from_string(Q.forward(xs, SNil{})) : Bytes.Bytes}:
  exact.with(xs, limit, fit, bound, good(xs, limit, fit, bound, h))
