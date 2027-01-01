import Base
import ./csv.bend as C
import ./field-certificate-proof.bend as Cert
import ./field-delimiter-proof.bend as D
import ./field-width-proof.bend as Width
import ./field-window-proof.bend as F
import ./quote-octets-proof.bend as Oct
import ./row-cut-proof.bend as Cut
import ./row-place-proof.bend as Place
import ./wire-field-proof.bend as W
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def decoded(q: Bool, +s: String) -> N.le(String.length(s), String.length(Cert.raw(q, s))):
  match q:
    case False{}: N.le_refl(String.length(s))
    case True{}: Width.decoded(s)

def proof(+q: Bool, +s: String, +pre: String, +post: String, +i: U32, +j: U32, +len: U32, +t: T.Tree<U32>, +lim: Nat,
    +hu: N.le(lim, L.pow2(32n)), +oct: Oct.Octets(s), +end: {U32.to_nat(j) == Nat.add(U32.to_nat(i), String.length(Cert.raw(q, s))) : Nat},
    got: Place.Place(len, t, lim, i, pre, Cert.raw(q, s) ++ post)) -> Cut.Witness(len, t, C.Span{i, j, Cert.escaped(q, s)}, s):
  (+pos, +total, text, +bound) = got
  +raw = Cert.raw(q, s)
  +n = String.length(raw)
  +p = String.length(pre)
  +in_len = Place.extent(pre, raw, post, len, total)
  +raw_len = N.le_trans(n, Nat.add(p, n), U32.to_nat(len), N.le_add_left(n, p), in_len)
  +out_len = N.le_trans(String.length(s), n, U32.to_nat(len), decoded(q, s), raw_len)
  +fits : N.le(U32.to_nat(j), U32.to_nat(len)) =
    (%Equal.sym(Nat, U32.to_nat(j), Nat.add(U32.to_nat(i), n), end) : N.le(_, U32.to_nat(len));
     %Equal.sym(Nat, U32.to_nat(i), p, pos) : N.le(Nat.add(_, n), U32.to_nat(len)); in_len)
  Cert.field(len, t, i, j, pre, s, post, q, lim, hu, Width.sub(n, U32.to_nat(len), lim, raw_len, bound),
    Width.sub(String.length(s), U32.to_nat(len), lim, out_len, bound), oct, pos, end, fits, text)

def direct(+q: Bool, +s: String, +pre: String, +post: String, +i: U32, +len: U32, +t: T.Tree<U32>, +lim: Nat,
    +hu: N.le(lim, L.pow2(32n)), +oct: Oct.Octets(s), +got: Place.Place(len, t, lim, i, pre, Cert.raw(q, s) ++ post)) ->
      Cut.Witness(len, t, C.Span{i, P.advance(String.length(Cert.raw(q, s)), i), Cert.escaped(q, s)}, s):
  (+pos, +total, +text, +bound) = got
  +raw = Cert.raw(q, s)
  proof(q, s, pre, post, i, P.advance(String.length(raw), i), len, t, lim, hu, oct,
    Place.field.end(i, len, pre, raw, post, lim, pos, total, bound, hu), (pos, total, text, bound))

def quote.end(+s: String, +i: U32) ->
    {D.cursor(True{}, s, i) == U32.add(P.advance(String.length(Cert.raw(True{}, s)), U32.add(i, 1)), 1) : U32}:
  +raw = Cert.raw(True{}, s)
  +a = U32.add(i, 1)
  +m = String.length(raw)
  %Equal.sym(Nat, String.length(raw ++ "\""), Nat.add(m, 1n), P.length_append(raw, "\"")) :
    {P.advance(_, a) == U32.add(P.advance(m, a), 1) : U32}
  P.advance_add(m, 1n, a)

def before.close(+i: U32, +len: U32, +pre: String, +raw: String, +post: String, +lim: Nat,
    +pos: {U32.to_nat(i) == String.length(pre) : Nat}, +total: {U32.to_nat(len) == String.length(pre ++ (raw ++ ("\"" ++ post))) : Nat},
    +bound: N.lt(Nat.add(U32.to_nat(len), 3n), lim), +hu: N.le(lim, L.pow2(32n))) ->
    {U32.sub(U32.add(P.advance(String.length(raw), i), 1), 1) == P.advance(String.length(raw), i) : U32}:
  +p = U32.to_nat(i)
  +r = String.length(raw)
  +closed = raw ++ "\""
  +q = P.advance(r, i)
  +qn = U32.to_nat(q)
  +j = P.advance(String.length(closed), i)
  +stop = U32.add(q, 1)
  +after : {j == stop : U32} = (%Equal.sym(Nat, String.length(closed), Nat.add(r, 1n), P.length_append(raw, "\"")) :
    {P.advance(_, i) == stop : U32}; P.advance_add(r, 1n, i))
  +stop_len = Place.field.end(i, len, pre, closed, post, lim, pos,
    (%Equal.sym(String, closed ++ post, raw ++ ("\"" ++ post), P.append_assoc(raw, "\"", post)) :
      {U32.to_nat(len) == String.length(pre ++ _) : Nat}; total), bound, hu)
  +eq_q = Place.field.end(i, len, pre, raw, "\"" ++ post, lim, pos, total, bound, hu)
  +stop_eq : {U32.to_nat(stop) == Nat.add(1n, qn) : Nat} =
    (%after : {U32.to_nat(_) == Nat.add(1n, qn) : Nat};
     %N.add_comm(qn, 1n) : {U32.to_nat(j) == _ : Nat};
     %Equal.sym(Nat, qn, Nat.add(p, r), eq_q) : {U32.to_nat(j) == Nat.add(_, 1n) : Nat};
     %N.add_assoc_sym(p, r, 1n) : {U32.to_nat(j) == _ : Nat};
     %P.length_append(raw, "\"") : {U32.to_nat(j) == Nat.add(p, _) : Nat};
     stop_len)
  L.u32_to_nat_inj(U32.sub(stop, 1), q, F.length(1, stop, qn, stop_eq))

def quote.body(+s: String, +pre: String, +post: String, +i: U32, +len: U32, +t: T.Tree<U32>, +lim: Nat,
    +hu: N.le(lim, L.pow2(32n)), +oct: Oct.Octets(s), +got: Place.Place(len, t, lim, U32.add(i, 1), pre ++ "\"", Cert.raw(True{}, s) ++ ("\"" ++ post))) ->
    Cut.Witness(len, t, D.span(D.at(True{}, s, i), D.cursor(True{}, s, i)), s):
  (+pos, +total, +text, +bound) = got
  +start = U32.add(i, 1)
  +raw = Cert.raw(True{}, s)
  +end = P.advance(String.length(raw), start)
  %Equal.sym(U32, D.cursor(True{}, s, i), U32.add(end, 1), quote.end(s, i)) :
    Cut.Witness(len, t, D.span(D.at(True{}, s, i), _), s)
  %Equal.sym(U32, U32.sub(U32.add(end, 1), 1), end, before.close(start, len, pre ++ "\"", raw, post, lim, pos, total, bound, hu)) :
    Cut.Witness(len, t, C.Span{start, _, Cert.escaped(True{}, s)}, s)
  direct(True{}, s, pre ++ "\"", "\"" ++ post, start, len, t, lim, hu, oct, (pos, total, text, bound))

def plain(+s: String, +pre: String, +post: String, +i: U32, +len: U32, +t: T.Tree<U32>, +lim: Nat,
    +hu: N.le(lim, L.pow2(32n)), +oct: Oct.Octets(s), got: Place.Place(len, t, lim, i, pre, s ++ post)) ->
    Cut.Witness(len, t, D.span(D.at(False{}, s, i), D.cursor(False{}, s, i)), s):
  match s:
    case SNil{}: direct(False{}, SNil{}, pre, post, i, len, t, lim, hu, oct, got)
    case SCon{_, _}: direct(False{}, s, pre, post, i, len, t, lim, hu, oct, got)

def field(q: Bool, +s: String, +pre: String, +post: String, +i: U32, +len: U32, +t: T.Tree<U32>, +lim: Nat,
    +hu: N.le(lim, L.pow2(32n)), +oct: Oct.Octets(s), got: Place.Place(len, t, lim, i, pre, W.text(q, s) ++ post)) ->
    Cut.Witness(len, t, D.span(D.at(q, s, i), D.cursor(q, s, i)), s):
  match q:
    case False{}: plain(s, pre, post, i, len, t, lim, hu, oct, got)
    case True{}:
      +raw = Cert.raw(True{}, s)
      quote.body(s, pre, post, i, len, t, lim, hu, oct,
        Place.move(i, len, t, pre, "\"", raw ++ ("\"" ++ post), lim, hu,
          Place.rewrite(len, t, lim, i, pre, W.text(True{}, s) ++ post, "\"" ++ (raw ++ ("\"" ++ post)),
            Equal.cong(String, String, x => SCon{Chr{34}, x}, (raw ++ "\"") ++ post, raw ++ ("\"" ++ post), P.append_assoc(raw, "\"", post)), got)))
