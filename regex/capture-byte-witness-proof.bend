import Base
import ./regex.bend as R
import ./pike-source-proof.bend as Origin
import ./pike-path-proof.bend as P
import ./literal-candidate-proof.bend as Need
import ./literal-bound-proof.bend as Bound
import ./byte-literal-route-proof.bend as Route
import ./byte-anchor-retreat-proof.bend as Retreat
import ./byte-anchor-witness-proof.bend as W
import ./byte-literal-proof.bend as Lit
import ./byte-literal-spelling-proof.bend as Spell
import ./utf8-aligned-proof.bend as Align
import ../bytes/append-proof.bend as Pack
import ../bytes/bytes.bend as Local
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/utf8-roundtrip-proof.bend as Model
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def distance(far: Maybe<&2, U32>, +pre: String, +skipped: String,
    base: {U32.to_nat(Spell.offset(pre ++ skipped)) == String.length(pre ++ skipped) : Nat},
    start: {U32.to_nat(Spell.offset(pre)) == String.length(pre) : Nat}, bound: Bound.Fits(far, String.length(skipped))) ->
    Retreat.Within(far, Spell.offset(pre ++ skipped), Spell.offset(pre)):
  match far:
    case None{}:
      Unit{}
    case Some{+f}:
      +p = String.length(pre)
      +q = String.length(skipped)
      +s = Spell.offset(pre)
      +b = Spell.offset(pre ++ skipped)
      +d = U32.to_nat(f)
      %Equal.sym(Nat, U32.to_nat(b), String.length(pre ++ skipped), base) : N.le(_, Nat.add(d, U32.to_nat(s)))
      %Equal.sym(Nat, U32.to_nat(s), p, start) : N.le(String.length(pre ++ skipped), Nat.add(d, _))
      %Equal.sym(Nat, String.length(pre ++ skipped), Nat.add(p, q), Pack.length_append(pre, skipped)) : N.le(_, Nat.add(d, p))
      %Equal.sym(Nat, Nat.add(p, q), Nat.add(q, p), N.add_comm(p, q)) : N.le(_, Nat.add(d, p))
      N.add_le_add_right(q, d, p, bound)

def packed.witness(+whole: String, +pre: String, +s: String, +ls: Need.Lits(), +limit: Nat,
    +top: N.le(limit, L.pow2(32n)), +cap: N.lt(Nat.add(String.length(Utf8.encode(whole)), 3n), limit), +valid: Utf8.scalars(whole),
    +split: {Utf8.encode(whole) == pre ++ s : String}, seen: Need.Hit(ls, s)) ->
    W.Witness<Pack.from_string(Utf8.encode(whole)), Local.count(Utf8.encode(whole), 0), Spell.offset(pre), ls>:
  (+i, (+h, (+rest, (at, spells)))) = seen
  +enc = Utf8.encode(whole)
  +fit : N.lt(Nat.add(String.length(pre ++ s), 3n), limit) = (%split : N.lt(Nat.add(String.length(_), 3n), limit); cap)
  +mask : {Pack.mask(pre ++ s) == pre ++ s : String} = (%split : {Pack.mask(_) == _ : String}; Model.mask(whole, valid))
  %Equal.sym(String, enc, pre ++ s, split) : W.Witness<Pack.from_string(_), Local.count(_, 0), Spell.offset(pre), ls>
  W.witness(Pack.from_string(pre ++ s), Local.count(pre ++ s, 0), Spell.offset(pre), ls, i, h, rest, at,
    Spell.packed(h <> rest, pre, s, limit, top, fit, mask, spells))

def located(+whole: String, +prefix: String, +s: String, +ls: Need.Lits(), +far: Maybe<&2, U32>, +limit: Nat,
    +top: N.le(limit, L.pow2(32n)), +cap: N.lt(Nat.add(String.length(Utf8.encode(whole)), 3n), limit), +valid: Utf8.scalars(whole),
    split: {whole == prefix ++ s : String}, cert: Need.Located(ls, far, Utf8.encode(s))) ->
    Route.Routed<whole, R.Need{ls, far}, Spell.offset(Utf8.encode(prefix))>:
  (+gap, (+r, (subst, (distance_bound, hit)))) = cert
  +p = Utf8.encode(prefix)
  +t = Utf8.encode(s)
  +enc = Utf8.encode(whole)
  +raw = p ++ gap
  +first = Spell.offset(p)
  +base = Spell.offset(raw)
  +es = Align.encode.split(whole, prefix, s, split)
  +formed : {enc == raw ++ r : String} = (
    %Equal.sym(String, enc, p ++ t, es) : {_ == raw ++ r : String}
    %Equal.sym(String, t, gap ++ r, subst) : {p ++ _ == raw ++ r : String}
    Equal.sym(String, raw ++ r, p ++ (gap ++ r), Pack.append_assoc(p, gap, r)))
  +payload = Spell.payload(enc, limit, cap)
  +first_nat = Spell.offset.nat(p, t, limit, top, (%es : N.lt(String.length(_), limit); payload))
  +base_nat = Spell.offset.nat(raw, r, limit, top, (%formed : N.lt(String.length(_), limit); payload))
  Retreat.safe(whole, ls, far, base, first, limit, top, cap, valid, distance(far, p, gap, base_nat, first_nat, distance_bound),
    packed.witness(whole, raw, r, ls, limit, top, cap, valid, formed, hit))

def Rooted(+whole: String, +ls: Need.Lits(), +far: Maybe<&2, U32>, +start: P.At,
    root: P.Root(Origin.Source{whole, 0, None{}}, start)) -> Data:
  P.At{_, _, _} = start
  (+pre, _) = root
  Route.Routed<whole, R.Need{ls, far}, Spell.offset(Utf8.encode(pre))>

def at(+whole: String, +ls: Need.Lits(), +far: Maybe<&2, U32>, +limit: Nat, +top: N.le(limit, L.pow2(32n)),
    cap: N.lt(Nat.add(String.length(Utf8.encode(whole)), 3n), limit), valid: Utf8.scalars(whole), start: P.At,
    root: P.Root(Origin.Source{whole, 0, None{}}, start), cert: Need.Located(ls, far, Utf8.encode(P.text(start)))) ->
    Rooted(whole, ls, far, start, root):
  P.At{_, _, +s} = start
  (+pre, (split, _)) = root
  located(whole, pre, s, ls, far, limit, top, cap, valid, split, cert)
