import Base
import ./regex.bend as R
import ./literal-set-model-proof.bend as Set
import ./literal-spell-proof.bend as Spell
import ./literal-bound-proof.bend as Bound
import ./literal-candidate-proof.bend as Need
import ../bytes/append-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Holds(v: R.Lt, +s: String) -> Data:
  R.Lt{+ex, +pre, +max, +cand} = v
  +Sigma<Set.Exact(ex, s), _ => +Sigma<Spell.Starts(pre, s), _ =>
    +Sigma<Bound.Fits(max, String.length(s)), _ => Need.Holds(cand, s)>>>

def candidate(v: R.Lt, +s: String, cert: Holds(v, s)) -> Need.Holds(R.lt.cand(v), s):
  R.Lt{_, _, _, _} = v
  (_, (_, (_, h))) = cert
  h

def zero() -> Holds(R.lt.zero(), SNil{}):
  (({==}, {==}), ({==}, ({==}, Unit{})))

def none(+w: U32, +s: String, fit: Bound.Fits(Some{w}, String.length(s))) -> Holds(R.lt.none(w), s):
  (Unit{}, ({==}, (fit, Unit{})))

def size.equal(+n: Nat, +z: Nat, +k: U32, size: {n == z : Nat}, word: {U32.to_nat(k) == n : Nat}) ->
    Bound.Fits(Some{k}, z):
  %size : N.le(_, U32.to_nat(k))
  %Equal.sym(Nat, U32.to_nat(k), n, word) : N.le(n, _)
  N.le_refl(n)

def size.word(+n: Nat, +limit: Nat, hi: {limit == L.pow2(32n) : Nat}, room: N.lt(n, limit)) ->
    {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  L.u32_to_from_nat(n, (%hi : N.lt(n, _); room))

def lit.size(+l: Spell.Literal(), +s: String, +limit: Nat, eq: {limit == L.pow2(32n) : Nat},
    room: N.lt(String.length(s), limit), +size: {Spell.len(l) == String.length(s) : Nat}) ->
    Bound.Fits(Some{U32.from_nat(Spell.len(l))}, String.length(s)):
  +n = Spell.len(l)
  +z = String.length(s)
  +lroom : N.lt(n, limit) = (%Equal.sym(Nat, n, z, size) : N.lt(_, limit); room)
  size.equal(n, z, U32.from_nat(n), size, size.word(n, limit, eq, lroom))

def lit(m: Maybe<&2, Spell.Literal()>, +w: U32, +s: String, +limit: Nat, top: {limit == L.pow2(32n) : Nat},
    room: N.lt(String.length(s), limit), fit: Bound.Fits(Some{w}, String.length(s)), exact: Set.Exact(m, s)) -> Holds(R.lt.lit(m, w), s):
  match m:
    case None{}:
      none(w, s, fit)
    case Some{+l}:
      (+head, +size) = exact
      ((head, size), (head, (lit.size(l, s, limit, top, room, size), Unit{})))

def finish(v: R.Lt, +s: String, proof: Holds(v, s)) -> Holds(R.lt.fin(v), s):
  R.Lt{_, +prefix, _, +need} = v
  (exact, (+pre, (fit, cand))) = proof
  (exact, (pre, (fit, Need.best(need, R.need.pre(prefix), s, cand, Need.pre(prefix, s, pre)))))

def cat(a: R.Lt, b: R.Lt, +s: String, +t: String, x: Holds(a, s), y: Holds(b, t)) -> Holds(R.lt.fin(R.lt.cat(a, b)), s ++ t):
  R.Lt{+ea, +pa, +ma, +ha} = a
  R.Lt{+eb, +pb, +mb, +hb} = b
  (+ex, (+px, (+mx, nx))) = x
  (+ey, (+py, (my, ny))) = y
  +len = String.length(s ++ t)
  +sum = Nat.add(String.length(s), String.length(t))
  capacity : Bound.Fits(R.mx.add(ma, mb), len) = (
    %Equal.sym(Nat, len, sum, S.length_append(s, t)) : Bound.Fits(R.mx.add(ma, mb), _)
    Bound.add(ma, mb, String.length(s), String.length(t), mx, my))
  finish(R.lt.cat(R.Lt{ea, pa, ma, ha}, R.Lt{eb, pb, mb, hb}), s ++ t,
    (Spell.exact.cat(ea, eb, s, t, ex, ey), (Spell.pre.cat(ea, pa, pb, s, t, ex, px, py), (capacity,
      Need.best(ha, R.need.shift(hb, ma), s ++ t, Need.keep(ha, s, t, nx), Need.shift(hb, ma, s, t, mx, ny))))))

def alt(side: Bool, a: R.Lt, b: R.Lt, +s: String, held: Holds(Bool.pick(R.Lt, side, a, b), s)) -> Holds(R.lt.alt(a, b), s):
  match side a b:
    case True{} R.Lt{_, _, +ma, +ha} R.Lt{_, _, +mb, +hb}:
      (_, (_, (fit, cand))) = held
      (Unit{}, ({==}, (Bound.max(True{}, ma, mb, String.length(s), fit), Need.alt(True{}, ha, hb, s, cand))))
    case False{} R.Lt{_, _, +ma, +ha} R.Lt{_, _, +mb, +hb}:
      (_, (_, (fit, cand))) = held
      (Unit{}, ({==}, (Bound.max(False{}, ma, mb, String.length(s), fit), Need.alt(False{}, ha, hb, s, cand))))

def plus.once(a: R.Lt, +s: String, first: Holds(a, s)) -> Holds(R.lt.plus(a), s):
  R.Lt{+e, _, +m, _} = a
  (exact, (head, (size, cand))) = first
  (Spell.exact.zero(e, s, exact), (head, (Bound.plus.once(m, String.length(s), size), cand)))

def plus.more(a: R.Lt, +s: String, +t: String, first: Holds(a, s), rest: Holds(R.lt.plus(a), t)) -> Holds(R.lt.plus(a), s ++ t):
  R.Lt{+e, +p, +m, +c} = a
  (exact, (head, (size, cand))) = first
  (et, (_, (len, _))) = rest
  +sum = Nat.add(String.length(s), String.length(t))
  +fits = Bound.plus.join(m, String.length(s), String.length(t), Bound.plus.once(m, String.length(s), size), len)
  (Spell.exact.zero.cat(e, s, t, exact, et), (Spell.starts.extend(p, s, t, head), ((
    %Equal.sym(Nat, String.length(s ++ t), sum, S.length_append(s, t)) : Bound.Fits(R.lt.pmax(m), _)
    fits), Need.keep(c, s, t, cand))))

def quest.none(a: R.Lt) -> Holds(R.lt.quest(a), SNil{}):
  R.Lt{+e, _, +m, _} = a
  (Spell.exact.empty(e), ({==}, (Bound.zero(m), Unit{})))

def quest.some(a: R.Lt, +s: String, proof: Holds(a, s)) -> Holds(R.lt.quest(a), s):
  R.Lt{+e, _, _, _} = a
  (exact, (_, (fit, _))) = proof
  (Spell.exact.zero(e, s, exact), ({==}, (fit, Unit{})))
