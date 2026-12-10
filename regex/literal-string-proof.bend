import Base
import ./regex.bend as R
import ./ast-match-model.bend as D
import ./literal-analysis-proof.bend as A
import ./literal-set-model-proof.bend as Set
import ./literal-candidate-proof.bend as Need
import ../bytes/append-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../bits/field-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def atom(neg: Bool, +items: List<&2, R.Item>, +c: U32,
    held: {Bool.xor(neg, R.items.has(items, c)) == True{} : Bool}) -> A.Holds(R.lt.fin(R.lt.set(neg, False{}, items)), SCon{Chr{c}, SNil{}}):
  match neg:
    case True{}:
      A.finish(R.lt.none(1), SCon{Chr{c}, SNil{}}, A.none(1, SCon{Chr{c}, SNil{}}, {==}))
    case False{}:
      +m = R.lt.char(R.lt.small(R.set.pts(items, Nil{})))
      +s : String = SCon{Chr{c}, SNil{}}
      A.finish(R.lt.lit(m, 1), s, A.lit(m, 1, s, L.pow2(32n), {==}, W.pow2_lt(0n, 32n, {==}), {==}, Set.string(items, c, held)))

def set(+neg: Bool, +items: List<&2, R.Item>, +s: String,
    held: +Sigma<U32, c => +Sigma<{s == SCon{Chr{c}, SNil{}} : String}, _ =>
      {Bool.xor(neg, R.items.has(items, c)) == True{} : Bool}>>) -> A.Holds(R.lt.fin(R.lt.set(neg, False{}, items)), s):
  (+c, (eq, fits)) = held
  %Equal.sym(String, s, SCon{Chr{c}, SNil{}}, eq) : A.Holds(R.lt.fin(R.lt.set(neg, False{}, items)), _)
  atom(neg, items, c, fits)

def cat(+a: R.Lt, +b: R.Lt, +s: String, +x: String, +y: String, eq: {s == x ++ y : String},
    hx: A.Holds(a, x), hy: A.Holds(b, y)) -> A.Holds(R.lt.fin(R.lt.cat(a, b)), s):
  %Equal.sym(String, s, x ++ y, eq) : A.Holds(R.lt.fin(R.lt.cat(a, b)), _)
  A.cat(a, b, x, y, hx, hy)

def alt(side: Bool, +a: R.Lt, +b: R.Lt, +s: String,
    cert: Bool.pick(Data, side, A.Holds(a, s), A.Holds(b, s))) -> A.Holds(R.lt.alt(a, b), s):
  match side:
    case True{}:
      A.alt(True{}, a, b, s, cert)
    case False{}:
      A.alt(False{}, a, b, s, cert)

def eq.none(+s: String, eq: {s == SNil{} : String}) -> A.Holds(R.lt.zero(), s):
  %Equal.sym(String, s, SNil{}, eq) : A.Holds(R.lt.zero(), _)
  A.zero()

def quest(take: Bool, +a: R.Lt, +s: String, held: Bool.pick(Data, take, A.Holds(a, s), {s == SNil{} : String})) -> A.Holds(R.lt.quest(a), s):
  match take:
    case True{}:
      A.quest.some(a, s, held)
    case False{}:
      %Equal.sym(String, s, SNil{}, held) : A.Holds(R.lt.quest(a), _)
      A.quest.none(a)

def plus(more: Bool, +a: R.Lt, +s: String, +x: String, +y: String, eq: {s == x ++ y : String},
    hx: A.Holds(a, x), hy: Bool.pick(Data, more, A.Holds(R.lt.plus(a), y), {y == SNil{} : String})) -> A.Holds(R.lt.plus(a), s):
  match more:
    case True{}:
      %Equal.sym(String, s, x ++ y, eq) : A.Holds(R.lt.plus(a), _)
      A.plus.more(a, x, y, hx, hy)
    case False{}:
      %Equal.sym(String, s, x ++ y, eq) : A.Holds(R.lt.plus(a), _)
      %Equal.sym(String, y, SNil{}, hy) : A.Holds(R.lt.plus(a), x ++ _)
      %Equal.sym(String, x ++ SNil{}, x, S.append_nil(x)) : A.Holds(R.lt.plus(a), _)
      A.plus.once(a, x, hx)

def choose(flag: Bool, -P: Data, -Q: Data, -X: Data, -Y: Data, src: Bool.pick(Data, flag, P, Q),
    left: P -> X, right: Q -> Y) -> Bool.pick(Data, flag, X, Y):
  match flag:
    case True{}:
      left(src)
    case False{}:
      right(src)

def prove(fuel: Nat, +n: R.Node, +s: String, +prior: Maybe<&2, Char>, +tail: String, ok: D.Accepts(fuel, n, s, prior, tail)) ->
    A.Holds(R.lt(n, False{}), s):
  match fuel n:
    case 0n _:
      Empty.absurd(A.Holds(R.lt(n, False{}), s), ok)
    case 1n+_ R.NEmpty{}:
      eq.none(s, ok)
    case 1n+_ R.NAssert{_}:
      (empty, _) = ok
      eq.none(s, empty)
    case 1n+_ R.NSet{neg, items}:
      set(neg, items, s, ok)
    case 1n+ +f R.NCat{+a, +b}:
      (+x, (+y, (eq, (hx, hy)))) = ok
      cat(R.lt(a, False{}), R.lt(b, False{}), s, x, y, eq, prove(f, a, x, prior, y ++ tail, hx), prove(f, b, y, D.prior(x, prior), tail, hy))
    case 1n+ +f R.NAlt{+a, +b}:
      (+left, held) = ok
      +la = R.lt(a, False{})
      +lb = R.lt(b, False{})
      alt(left, la, lb, s, choose(left, D.Accepts(f, a, s, prior, tail), D.Accepts(f, b, s, prior, tail), A.Holds(la, s), A.Holds(lb, s), held,
        h => prove(f, a, s, prior, tail, h), h => prove(f, b, s, prior, tail, h)))
    case 1n+ +f R.NGroup{_, +a}:
      prove(f, a, s, prior, tail, ok)
    case 1n+ +f R.NQuest{_, +a}:
      (+take, held) = ok
      +la = R.lt(a, False{})
      -empty = {s == SNil{} : String}
      quest(take, la, s, choose(take, D.Accepts(f, a, s, prior, tail), empty, A.Holds(la, s), empty, held,
        h => prove(f, a, s, prior, tail, h), h => h))
    case 1n+ +f R.NPlus{+g, +a}:
      (+x, (+y, (eq, (first, (+more, rest))))) = ok
      +la = R.lt(a, False{})
      -empty = {y == SNil{} : String}
      +from = D.prior(x, prior)
      plus(more, la, s, x, y, eq, prove(f, a, x, prior, y ++ tail, first),
        choose(more, D.Accepts(f, R.NPlus{g, a}, y, from, tail), empty, A.Holds(R.lt.plus(la), y), empty, rest,
          h => prove(f, R.NPlus{g, a}, y, from, tail, h), h => h))

def need(+fuel: Nat, +n: R.Node, +s: String, +prior: Maybe<&2, Char>, +tail: String, ok: D.Accepts(fuel, n, s, prior, tail)) ->
    Need.Holds(R.need.of(n, False{}), s):
  A.candidate(R.lt(n, False{}), s, prove(fuel, n, s, prior, tail, ok))
