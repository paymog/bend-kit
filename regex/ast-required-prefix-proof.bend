import Base
import ./regex.bend as R
import ./ast-match-model.bend as D
import ./ast-height-proof.bend as Height
import ../bytes/append-proof.bend as S
import ../bytes/canonical-model.bend as B
import ../encoding/utf8-arithmetic-proof.bend as A

# The shipped reverse-prefix extractor preserves acceptance at the same start,
# exposing the suffix after the extracted prefix for assertion context.
def Found(m: Maybe<&2, R.Node>, +fuel: Nat, +whole: String, +prev: Maybe<&2, Char>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+n}:
      +Sigma<String, text => +Sigma<String, tail => +Sigma<{whole == text ++ tail : String}, _ => D.Accepts(fuel, n, text, prev, tail)>>>

def lift(m: Maybe<&2, R.Node>, +f: Nat, +whole: String, +prev: Maybe<&2, Char>, found: Found(m, f, whole, prev)) ->
    Found(m, 1n+f, whole, prev):
  match m:
    case None{}:
      Unit{}
    case Some{n}:
      (+s, (+t, (eq, ok))) = found
      (s, (t, (eq, Height.lift(f, n, s, prev, t, ok))))

def right(m: Maybe<&2, R.Node>, +a: R.Node, +l: Maybe<&2, R.Node>, +f: Nat, +x: String, +y: String, +prev: Maybe<&2, Char>, +tail: String,
    left: Found(l, f, x ++ (y ++ tail), prev), right: Found(m, f, y ++ tail, D.prior(x, prev)),
    ok: D.Accepts(f, a, x, prev, y ++ tail)) -> Found(R.required.join(m, l, a), 1n+f, (x ++ y) ++ tail, prev):
  match m:
    case None{}:
      %Equal.sym(String, (x ++ y) ++ tail, x ++ (y ++ tail), S.append_assoc(x, y, tail)) : Found(l, 1n+f, _, prev)
      lift(l, f, x ++ (y ++ tail), prev, left)
    case Some{r}:
      (+s, (+t, (+eq, accept))) = right
      combined : {(x ++ y) ++ tail == (x ++ s) ++ t : String} = (
        %Equal.sym(String, (x ++ y) ++ tail, x ++ (y ++ tail), S.append_assoc(x, y, tail)) : {_ == (x ++ s) ++ t : String}
        %Equal.sym(String, (x ++ s) ++ t, x ++ (s ++ t), S.append_assoc(x, s, t)) : {x ++ (y ++ tail) == _ : String}
        %eq : {x ++ (y ++ tail) == x ++ _ : String}
        {==})
      (x ++ s, (t, (combined, (x, (s, ({==}, ((%eq : D.Accepts(f, a, x, prev, _); ok), accept)))))))

def singleton(hit: Bool, +f: Nat, +lo: U32, +hi: U32, +s: String, +prev: Maybe<&2, Char>, +tail: String,
    gate: {U32.is_eq(lo, hi) && U32.is_lt(lo, 128) == hit : Bool}, ok: D.Accepts(1n+f, R.NSet{False{}, [R.Rng{lo, hi}]}, s, prev, tail)) ->
    Found(Bool.pick(Maybe<&2, R.Node>, hit, Some{R.lit(lo)}, None{}), 1n+f, s ++ tail, prev):
  match hit:
    case False{}:
      Unit{}
    case True{}:
      +same = A.eq.word(lo, hi, B.and_left(U32.is_eq(lo, hi), U32.is_lt(lo, 128), gate))
      (s, (tail, ({==}, (
        %Equal.sym(U32, lo, hi, same) : D.Accepts(1n+f, R.NSet{False{}, [R.Rng{lo, _}]}, s, prev, tail)
        ok))))

def set(neg: Bool, items: List<&2, R.Item>, +f: Nat, +s: String, +prev: Maybe<&2, Char>, +tail: String,
    ok: D.Accepts(1n+f, R.NSet{neg, items}, s, prev, tail)) -> Found(R.required.prefix(R.NSet{neg, items}), 1n+f, s ++ tail, prev):
  match neg items:
    case False{} Con{R.Rng{+lo, +hi}, Nil{}}:
      singleton(U32.is_eq(lo, hi) && U32.is_lt(lo, 128), f, lo, hi, s, prev, tail, {==}, ok)
    case False{} Con{R.Rng{_, _}, Con{_, _}}:
      Unit{}
    case False{} Con{R.Prop{_, _}, _}:
      Unit{}
    case False{} Con{R.Fold{_, _}, _}:
      Unit{}
    case False{} Nil{}:
      Unit{}
    case True{} _:
      Unit{}

def witness(+fuel: Nat, +n: R.Node, +s: String, +prev: Maybe<&2, Char>, +tail: String, ok: D.Accepts(fuel, n, s, prev, tail)) ->
    Found(R.required.prefix(n), fuel, s ++ tail, prev):
  match fuel:
    case 0n:
      Empty.absurd(Found(R.required.prefix(n), 0n, s ++ tail, prev), ok)
    case 1n+f:
      match n:
        case R.NSet{neg, items}:
          set(neg, items, f, s, prev, tail, ok)
        case R.NCat{+a, +b}:
          (+x, (+y, (eq, (+left, r)))) = ok
          %Equal.sym(String, s, x ++ y, eq) : Found(R.required.prefix(R.NCat{a, b}), 1n+f, _ ++ tail, prev)
          right(R.required.prefix(b), a, R.required.prefix(a), f, x, y, prev, tail, witness(f, a, x, prev, y ++ tail, left),
            witness(f, b, y, D.prior(x, prev), tail, r), left)
        case R.NPlus{_, +a}:
          (+x, (+y, (eq, (first, _)))) = ok
          +m = R.required.prefix(a)
          %Equal.sym(String, s, x ++ y, eq) : Found(m, 1n+f, _ ++ tail, prev)
          %Equal.sym(String, (x ++ y) ++ tail, x ++ (y ++ tail), S.append_assoc(x, y, tail)) : Found(m, 1n+f, _, prev)
          lift(m, f, x ++ (y ++ tail), prev, witness(f, a, x, prev, y ++ tail, first))
        case R.NGroup{_, +a}:
          lift(R.required.prefix(a), f, s ++ tail, prev, witness(f, a, s, prev, tail, ok))
        case R.NEmpty{}:
          Unit{}
        case R.NAssert{_}:
          Unit{}
        case R.NAlt{_, _}:
          Unit{}
        case R.NQuest{_, _}:
          Unit{}
