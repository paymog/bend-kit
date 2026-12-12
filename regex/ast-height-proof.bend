import Base
import ./regex.bend as R
import ./ast-match-model.bend as D

# Removing an enclosing node leaves one extra level of derivation fuel.
def lift(f: Nat, n: R.Node, +s: String, +prev: Maybe<&2, Char>, +tail: String,
    ok: D.Accepts(f, n, s, prev, tail)) -> D.Accepts(1n+f, n, s, prev, tail):
  match f:
    case 0n:
      Empty.absurd(D.Accepts(1n, n, s, prev, tail), ok)
    case 1n+ +k:
      match n:
        case R.NEmpty{}:
          ok
        case R.NSet{_, _}:
          ok
        case R.NAssert{_}:
          ok
        case R.NCat{a, b}:
          (+x, (+y, (eq, (left, right)))) = ok
          (x, (y, (eq, (lift(k, a, x, prev, y ++ tail, left), lift(k, b, y, D.prior(x, prev), tail, right)))))
        case R.NAlt{a, b}:
          (left, pick) = ok
          match left:
            case True{}:
              (True{}, lift(k, a, s, prev, tail, pick))
            case False{}:
              (False{}, lift(k, b, s, prev, tail, pick))
        case R.NPlus{+g, +a}:
          (+x, (+y, (eq, (first, (more, pick))))) = ok
          match more:
            case False{}:
              (x, (y, (eq, (lift(k, a, x, prev, y ++ tail, first), (False{}, pick)))))
            case True{}:
              (x, (y, (eq, (lift(k, a, x, prev, y ++ tail, first), (True{}, lift(k, R.NPlus{g, a}, y, D.prior(x, prev), tail, pick))))))
        case R.NQuest{_, a}:
          (take, pick) = ok
          match take:
            case False{}:
              (False{}, pick)
            case True{}:
              (True{}, lift(k, a, s, prev, tail, pick))
        case R.NGroup{_, a}:
          lift(k, a, s, prev, tail, ok)

def grow(extra: Nat, +f: Nat, +n: R.Node, +s: String, +prev: Maybe<&2, Char>, +tail: String,
    ok: D.Accepts(f, n, s, prev, tail)) -> D.Accepts(Nat.add(extra, f), n, s, prev, tail):
  match extra:
    case 0n:
      ok
    case 1n+ +k:
      lift(Nat.add(k, f), n, s, prev, tail, grow(k, f, n, s, prev, tail, ok))
