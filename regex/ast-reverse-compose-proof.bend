import Base
import ./regex.bend as R
import ./ast-match-model.bend as D
import ./ast-height-proof.bend as Height
import ../bytes/append-proof.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N

def rev.go(xs: String, +ys: String, +acc: String) ->
    {String.reverse.go(xs ++ ys, acc) == String.reverse.go(ys, String.reverse.go(xs, acc)) : String}:
  match xs:
    case SNil{}:
      {==}
    case SCon{+c, +tail}:
      rev.go(tail, ys, SCon{c, acc})

def rev.tail(s: String, +x: String, +y: String) -> {String.reverse.go(s, x ++ y) == String.reverse.go(s, x) ++ y : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      rev.tail(t, SCon{c, x}, y)

def rev.append(+s: String, +t: String) -> {String.reverse(s ++ t) == String.reverse(t) ++ String.reverse(s) : String}:
  +r = String.reverse(s)
  %Equal.sym(String, String.reverse(s ++ t), String.reverse.go(t, r), rev.go(s, t, SNil{})) : {_ == String.reverse(t) ++ r : String}
  rev.tail(t, SNil{}, r)

def prior.append(s: String, +t: String, +prev: Maybe<&2, Char>) -> {D.prior(s ++ t, prev) == D.prior(t, D.prior(s, prev)) : Maybe<&2, Char>}:
  match s:
    case SNil{}:
      {==}
    case SCon{c, rest}:
      prior.append(rest, t, Some{c})

def Any(+n: R.Node, +s: String, +prev: Maybe<&2, Char>, +tail: String) -> Data:
  +Sigma<Nat, k => D.Accepts(k, n, s, prev, tail)>

def raise.left(+f: Nat, +k: Nat, +n: R.Node, +s: String, +prev: Maybe<&2, Char>, +tail: String,
    ok: D.Accepts(f, n, s, prev, tail)) -> D.Accepts(Nat.add(f, k), n, s, prev, tail):
  %Equal.sym(Nat, Nat.add(f, k), Nat.add(k, f), N.add_comm(f, k)) : D.Accepts(_, n, s, prev, tail)
  Height.grow(k, f, n, s, prev, tail, ok)

def cat(+a: R.Node, +b: R.Node, +x: String, +y: String, +prev: Maybe<&2, Char>, +tail: String,
    left: Any(a, x, prev, y ++ tail), right: Any(b, y, D.prior(x, prev), tail)) -> Any(R.NCat{a, b}, x ++ y, prev, tail):
  (+f, hx) = left
  (+k, hy) = right
  (1n+Nat.add(f, k), (x, (y, ({==}, (raise.left(f, k, a, x, prev, y ++ tail, hx), Height.grow(f, k, b, y, D.prior(x, prev), tail, hy))))))

def repeat.last(+f: Nat, +g: Bool, +a: R.Node, +s: String, +prev: Maybe<&2, Char>, +tail: String,
    ok: D.Accepts(f, a, s, prev, tail)) -> D.Accepts(1n+f, R.NPlus{g, a}, s, prev, tail):
  (s, (SNil{}, (Equal.sym(String, s ++ SNil{}, s, S.append_nil(s)), (ok, (False{}, {==})))))

def repeat.more(+f: Nat, +g: Bool, +a: R.Node, +x: String, +y: String, +prev: Maybe<&2, Char>, +tail: String,
    first: D.Accepts(f, a, x, prev, y ++ tail), rest: D.Accepts(f, R.NPlus{g, a}, y, D.prior(x, prev), tail)) ->
    D.Accepts(1n+f, R.NPlus{g, a}, x ++ y, prev, tail):
  (x, (y, ({==}, (first, (True{}, rest)))))

def repeat.snoc.last(+f: Nat, +k: Nat, +g: Bool, +a: R.Node, +s: String, +x: String, +prev: Maybe<&2, Char>, +tail: String,
    +h: String, +r: String, same: {s == h ++ r : String}, +stop: {r == SNil{} : String},
    first: D.Accepts(f, a, h, prev, r ++ (x ++ tail)), extra: D.Accepts(k, a, x, D.prior(s, prev), tail)) ->
    D.Accepts(1n+Nat.add(f, 1n+k), R.NPlus{g, a}, s ++ x, prev, tail):
  +prefix : {s == h : String} = (
    %S.append_nil(h) : {s == _ : String}
    %stop : {s == h ++ _ : String}
    same)
  %Equal.sym(String, s, h, prefix) : D.Accepts(1n+Nat.add(f, 1n+k), R.NPlus{g, a}, _ ++ x, prev, tail)
  repeat.more(Nat.add(f, 1n+k), g, a, h, x, prev, tail,
    raise.left(f, 1n+k, a, h, prev, x ++ tail, (%stop : D.Accepts(f, a, h, prev, _ ++ (x ++ tail)); first)),
    Height.grow(f, 1n+k, R.NPlus{g, a}, x, D.prior(h, prev), tail,
      repeat.last(k, g, a, x, D.prior(h, prev), tail, (%prefix : D.Accepts(k, a, x, D.prior(_, prev), tail); extra))))

def repeat.snoc.more(+f: Nat, +k: Nat, +g: Bool, +a: R.Node, +s: String, +x: String, +prev: Maybe<&2, Char>, +tail: String,
    +h: String, +r: String, +same: {s == h ++ r : String}, first: D.Accepts(f, a, h, prev, r ++ (x ++ tail)),
    extra: D.Accepts(k, a, x, D.prior(s, prev), tail),
    recur: D.Accepts(k, a, x, D.prior(r, D.prior(h, prev)), tail) -> D.Accepts(Nat.add(f, 1n+k), R.NPlus{g, a}, r ++ x, D.prior(h, prev), tail)) ->
    D.Accepts(1n+Nat.add(f, 1n+k), R.NPlus{g, a}, s ++ x, prev, tail):
  +before = D.prior(h, prev)
  more : D.Accepts(k, a, x, D.prior(r, before), tail) = (
    %prior.append(h, r, prev) : D.Accepts(k, a, x, _, tail)
    %same : D.Accepts(k, a, x, D.prior(_, prev), tail)
    extra)
  %Equal.sym(String, s, h ++ r, same) : D.Accepts(1n+Nat.add(f, 1n+k), R.NPlus{g, a}, _ ++ x, prev, tail)
  %Equal.sym(String, (h ++ r) ++ x, h ++ (r ++ x), S.append_assoc(h, r, x)) : D.Accepts(1n+Nat.add(f, 1n+k), R.NPlus{g, a}, _, prev, tail)
  repeat.more(Nat.add(f, 1n+k), g, a, h, r ++ x, prev, tail,
    raise.left(f, 1n+k, a, h, prev, (r ++ x) ++ tail, (
      %Equal.sym(String, (r ++ x) ++ tail, r ++ (x ++ tail), S.append_assoc(r, x, tail)) : D.Accepts(f, a, h, prev, _)
      first)), recur(more))

def repeat.snoc(f: Nat, +k: Nat, +g: Bool, +a: R.Node, +s: String, +x: String, +prev: Maybe<&2, Char>, +tail: String,
    used: D.Accepts(f, R.NPlus{g, a}, s, prev, x ++ tail), extra: D.Accepts(k, a, x, D.prior(s, prev), tail)) ->
    D.Accepts(Nat.add(f, 1n+k), R.NPlus{g, a}, s ++ x, prev, tail):
  match f:
    case 0n:
      Empty.absurd(D.Accepts(1n+k, R.NPlus{g, a}, s ++ x, prev, tail), used)
    case 1n+ +f:
      (+head, (+r, (eq, (first, (more, rest))))) = used
      match more:
        case False{}:
          repeat.snoc.last(f, k, g, a, s, x, prev, tail, head, r, eq, rest, first, extra)
        case True{}:
          repeat.snoc.more(f, k, g, a, s, x, prev, tail, head, r, eq, first, extra,
            new => repeat.snoc(f, k, g, a, r, x, D.prior(head, prev), tail, rest, new))
