import Base
import ./regex.bend as R
import ./ast-match-model.bend as D
import ./literal-analysis-proof.bend as A
import ./literal-set-model-proof.bend as Set
import ./literal-candidate-proof.bend as Need
import ./literal-utf8-atom-proof.bend as Atom
import ./literal-utf8-width-proof.bend as Width
import ./utf8-input-proof.bend as Input
import ../encoding/utf8-spec.bend as Utf8
import ../bytes/append-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../bits/field-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def view(bytes: Bool, +s: String) -> String:
  match bytes:
    case False{}:
      s
    case True{}:
      Utf8.encode(s)

def Valid(bytes: Bool, +s: String) -> Data:
  match bytes:
    case False{}:
      Unit
    case True{}:
      Utf8.scalars(s)

def split.cons(+c: U32, +x: String, +y: String, head: Utf8.scalar(c), pair: +Sigma<Utf8.scalars(x), _ => Utf8.scalars(y)>) ->
    +Sigma<Utf8.scalars(SCon{Chr{c}, x}), _ => Utf8.scalars(y)>:
  (vx, vy) = pair
  ((head, vx), vy)

def split(x: String, +y: String, valid: Utf8.scalars(x ++ y)) -> +Sigma<Utf8.scalars(x), _ => Utf8.scalars(y)>:
  match x:
    case SNil{}:
      (Unit{}, valid)
    case SCon{Chr{+c}, +tail}:
      (head, rest) = valid
      split.cons(c, tail, y, head, split(tail, y, rest))

def valid.cat(bytes: Bool, +x: String, +y: String, valid: Valid(bytes, x ++ y)) -> +Sigma<Valid(bytes, x), _ => Valid(bytes, y)>:
  match bytes:
    case False{}:
      (Unit{}, Unit{})
    case True{}:
      split(x, y, valid)

def valid.left(+bytes: Bool, +x: String, +y: String, sides: +Sigma<Valid(bytes, x), _ => Valid(bytes, y)>) -> Valid(bytes, x):
  (left, _) = sides
  left

def valid.right(+bytes: Bool, +x: String, +y: String, sides: +Sigma<Valid(bytes, x), _ => Valid(bytes, y)>) -> Valid(bytes, y):
  (_, right) = sides
  right

def view.cat(bytes: Bool, +x: String, +y: String) -> {view(bytes, x ++ y) == view(bytes, x) ++ view(bytes, y) : String}:
  match bytes:
    case False{}:
      {==}
    case True{}:
      Input.encode.append(x, y)

def view.nil(bytes: Bool) -> {view(bytes, SNil{}) == SNil{} : String}:
  match bytes:
    case False{}:
      {==}
    case True{}:
      {==}

def empty.view(+bytes: Bool, +s: String, eq: {s == SNil{} : String}) -> {view(bytes, s) == SNil{} : String}:
  %Equal.sym(String, s, SNil{}, eq) : {view(bytes, _) == SNil{} : String}
  view.nil(bytes)

def cat.view(+bytes: Bool, +s: String, +x: String, +y: String, eq: {s == x ++ y : String}) ->
    {view(bytes, s) == view(bytes, x) ++ view(bytes, y) : String}:
  %Equal.sym(String, s, x ++ y, eq) : {view(bytes, _) == view(bytes, x) ++ view(bytes, y) : String}
  view.cat(bytes, x, y)

def atom.string(neg: Bool, +items: List<&2, R.Item>, +c: U32,
    held: {Bool.xor(neg, R.items.has(items, c)) == True{} : Bool}) -> A.Holds(R.lt.fin(R.lt.set(neg, False{}, items)), SCon{Chr{c}, SNil{}}):
  match neg:
    case True{}:
      A.finish(R.lt.none(1), SCon{Chr{c}, SNil{}}, A.none(1, SCon{Chr{c}, SNil{}}, {==}))
    case False{}:
      +m = R.lt.char(R.lt.small(R.set.pts(items, Nil{})))
      +s : String = SCon{Chr{c}, SNil{}}
      A.finish(R.lt.lit(m, 1), s, A.lit(m, 1, s, L.pow2(32n), {==}, W.pow2_lt(0n, 32n, {==}), {==}, Set.string(items, c, held)))

def atom.bytes(neg: Bool, +items: List<&2, R.Item>, +c: U32, scalar: Utf8.scalar(c),
    +held: {Bool.xor(neg, R.items.has(items, c)) == True{} : Bool}) -> A.Holds(R.lt.fin(R.lt.set(neg, True{}, items)), Atom.octets(c)):
  match neg:
    case True{}:
      A.finish(R.lt.none(4), Atom.octets(c), A.none(4, Atom.octets(c), Width.negative(c)))
    case False{}:
      (hi, _) = scalar
      +pts = R.lt.small(R.set.pts(items, Nil{}))
      +m = R.lt.byte(pts)
      +s = Atom.octets(c)
      +w = R.items.w(items, 1)
      A.finish(R.lt.lit(m, w), s, A.lit(m, w, s, L.pow2(32n), {==}, Width.room(c), Width.positive(items, c, held),
        Atom.bytes(pts, c, hi, Set.points(items, c, held))))

def atom(bytes: Bool, +neg: Bool, +items: List<&2, R.Item>, +c: U32, valid: Valid(bytes, SCon{Chr{c}, SNil{}}),
    held: {Bool.xor(neg, R.items.has(items, c)) == True{} : Bool}) ->
    A.Holds(R.lt.fin(R.lt.set(neg, bytes, items)), view(bytes, SCon{Chr{c}, SNil{}})):
  match bytes:
    case False{}:
      atom.string(neg, items, c, held)
    case True{}:
      (scalar, _) = valid
      atom.bytes(neg, items, c, scalar, held)

def set(+bytes: Bool, +neg: Bool, +items: List<&2, R.Item>, +s: String, valid: Valid(bytes, s),
    held: +Sigma<U32, c => +Sigma<{s == SCon{Chr{c}, SNil{}} : String}, _ =>
      {Bool.xor(neg, R.items.has(items, c)) == True{} : Bool}>>) -> A.Holds(R.lt.fin(R.lt.set(neg, bytes, items)), view(bytes, s)):
  (+c, (+eq, fits)) = held
  +ch : String = SCon{Chr{c}, SNil{}}
  %Equal.sym(String, s, ch, eq) : A.Holds(R.lt.fin(R.lt.set(neg, bytes, items)), view(bytes, _))
  atom(bytes, neg, items, c, (%eq : Valid(bytes, _); valid), fits)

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

def prove(fuel: Nat, +n: R.Node, +bytes: Bool, +s: String, +prior: Maybe<&2, Char>, +tail: String,
    +valid: Valid(bytes, s), ok: D.Accepts(fuel, n, s, prior, tail)) ->
    A.Holds(R.lt(n, bytes), view(bytes, s)):
  match fuel n:
    case 0n _:
      Empty.absurd(A.Holds(R.lt(n, bytes), view(bytes, s)), ok)
    case 1n+_ R.NEmpty{}:
      eq.none(view(bytes, s), empty.view(bytes, s, ok))
    case 1n+_ R.NAssert{_}:
      (empty, _) = ok
      eq.none(view(bytes, s), empty.view(bytes, s, empty))
    case 1n+_ R.NSet{neg, items}:
      set(bytes, neg, items, s, valid, ok)
    case 1n+ +f R.NCat{+a, +b}:
      (+x, (+y, (+eq, (hx, hy)))) = ok
      +sides = valid.cat(bytes, x, y, (%eq : Valid(bytes, _); valid))
      cat(R.lt(a, bytes), R.lt(b, bytes), view(bytes, s), view(bytes, x), view(bytes, y), cat.view(bytes, s, x, y, eq),
        prove(f, a, bytes, x, prior, y ++ tail, valid.left(bytes, x, y, sides), hx),
        prove(f, b, bytes, y, D.prior(x, prior), tail, valid.right(bytes, x, y, sides), hy))
    case 1n+ +f R.NAlt{+a, +b}:
      (+left, held) = ok
      +la = R.lt(a, bytes)
      +lb = R.lt(b, bytes)
      +v = view(bytes, s)
      alt(left, la, lb, v, choose(left, D.Accepts(f, a, s, prior, tail), D.Accepts(f, b, s, prior, tail), A.Holds(la, v), A.Holds(lb, v), held,
        h => prove(f, a, bytes, s, prior, tail, valid, h), h => prove(f, b, bytes, s, prior, tail, valid, h)))
    case 1n+ +f R.NGroup{_, +a}:
      prove(f, a, bytes, s, prior, tail, valid, ok)
    case 1n+ +f R.NQuest{_, +a}:
      (+take, held) = ok
      +la = R.lt(a, bytes)
      +v = view(bytes, s)
      quest(take, la, v, choose(take, D.Accepts(f, a, s, prior, tail), {s == SNil{} : String}, A.Holds(la, v), {v == SNil{} : String}, held,
        h => prove(f, a, bytes, s, prior, tail, valid, h), h => empty.view(bytes, s, h)))
    case 1n+ +f R.NPlus{+g, +a}:
      (+x, (+y, (+eq, (first, (+more, rest))))) = ok
      +sides = valid.cat(bytes, x, y, (%eq : Valid(bytes, _); valid))
      +la = R.lt(a, bytes)
      +from = D.prior(x, prior)
      +rx = view(bytes, x)
      +ry = view(bytes, y)
      plus(more, la, view(bytes, s), rx, ry, cat.view(bytes, s, x, y, eq), prove(f, a, bytes, x, prior, y ++ tail, valid.left(bytes, x, y, sides), first),
        choose(more, D.Accepts(f, R.NPlus{g, a}, y, from, tail), {y == SNil{} : String}, A.Holds(R.lt.plus(la), ry), {ry == SNil{} : String}, rest,
          h => prove(f, R.NPlus{g, a}, bytes, y, from, tail, valid.right(bytes, x, y, sides), h), h => empty.view(bytes, y, h)))

def need(+fuel: Nat, +n: R.Node, +bytes: Bool, +s: String, +prior: Maybe<&2, Char>, +tail: String,
    valid: Valid(bytes, s), ok: D.Accepts(fuel, n, s, prior, tail)) -> Need.Holds(R.need.of(n, bytes), view(bytes, s)):
  A.candidate(R.lt(n, bytes), view(bytes, s), prove(fuel, n, bytes, s, prior, tail, valid, ok))
