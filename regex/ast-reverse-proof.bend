import Base
import ./regex.bend as R
import ./ast-match-model.bend as D
import ./ast-reverse-compose-proof.bend as C
import ./ast-required-end-proof.bend as End
import ../bytes/append-proof.bend as S
import ../bytes/canonical-model.bend as B
import bend-mathlib@0.8.0.0/bool.bend as BoolProof

def split(+s: String, +x: String, +y: String, eq: {s == x ++ y : String}) -> {String.reverse(s) == String.reverse(y) ++ String.reverse(x) : String}:
  %Equal.sym(String, s, x ++ y, eq) : {String.reverse(_) == String.reverse(y) ++ String.reverse(x) : String}
  C.rev.append(x, y)

def empty(+s: String, eq: {s == SNil{} : String}) -> {String.reverse(s) == SNil{} : String}:
  %Equal.sym(String, s, SNil{}, eq) : {String.reverse(_) == SNil{} : String}
  {==}

def atom(+s: String, +neg: Bool, +items: List<&2, R.Item>, +prev: Maybe<&2, Char>, +tail: String,
    cert: D.Accepts(1n, R.NSet{neg, items}, s, prev, tail)) -> C.Any(R.NSet{neg, items}, String.reverse(s), prev, tail):
  (+c, (eq, ok)) = cert
  +one : String = SCon{Chr{c}, SNil{}}
  (1n, (c, (Equal.cong(String, String, String.reverse, s, one, eq), ok)))

def alt.left(+a: R.Node, +b: R.Node, +s: String, +prev: Maybe<&2, Char>, +tail: String, cert: C.Any(a, s, prev, tail)) ->
    C.Any(R.NAlt{a, b}, s, prev, tail):
  (+f, ok) = cert
  (1n+f, (True{}, ok))

def alt.right(+a: R.Node, +b: R.Node, +s: String, +prev: Maybe<&2, Char>, +tail: String, cert: C.Any(b, s, prev, tail)) ->
    C.Any(R.NAlt{a, b}, s, prev, tail):
  (+f, ok) = cert
  (1n+f, (False{}, ok))

def quest.some(+g: Bool, +a: R.Node, +s: String, +prev: Maybe<&2, Char>, +tail: String, cert: C.Any(a, s, prev, tail)) ->
    C.Any(R.NQuest{g, a}, s, prev, tail):
  (+f, ok) = cert
  (1n+f, (True{}, ok))

def plus.one(+g: Bool, +a: R.Node, +s: String, +prev: Maybe<&2, Char>, +tail: String, cert: C.Any(a, s, prev, tail)) ->
    C.Any(R.NPlus{g, a}, s, prev, tail):
  (+f, ok) = cert
  (1n+f, C.repeat.last(f, g, a, s, prev, tail, ok))

def plus.snoc(+g: Bool, +a: R.Node, +s: String, +x: String, +prev: Maybe<&2, Char>, +tail: String,
    front: C.Any(R.NPlus{g, a}, s, prev, x ++ tail), last: C.Any(a, x, D.prior(s, prev), tail)) -> C.Any(R.NPlus{g, a}, s ++ x, prev, tail):
  (+f, hs) = front
  (+k, hx) = last
  (Nat.add(f, 1n+k), C.repeat.snoc(f, k, g, a, s, x, prev, tail, hs, hx))

def accept(fuel: Nat, +n: R.Node, +s: String, +prev: Maybe<&2, Char>, +tail: String, +before: Maybe<&2, Char>, +after: String,
    +plain: {R.reverse.ok(n) == True{} : Bool}, proof: D.Accepts(fuel, n, s, prev, tail)) ->
    C.Any(R.reverse.node(n), String.reverse(s), before, after):
  match fuel n:
    case 0n _:
      Empty.absurd(C.Any(R.reverse.node(n), String.reverse(s), before, after), proof)
    case 1n+_ R.NEmpty{}:
      (1n, empty(s, proof))
    case 1n+_ R.NSet{neg, items}:
      atom(s, neg, items, before, after, proof)
    case 1n+_ R.NAssert{k}:
      Empty.absurd(C.Any(R.NAssert{k}, String.reverse(s), before, after), BoolProof.false_ne_true()(plain))
    case 1n+ +f R.NCat{+a, +b}:
      (+x, (+y, (eq, (left, right)))) = proof
      +vx = String.reverse(x)
      +vy = String.reverse(y)
      %Equal.sym(String, String.reverse(s), vy ++ vx, split(s, x, y, eq)) : C.Any(R.NCat{R.reverse.node(b), R.reverse.node(a)}, _, before, after)
      C.cat(R.reverse.node(b), R.reverse.node(a), vy, vx, before, after,
        accept(f, b, y, D.prior(x, prev), tail, before, vx ++ after, B.and_right(R.reverse.ok(a), R.reverse.ok(b), plain), right),
        accept(f, a, x, prev, y ++ tail, D.prior(vy, before), after, B.and_left(R.reverse.ok(a), R.reverse.ok(b), plain), left))
    case 1n+ +f R.NAlt{+a, +b}:
      (left, ok) = proof
      match left:
        case True{}:
          alt.left(R.reverse.node(a), R.reverse.node(b), String.reverse(s), before, after,
            accept(f, a, s, prev, tail, before, after, B.and_left(R.reverse.ok(a), R.reverse.ok(b), plain), ok))
        case False{}:
          alt.right(R.reverse.node(a), R.reverse.node(b), String.reverse(s), before, after,
            accept(f, b, s, prev, tail, before, after, B.and_right(R.reverse.ok(a), R.reverse.ok(b), plain), ok))
    case 1n+ +f R.NQuest{+g, +a}:
      (take, ok) = proof
      match take:
        case False{}:
          (1n, (False{}, empty(s, ok)))
        case True{}:
          quest.some(g, R.reverse.node(a), String.reverse(s), before, after, accept(f, a, s, prev, tail, before, after, plain, ok))
    case 1n+ +f R.NGroup{_, +a}:
      accept(f, a, s, prev, tail, before, after, plain, proof)
    case 1n+ +f R.NPlus{+g, +a}:
      (+x, (+y, (eq, (first, (more, rest))))) = proof
      match more:
        case False{}:
          +vx = String.reverse(x)
          +vy = String.reverse(y)
          +n : R.Node = R.NPlus{g, R.reverse.node(a)}
          %Equal.sym(String, String.reverse(s), vy ++ vx, split(s, x, y, eq)) : C.Any(n, _, before, after)
          %Equal.sym(String, vy, SNil{}, empty(y, rest)) : C.Any(n, _ ++ vx, before, after)
          plus.one(g, R.reverse.node(a), vx, before, after, accept(f, a, x, prev, y ++ tail, before, after, plain, first))
        case True{}:
          +vx = String.reverse(x)
          +vy = String.reverse(y)
          +n : R.Node = R.NPlus{g, R.reverse.node(a)}
          %Equal.sym(String, String.reverse(s), vy ++ vx, split(s, x, y, eq)) : C.Any(n, _, before, after)
          plus.snoc(g, R.reverse.node(a), vy, vx, before, after,
            accept(f, R.NPlus{g, a}, y, D.prior(x, prev), tail, before, vx ++ after, plain, rest),
            accept(f, a, x, prev, y ++ tail, D.prior(vy, before), after, plain, first))

def PrefixOK(m: Maybe<&2, R.Node>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{p}:
      {R.reverse.ok(p) == True{} : Bool}

def prefix.leaf(hit: Bool, +c: U32) -> PrefixOK(Bool.pick(Maybe<&2, R.Node>, hit, Some{R.lit(c)}, None{})):
  match hit:
    case False{}:
      Unit{}
    case True{}:
      {==}

def prefix.join(right: Maybe<&2, R.Node>, +left: Maybe<&2, R.Node>, +a: R.Node,
    ha: {R.reverse.ok(a) == True{} : Bool}, hl: PrefixOK(left), hr: PrefixOK(right)) ->
    PrefixOK(R.required.join(right, left, a)):
  match right:
    case None{}:
      hl
    case Some{+r}:
      %Equal.sym(Bool, R.reverse.ok(a), True{}, ha) : {_ && R.reverse.ok(r) == True{} : Bool}
      hr

def prefix(n: R.Node, +plain: {R.reverse.ok(n) == True{} : Bool}) -> PrefixOK(R.required.prefix(n)):
  match n:
    case R.NSet{False{}, Con{R.Rng{+lo, +hi}, Nil{}}}:
      prefix.leaf(U32.is_eq(lo, hi) && U32.is_lt(lo, 128), lo)
    case R.NSet{False{}, Con{R.Rng{_, _}, Con{_, _}}}:
      Unit{}
    case R.NSet{False{}, Con{R.Prop{_, _}, _}}:
      Unit{}
    case R.NSet{False{}, Con{R.Fold{_, _}, _}}:
      Unit{}
    case R.NSet{False{}, Nil{}}:
      Unit{}
    case R.NSet{True{}, _}:
      Unit{}
    case R.NCat{+a, +b}:
      +ha = B.and_left(R.reverse.ok(a), R.reverse.ok(b), plain)
      prefix.join(R.required.prefix(b), R.required.prefix(a), a, ha, prefix(a, ha),
        prefix(b, B.and_right(R.reverse.ok(a), R.reverse.ok(b), plain)))
    case R.NPlus{_, a}:
      prefix(a, plain)
    case R.NGroup{_, a}:
      prefix(a, plain)
    case R.NEmpty{}:
      Unit{}
    case R.NAssert{_}:
      Unit{}
    case R.NAlt{_, _}:
      Unit{}
    case R.NQuest{_, _}:
      Unit{}

def Anchored(+n: R.Node, +s: String, +c: U32) -> Data:
  +Sigma<End.End, e => +Sigma<String, before => +Sigma<String, after =>
    +Sigma<{R.required.prefix(n) == Some{End.node(e, c)} : Maybe<&2, R.Node>}, _ =>
      +Sigma<{U32.is_lt(c, 128) == True{} : Bool}, _ =>
        +Sigma<{s == before ++ SCon{Chr{c}, after} : String}, _ =>
          C.Any(R.reverse.node(End.node(e, c)), SCon{Chr{c}, String.reverse(before)}, None{}, SNil{})>>>>>>

def anchor(+n: R.Node, +f: Nat, +s: String, +prev: Maybe<&2, Char>, +c: U32, plain: {R.reverse.ok(n) == True{} : Bool},
    found: End.Witness(n, f, s, prev, c)) -> Anchored(n, s, c):
  (+e, (+hit, (+after, (+chosen, (ascii, (part, (accepts, (+lead, +ending)))))))) = found
  +one : String = SCon{Chr{c}, SNil{}}
  +body = End.node(e, c)
  +source : {s == lead ++ SCon{Chr{c}, after} : String} = (
    %Equal.sym(String, lead ++ SCon{Chr{c}, after}, (lead ++ one) ++ after, Equal.sym(String, (lead ++ one) ++ after,
      lead ++ SCon{Chr{c}, after}, S.append_assoc(lead, one, after))) : {s == _ : String}
    %ending : {s == _ ++ after : String}
    part)
  +ok : {R.reverse.ok(body) == True{} : Bool} = (%chosen : PrefixOK(_); prefix(n, plain))
  (e, (lead, (after, (chosen, (ascii, (source, (
    %split(hit, lead, one, ending) : C.Any(R.reverse.node(body), _, None{}, SNil{})
    accept(f, body, hit, prev, after, None{}, SNil{}, ok, accepts))))))))
