import Base
import ./regex.bend as R
import ./literal-candidate-proof.bend as Need
import ./byte-literal-proof.bend as Scan

def Nonempty(lit: Scan.Literal()) -> Data:
  match lit:
    case Nil{}:
      Empty
    case Con{_, _}:
      Unit

def Literals(ls: Need.Lits()) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{l, t}:
      +Sigma<Nonempty(l), _ => Literals(t)>

def Good(m: Maybe<&2, R.Need>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{R.Need{ls, _}}:
      Literals(ls)

def append(a: Need.Lits(), +b: Need.Lits(), x: Literals(a), y: Literals(b)) -> Literals(List.append(&2, Scan.Literal(), a, b)):
  match a:
    case Nil{}:
      y
    case Con{_, +t}:
      (h, tail) = x
      (h, append(t, b, tail, y))

def pre(l: Scan.Literal()) -> Good(R.need.pre(l)):
  match l:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      (Unit{}, Unit{})

def pick(on: Bool, +a: Maybe<&2, R.Need>, +b: Maybe<&2, R.Need>, x: Good(a), y: Good(b)) ->
    Good(Bool.pick(Maybe<&2, R.Need>, on, a, b)):
  match on:
    case False{}:
      y
    case True{}:
      x

def best(a: Maybe<&2, R.Need>, b: Maybe<&2, R.Need>, x: Good(a), y: Good(b)) -> Good(R.need.best(a, b)):
  match a b:
    case Some{+u} Some{+v}:
      pick(U32.is_le(R.need.score(v), R.need.score(u)), Some{u}, Some{v}, x, y)
    case Some{_} None{}:
      x
    case None{} _:
      y

def shift(a: Maybe<&2, R.Need>, +m: Maybe<&2, U32>, x: Good(a)) -> Good(R.need.shift(a, m)):
  match a:
    case None{}:
      Unit{}
    case Some{R.Need{_, _}}:
      x

def alt(a: Maybe<&2, R.Need>, b: Maybe<&2, R.Need>, x: Good(a), y: Good(b)) -> Good(R.need.alt(a, b)):
  match a b:
    case Some{R.Need{+ls, +lf}} Some{R.Need{+rs, +rf}}:
      +n = Nat.add(List.length(&2, Scan.Literal(), ls), List.length(&2, Scan.Literal(), rs))
      pick(Nat.is_ge(8n, n), Some{R.Need{List.append(&2, Scan.Literal(), ls, rs), R.mx.max(lf, rf)}}, None{}, append(ls, rs, x, y), Unit{})
    case None{} _:
      Unit{}
    case Some{R.Need{_, _}} None{}:
      Unit{}

def fin(l: R.Lt, good: Good(R.lt.cand(l))) -> Good(R.lt.cand(R.lt.fin(l))):
  R.Lt{_, +p, _, +c} = l
  best(c, R.need.pre(p), good, pre(p))

def cat(a: R.Lt, b: R.Lt, x: Good(R.lt.cand(a)), y: Good(R.lt.cand(b))) -> Good(R.lt.cand(R.lt.cat(a, b))):
  R.Lt{_, _, +m, +ac} = a
  R.Lt{_, _, _, +bc} = b
  best(ac, R.need.shift(bc, m), x, shift(bc, m, y))

def either(a: R.Lt, b: R.Lt, x: Good(R.lt.cand(a)), y: Good(R.lt.cand(b))) -> Good(R.lt.cand(R.lt.alt(a, b))):
  R.Lt{_, _, _, +ac} = a
  R.Lt{_, _, _, +bc} = b
  alt(ac, bc, x, y)

def plus(l: R.Lt, good: Good(R.lt.cand(l))) -> Good(R.lt.cand(R.lt.plus(l))):
  R.Lt{_, _, _, _} = l
  good

def optional(l: R.Lt) -> Good(R.lt.cand(R.lt.quest(l))):
  R.Lt{_, _, _, _} = l
  Unit{}

def literal(l: Maybe<&2, Scan.Literal()>, +w: U32) -> Good(R.lt.cand(R.lt.lit(l, w))):
  match l:
    case None{}:
      Unit{}
    case Some{_}:
      Unit{}

def set(neg: Bool, bytes: Bool, +items: List<&2, R.Item>) -> Good(R.lt.cand(R.lt.set(neg, bytes, items))):
  match neg bytes:
    case True{} _:
      Unit{}
    case False{} True{}:
      literal(R.lt.byte(R.lt.small(R.set.pts(items, Nil{}))), R.items.w(items, 1))
    case False{} False{}:
      literal(R.lt.char(R.lt.small(R.set.pts(items, Nil{}))), 1)

def need(n: R.Node, +bytes: Bool) -> Good(R.need.of(n, bytes)):
  match n:
    case R.NEmpty{}:
      Unit{}
    case R.NAssert{_}:
      Unit{}
    case R.NSet{+neg, +items}:
      fin(R.lt.set(neg, bytes, items), set(neg, bytes, items))
    case R.NCat{+a, +b}:
      fin(R.lt.cat(R.lt(a, bytes), R.lt(b, bytes)), cat(R.lt(a, bytes), R.lt(b, bytes), need(a, bytes), need(b, bytes)))
    case R.NAlt{+a, +b}:
      either(R.lt(a, bytes), R.lt(b, bytes), need(a, bytes), need(b, bytes))
    case R.NPlus{_, +a}:
      plus(R.lt(a, bytes), need(a, bytes))
    case R.NQuest{_, a}:
      optional(R.lt(a, bytes))
    case R.NGroup{_, a}:
      need(a, bytes)
