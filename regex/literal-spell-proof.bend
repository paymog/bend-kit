import Base
import ./regex.bend as R
import ./literal-set-model-proof.bend as Set
import ../bytes/canonical-model.bend as M
import ../bytes/append-proof.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def Sets() -> Data:
  List<&2, U32>

def Literal() -> Data:
  List<&2, Sets()>

def len(l: Literal()) -> Nat:
  List.length(&2, Sets(), l)

def append(x: Literal(), y: Literal()) -> Literal():
  List.append(&2, Sets(), x, y)

def Starts(+l: Literal(), +s: String) -> Data:
  {R.lit.at(l, s) == True{} : Bool}

def impossible(+head: Sets(), +rest: Literal(), proof: Starts(head <> rest, SNil{})) -> Empty:
  B.false_ne_true()(proof)

def starts.cons(+set: Sets(), +l: Literal(), +c: U32, +s: String, head: {R.pts.has(set, c) == True{} : Bool}, tail: Starts(l, s)) ->
    Starts(set <> l, SCon{Chr{c}, s}):
  %Equal.sym(Bool, R.pts.has(set, c), True{}, head) : {_ && R.lit.at(l, s) == True{} : Bool}
  tail

def starts.extend(l: Literal(), +s: String, +tail: String, +starts: Starts(l, s)) -> Starts(l, s ++ tail):
  match l s:
    case Nil{} _:
      {==}
    case Con{+set, +rest} SNil{}:
      Empty.absurd(Starts(set <> rest, tail), impossible(set, rest, starts))
    case Con{+set, +rest} SCon{Chr{+c}, +t}:
      +arg = R.pts.has(set, c)
      +body = R.lit.at(rest, t)
      starts.cons(set, rest, c, t ++ tail, M.and_left(arg, body, starts), starts.extend(rest, t, tail, M.and_right(arg, body, starts)))

def starts.take(k: Nat, +l: Literal(), +s: String, +starts: Starts(l, s)) -> Starts(List.take(&2, Sets(), l, k), s):
  match k l s:
    case 0n Nil{} _:
      {==}
    case 0n Con{_, _} _:
      {==}
    case 1n+_ Nil{} _:
      {==}
    case 1n+_ Con{+set, +rest} SNil{}:
      Empty.absurd(Starts(List.take(&2, Sets(), set <> rest, k), SNil{}), impossible(set, rest, starts))
    case 1n+ +j Con{+set, +rest} SCon{Chr{+c}, +t}:
      +arg = R.pts.has(set, c)
      +body = R.lit.at(rest, t)
      starts.cons(set, List.take(&2, Sets(), rest, j), c, t, M.and_left(arg, body, starts),
        starts.take(j, rest, t, M.and_right(arg, body, starts)))

def nonempty(s: String, proof: {0n == String.length(s) : Nat}) -> {s == SNil{} : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{_, tail}:
      Empty.absurd({s == SNil{} : String}, N.zero_ne_succ(String.length(tail))(proof))

def starts.append(l: Literal(), +r: Literal(), +s: String, +t: String, left: Set.Spells(l, s), right: Starts(r, t)) ->
    Starts(append(l, r), s ++ t):
  match l s:
    case Nil{} _:
      (_, len_eq) = left
      %Equal.sym(String, s, SNil{}, nonempty(s, len_eq)) : Starts(r, _ ++ t)
      right
    case Con{+set, +rest} SNil{}:
      (held, _) = left
      Empty.absurd(Starts(append(set <> rest, r), t), impossible(set, rest, held))
    case Con{+set, +rest} SCon{Chr{+c}, +tail}:
      (+held, len_eq) = left
      +arg = R.pts.has(set, c)
      +body = R.lit.at(rest, tail)
      starts.cons(set, append(rest, r), c, tail ++ t, M.and_left(arg, body, held),
        starts.append(rest, r, tail, t, (M.and_right(arg, body, held), N.succ_inj(len(rest), String.length(tail), len_eq)), right))

def length.append(x: Literal(), +y: Literal()) -> {len(append(x, y)) == Nat.add(len(x), len(y)) : Nat}:
  match x:
    case Nil{}:
      {==}
    case Con{_, +t}:
      Equal.cong(Nat, Nat, n => 1n+n, len(append(t, y)), Nat.add(len(t), len(y)), length.append(t, y))

def spells.append(+l: Literal(), +r: Literal(), +s: String, +t: String, left: Set.Spells(l, s), right: Set.Spells(r, t)) ->
    Set.Spells(append(l, r), s ++ t):
  (+a, +x) = left
  (+b, +y) = right
  (starts.append(l, r, s, t, (a, x), b), (
    %Equal.sym(Nat, len(append(l, r)), Nat.add(len(l), len(r)), length.append(l, r)) : {_ == String.length(s ++ t) : Nat}
    %Equal.sym(Nat, len(l), String.length(s), x) : {Nat.add(_, len(r)) == String.length(s ++ t) : Nat}
    %Equal.sym(Nat, len(r), String.length(t), y) : {Nat.add(String.length(s), _) == String.length(s ++ t) : Nat}
    Equal.sym(Nat, String.length(s ++ t), Nat.add(String.length(s), String.length(t)), S.length_append(s, t))))

def exact.when(keep: Bool, +l: Literal(), +s: String, known: Set.Spells(l, s)) ->
    Set.Exact(Bool.pick(Maybe<&2, Literal()>, keep, Some{l}, None{}), s):
  match keep:
    case False{}:
      Unit{}
    case True{}:
      known

def exact.cat(a: Maybe<&2, Literal()>, b: Maybe<&2, Literal()>, +s: String, +t: String,
    ea: Set.Exact(a, s), eb: Set.Exact(b, t)) -> Set.Exact(R.lt.exact(a, b), s ++ t):
  match a b:
    case Some{+x} Some{+y}:
      exact.when(Nat.is_ge(32n, Nat.add(len(x), len(y))), append(x, y), s ++ t, spells.append(x, y, s, t, ea, eb))
    case None{} _:
      Unit{}
    case Some{_} None{}:
      Unit{}

def pre.cat(a: Maybe<&2, Literal()>, +p: Literal(), +q: Literal(), +s: String, +t: String,
    ea: Set.Exact(a, s), pa: Starts(p, s), pb: Starts(q, t)) -> Starts(R.lt.pre(a, p, q), s ++ t):
  match a:
    case None{}:
      starts.extend(p, s, t, pa)
    case Some{+x}:
      starts.take(32n, append(x, q), s ++ t, starts.append(x, q, s, t, ea, pb))

def exact.zero(a: Maybe<&2, Literal()>, +s: String, eq: Set.Exact(a, s)) -> Set.Exact(R.lt.ezero(a), s):
  match a:
    case Some{Nil{}}:
      eq
    case Some{Con{_, _}}:
      Unit{}
    case None{}:
      Unit{}

def exact.empty(a: Maybe<&2, Literal()>) -> Set.Exact(R.lt.ezero(a), SNil{}):
  match a:
    case Some{Nil{}}:
      ({==}, {==})
    case Some{Con{_, _}}:
      Unit{}
    case None{}:
      Unit{}

def exact.zero.cat(a: Maybe<&2, Literal()>, +s: String, +t: String, ea: Set.Exact(a, s), et: Set.Exact(R.lt.ezero(a), t)) ->
    Set.Exact(R.lt.ezero(a), s ++ t):
  match a:
    case Some{Nil{}}:
      spells.append(Nil{}, Nil{}, s, t, ea, et)
    case Some{Con{_, _}}:
      Unit{}
    case None{}:
      Unit{}
