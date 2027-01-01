import Base
import ./regex.bend as R
import ./literal-spell-proof.bend as Spell
import ./literal-bound-proof.bend as Bound
import ./byte-anchor-witness-proof.bend as Anchor
import ../bytes/append-proof.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N

def Lits() -> Data:
  List<&2, Spell.Literal()>

def join(x: Lits(), y: Lits()) -> Lits():
  List.append(&2, Spell.Literal(), x, y)

def Hit(+ls: Lits(), +s: String) -> Data:
  +Sigma<Nat, i => +Sigma<Spell.Sets(), p => +Sigma<Spell.Literal(), tail =>
    +Sigma<Anchor.Listed(ls, i, p <> tail), _ => Spell.Starts(p <> tail, s)>>>>

def extend(+ls: Lits(), +s: String, +t: String, path: Hit(ls, s)) -> Hit(ls, s ++ t):
  (+i, (+p, (+tail, (at, hit)))) = path
  (i, (p, (tail, (at, Spell.starts.extend(p <> tail, s, t, hit)))))

def listed.left(ls: Lits(), i: Nat, +rs: Lits(), +l: Spell.Literal(), at: Anchor.Listed(ls, i, l)) ->
    Anchor.Listed(join(ls, rs), i, l):
  match ls i:
    case Nil{} _:
      Empty.absurd(Anchor.Listed(rs, i, l), at)
    case Con{_, _} 0n:
      at
    case Con{_, tail} 1n+k:
      listed.left(tail, k, rs, l, at)

def listed.right(ls: Lits(), +i: Nat, +rs: Lits(), +l: Spell.Literal(), at: Anchor.Listed(rs, i, l)) ->
    Anchor.Listed(join(ls, rs), Nat.add(List.length(&2, Spell.Literal(), ls), i), l):
  match ls:
    case Nil{}:
      at
    case Con{_, tail}:
      listed.right(tail, i, rs, l, at)

def left(+ls: Lits(), +rs: Lits(), +s: String, path: Hit(ls, s)) -> Hit(join(ls, rs), s):
  (+i, (+p, (+t, (at, hit)))) = path
  (i, (p, (t, (listed.left(ls, i, rs, p <> t, at), hit))))

def right(+ls: Lits(), +rs: Lits(), +s: String, path: Hit(rs, s)) -> Hit(join(ls, rs), s):
  (+i, (+p, (+t, (at, hit)))) = path
  (Nat.add(List.length(&2, Spell.Literal(), ls), i), (p, (t, (listed.right(ls, i, rs, p <> t, at), hit))))

def Located(+ls: Lits(), +far: Maybe<&2, U32>, +s: String) -> Data:
  +Sigma<String, pre => +Sigma<String, rest => +Sigma<{s == pre ++ rest : String}, _ =>
    +Sigma<Bound.Fits(far, String.length(pre)), _ => Hit(ls, rest)>>>>

def Holds(m: Maybe<&2, R.Need>, +s: String) -> Data:
  match m:
    case None{}:
      Unit
    case Some{R.Need{ls, far}}:
      Located(ls, far, s)

def pre(p: Spell.Literal(), +s: String, hp: Spell.Starts(p, s)) -> Holds(R.need.pre(p), s):
  match p:
    case Nil{}:
      Unit{}
    case Con{+h, +t}:
      (SNil{}, (s, ({==}, ({==}, (0n, (h, (t, ({==}, hp))))))))

def best.choose(pick: Bool, +x: R.Need, +y: R.Need, +s: String, a: Holds(Some{x}, s), b: Holds(Some{y}, s)) ->
    Holds(Bool.pick(Maybe<&2, R.Need>, pick, Some{x}, Some{y}), s):
  match pick:
    case True{}:
      a
    case False{}:
      b

def best(a: Maybe<&2, R.Need>, b: Maybe<&2, R.Need>, +s: String, ha: Holds(a, s), hb: Holds(b, s)) -> Holds(R.need.best(a, b), s):
  match a b:
    case Some{+x} Some{+y}:
      best.choose(U32.is_le(R.need.score(y), R.need.score(x)), x, y, s, ha, hb)
    case Some{_} None{}:
      ha
    case None{} _:
      hb

def keep(m: Maybe<&2, R.Need>, +s: String, +t: String, held: Holds(m, s)) -> Holds(m, s ++ t):
  match m:
    case None{}:
      Unit{}
    case Some{R.Need{+ls, +far}}:
      (+p, (+r, (eq, (cap, path)))) = held
      +same : {s ++ t == p ++ (r ++ t) : String} = (
        %Equal.sym(String, s, p ++ r, eq) : {_ ++ t == p ++ (r ++ t) : String}
        S.append_assoc(p, r, t))
      (p, (r ++ t, (same, (cap, extend(ls, r, t, path)))))

def shift(m: Maybe<&2, R.Need>, +max: Maybe<&2, U32>, +s: String, +t: String,
    before: Bound.Fits(max, String.length(s)), held: Holds(m, t)) -> Holds(R.need.shift(m, max), s ++ t):
  match m:
    case None{}:
      Unit{}
    case Some{R.Need{+ls, +far}}:
      (+p, (+r, (eq, (cap, path)))) = held
      +sum = Nat.add(String.length(s), String.length(p))
      +same : {s ++ t == (s ++ p) ++ r : String} = (
        %Equal.sym(String, t, p ++ r, eq) : {s ++ _ == (s ++ p) ++ r : String}
        Equal.sym(String, (s ++ p) ++ r, s ++ (p ++ r), S.append_assoc(s, p, r)))
      bound : Bound.Fits(R.mx.add(max, far), String.length(s ++ p)) = (
        %Equal.sym(Nat, String.length(s ++ p), sum, S.length_append(s, p)) : Bound.Fits(R.mx.add(max, far), _)
        Bound.add(max, far, String.length(s), String.length(p), before, cap))
      (s ++ p, (r, (same, (bound, path))))

def alt.keep(keep: Bool, side: Bool, +a: Lits(), +b: Lits(), +ma: Maybe<&2, U32>, +mb: Maybe<&2, U32>, +s: String,
    held: Located(Bool.pick(Lits(), side, a, b), Bool.pick(Maybe<&2, U32>, side, ma, mb), s)) ->
    Holds(Bool.pick(Maybe<&2, R.Need>, keep, Some{R.Need{join(a, b), R.mx.max(ma, mb)}}, None{}), s):
  match keep side:
    case False{} _:
      Unit{}
    case True{} True{}:
      (+pre, (+rest, (eq, (bound, path)))) = held
      (pre, (rest, (eq, (Bound.max(True{}, ma, mb, String.length(pre), bound), left(a, b, rest, path)))))
    case True{} False{}:
      (+pre, (+rest, (eq, (bound, path)))) = held
      (pre, (rest, (eq, (Bound.max(False{}, ma, mb, String.length(pre), bound), right(a, b, rest, path)))))

def alt.side(side: Bool, +ls: Lits(), +rs: Lits(), +ma: Maybe<&2, U32>, +mb: Maybe<&2, U32>, +s: String,
    held: Holds(Bool.pick(Maybe<&2, R.Need>, side, Some{R.Need{ls, ma}}, Some{R.Need{rs, mb}}), s)) ->
    Located(Bool.pick(Lits(), side, ls, rs), Bool.pick(Maybe<&2, U32>, side, ma, mb), s):
  match side:
    case True{}:
      held
    case False{}:
      held

def alt(side: Bool, a: Maybe<&2, R.Need>, b: Maybe<&2, R.Need>, +s: String,
    held: Holds(Bool.pick(Maybe<&2, R.Need>, side, a, b), s)) -> Holds(R.need.alt(a, b), s):
  match side a b:
    case +pick Some{R.Need{+ls, +ma}} Some{R.Need{+rs, +mb}}:
      +n = Nat.add(List.length(&2, Spell.Literal(), ls), List.length(&2, Spell.Literal(), rs))
      alt.keep(Nat.is_ge(8n, n), pick, ls, rs, ma, mb, s, alt.side(pick, ls, rs, ma, mb, s, held))
    case _ None{} _:
      Unit{}
    case _ Some{R.Need{_, _}} None{}:
      Unit{}
