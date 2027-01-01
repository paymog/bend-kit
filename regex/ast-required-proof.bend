import Base
import ./regex.bend as R
import ./ast-match-model.bend as D
import ../bytes/append-proof.bend as S
import ../encoding/utf8-arithmetic-proof.bend as A
import ../bytes/canonical-model.bend as M
import ./lead-table-proof.bend as B

# The selected byte is a literal ASCII scalar in the consumed text.
def Occurs(m: Maybe<&2, U32>, s: String) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+c}:
      +Sigma<String, pre => +Sigma<String, post => +Sigma<{U32.is_lt(c, 128) == True{} : Bool}, _ =>
        {s == pre ++ SCon{Chr{c}, post} : String}>>>

def lit.pick(hit: Bool, +c: U32, +lo: U32, +hi: U32,
    +gate: {U32.is_eq(lo, hi) && U32.is_lt(lo, 128) == hit : Bool},
    checked: {Bool.xor(False{}, R.items.has([R.Rng{lo, hi}], c)) == True{} : Bool}) ->
    Occurs(Bool.pick(Maybe<&2, U32>, hit, Some{lo}, None{}), SCon{Chr{c}, SNil{}}):
  match hit:
    case False{}:
      Unit{}
    case True{}:
      +same = A.eq.word(lo, hi, M.and_left(U32.is_eq(lo, hi), U32.is_lt(lo, 128), gate))
      +ascii = M.and_right(U32.is_eq(lo, hi), U32.is_lt(lo, 128), gate)
      +in : {U32.is_le(lo, c) && U32.is_le(c, hi) == True{} : Bool} = (
        %B.or.false(U32.is_le(lo, c) && U32.is_le(c, hi)) : {_ == True{} : Bool}
        checked)
      +upper : {U32.is_le(c, lo) == True{} : Bool} = (
        %Equal.sym(U32, lo, hi, same) : {U32.is_le(c, _) == True{} : Bool}
        M.and_right(U32.is_le(lo, c), U32.is_le(c, hi), in))
      (SNil{}, (SNil{}, (ascii, Equal.cong(U32, String, x => SCon{Chr{x}, SNil{}}, c, lo,
        A.le.antisym(c, lo, upper, M.and_left(U32.is_le(lo, c), U32.is_le(c, hi), in))))))

def lit(+c: U32, +lo: U32, +hi: U32, checked: {Bool.xor(False{}, R.items.has([R.Rng{lo, hi}], c)) == True{} : Bool}) ->
    Occurs(R.required(R.NSet{False{}, [R.Rng{lo, hi}]}), SCon{Chr{c}, SNil{}}):
  lit.pick(U32.is_eq(lo, hi) && U32.is_lt(lo, 128), c, lo, hi, {==}, checked)

def before(m: Maybe<&2, U32>, +s: String, +t: String, at: Occurs(m, s)) -> Occurs(m, s ++ t):
  match m:
    case None{}:
      Unit{}
    case Some{+c}:
      (+pre, (+post, (ascii, eq))) = at
      (pre, (post ++ t, (ascii, (
        %S.append_assoc(pre, SCon{Chr{c}, post}, t) : {s ++ t == _ : String}
        %eq : {s ++ t == _ ++ t : String}
        {==}))))

def after(m: Maybe<&2, U32>, +s: String, +t: String, at: Occurs(m, t)) -> Occurs(m, s ++ t):
  match m:
    case None{}:
      Unit{}
    case Some{+c}:
      (+pre, (+post, (ascii, eq))) = at
      (s ++ pre, (post, (ascii, (
        %Equal.sym(String, (s ++ pre) ++ SCon{Chr{c}, post}, s ++ (pre ++ SCon{Chr{c}, post}), S.append_assoc(s, pre, SCon{Chr{c}, post})) : {s ++ t == _ : String}
        %eq : {s ++ t == s ++ _ : String}
        {==}))))

def cat(b: Maybe<&2, U32>, +a: Maybe<&2, U32>, +s: String, +t: String,
    left: Occurs(a, s), right: Occurs(b, t)) -> Occurs(R.required.right(b, a), s ++ t):
  match b:
    case None{}:
      before(a, s, t, left)
    case Some{+c}:
      after(Some{c}, s, t, right)

def set(neg: Bool, items: List<&2, R.Item>, +text: String,
    ok: +Sigma<U32, c => +Sigma<{text == SCon{Chr{c}, SNil{}} : String}, _ =>
      {Bool.xor(neg, R.items.has(items, c)) == True{} : Bool}>>) -> Occurs(R.required(R.NSet{neg, items}), text):
  match neg items:
    case False{} Con{R.Rng{lo, hi}, Nil{}}:
      (+c, (eq, h)) = ok
      %Equal.sym(String, text, SCon{Chr{c}, SNil{}}, eq) : Occurs(R.required(R.NSet{False{}, [R.Rng{lo, hi}]}), _)
      lit(c, lo, hi, h)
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

def witness(+f: Nat, n: R.Node, +text: String, +prev: Maybe<&2, Char>, +tail: String,
    ok: D.Accepts(f, n, text, prev, tail)) -> Occurs(R.required(n), text):
  match f:
    case 0n:
      Empty.absurd(Occurs(R.required(n), text), ok)
    case 1n+k:
      match n:
        case R.NEmpty{}:
          Unit{}
        case R.NSet{neg, items}:
          set(neg, items, text, ok)
        case R.NAssert{_}:
          Unit{}
        case R.NCat{+a, +b}:
          (+x, (+y, (eq, (left, right)))) = ok
          %Equal.sym(String, text, x ++ y, eq) : Occurs(R.required(R.NCat{a, b}), _)
          cat(R.required(b), R.required(a), x, y, witness(k, a, x, prev, y ++ tail, left),
            witness(k, b, y, D.prior(x, prev), tail, right))
        case R.NAlt{_, _}:
          Unit{}
        case R.NPlus{g, +a}:
          (+x, (+y, (eq, (first, _)))) = ok
          %Equal.sym(String, text, x ++ y, eq) : Occurs(R.required(R.NPlus{g, a}), _)
          before(R.required(a), x, y, witness(k, a, x, prev, y ++ tail, first))
        case R.NQuest{_, _}:
          Unit{}
        case R.NGroup{_, a}:
          witness(k, a, text, prev, tail, ok)
