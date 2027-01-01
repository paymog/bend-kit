import Base
import ./regex.bend as R
import ./ast-match-model.bend as D
import ./ast-required-prefix-proof.bend as Prefix
import ../bytes/append-proof.bend as S
import ../bytes/canonical-model.bend as M
import ../encoding/utf8-arithmetic-proof.bend as A
import ./lead-table-proof.bend as B

type End is Data:
  Last{}
  Right{left: R.Node, rest: End}

def node(e: End, +c: U32) -> R.Node:
  match e:
    case Last{}:
      R.lit(c)
    case Right{left, rest}:
      R.NCat{left, node(rest, c)}

# The byte chosen by required is exactly the final literal of required.prefix.
def Chosen(byte: Maybe<&2, U32>, +prefix: Maybe<&2, R.Node>) -> Data:
  match byte:
    case None{}:
      {prefix == None{} : Maybe<&2, R.Node>}
    case Some{+c}:
      +Sigma<End, e => +Sigma<{prefix == Some{node(e, c)} : Maybe<&2, R.Node>}, _ => {U32.is_lt(c, 128) == True{} : Bool}>>

def cat(b: Maybe<&2, U32>, +a: Maybe<&2, U32>, +l: Maybe<&2, R.Node>, +r: Maybe<&2, R.Node>, +n: R.Node,
    left: Chosen(a, l), right: Chosen(b, r)) -> Chosen(R.required.right(b, a), R.required.join(r, l, n)):
  match b:
    case None{}:
      %Equal.sym(Maybe<&2, R.Node>, r, None{}, right) : Chosen(a, R.required.join(_, l, n))
      left
    case Some{+c}:
      (+e, (eq, ascii)) = right
      %Equal.sym(Maybe<&2, R.Node>, r, Some{node(e, c)}, eq) : Chosen(Some{c}, R.required.join(_, l, n))
      (Right{n, e}, ({==}, ascii))

def lit(hit: Bool, +lo: U32, +hi: U32, eq: {U32.is_eq(lo, hi) && U32.is_lt(lo, 128) == hit : Bool}) ->
    Chosen(Bool.pick(Maybe<&2, U32>, hit, Some{lo}, None{}), Bool.pick(Maybe<&2, R.Node>, hit, Some{R.lit(lo)}, None{})):
  match hit:
    case False{}:
      {==}
    case True{}:
      (Last{}, ({==}, M.and_right(U32.is_eq(lo, hi), U32.is_lt(lo, 128), eq)))

def chosen(n: R.Node) -> Chosen(R.required(n), R.required.prefix(n)):
  match n:
    case R.NSet{False{}, Con{R.Rng{+lo, +hi}, Nil{}}}:
      lit(U32.is_eq(lo, hi) && U32.is_lt(lo, 128), lo, hi, {==})
    case R.NSet{False{}, Con{R.Rng{_, _}, Con{_, _}}}:
      {==}
    case R.NSet{False{}, Con{R.Prop{_, _}, _}}:
      {==}
    case R.NSet{False{}, Con{R.Fold{_, _}, _}}:
      {==}
    case R.NSet{False{}, Nil{}}:
      {==}
    case R.NSet{True{}, _}:
      {==}
    case R.NCat{+a, +b}:
      cat(R.required(b), R.required(a), R.required.prefix(a), R.required.prefix(b), a, chosen(a), chosen(b))
    case R.NPlus{_, a}:
      chosen(a)
    case R.NGroup{_, a}:
      chosen(a)
    case R.NEmpty{}:
      {==}
    case R.NAssert{_}:
      {==}
    case R.NAlt{_, _}:
      {==}
    case R.NQuest{_, _}:
      {==}

def Spells(+s: String, +c: U32) -> Data:
  +Sigma<String, pre => {s == pre ++ SCon{Chr{c}, SNil{}} : String}>

def one(+d: U32, +c: U32, check: {Bool.xor(False{}, R.items.has([R.Rng{c, c}], d)) == True{} : Bool}) -> {d == c : U32}:
  +within : {U32.is_le(c, d) && U32.is_le(d, c) == True{} : Bool} = (
    %B.or.false(U32.is_le(c, d) && U32.is_le(d, c)) : {_ == True{} : Bool}
    check)
  A.le.antisym(d, c, M.and_right(U32.is_le(c, d), U32.is_le(d, c), within), M.and_left(U32.is_le(c, d), U32.is_le(d, c), within))

def prepend(+x: String, +y: String, +c: U32, end: Spells(y, c)) -> Spells(x ++ y, c):
  (+pre, eq) = end
  +last : String = SCon{Chr{c}, SNil{}}
  (x ++ pre, (
    %Equal.sym(String, (x ++ pre) ++ last, x ++ (pre ++ last), S.append_assoc(x, pre, last)) : {x ++ y == _ : String}
    %eq : {x ++ y == x ++ _ : String}
    {==}))

def ends(f: Nat, e: End, +c: U32, +s: String, +prev: Maybe<&2, Char>, +tail: String, accept: D.Accepts(f, node(e, c), s, prev, tail)) -> Spells(s, c):
  match f:
    case 0n:
      Empty.absurd(Spells(s, c), accept)
    case 1n+k:
      match e:
        case Last{}:
          (+d, (eq, check)) = accept
          (SNil{}, Equal.trans(String, s, SCon{Chr{d}, SNil{}}, SCon{Chr{c}, SNil{}}, eq,
            Equal.cong(U32, String, u => SCon{Chr{u}, SNil{}}, d, c, one(d, c, check))))
        case Right{_, rest}:
          (+x, (+y, (eq, (_, right)))) = accept
          %Equal.sym(String, s, x ++ y, eq) : Spells(_, c)
          prepend(x, y, c, ends(k, rest, c, y, D.prior(x, prev), tail, right))

def Witness(+n: R.Node, +f: Nat, +whole: String, +prev: Maybe<&2, Char>, +c: U32) -> Data:
  +Sigma<End, e => +Sigma<String, text => +Sigma<String, tail =>
    +Sigma<{R.required.prefix(n) == Some{node(e, c)} : Maybe<&2, R.Node>}, _ =>
      +Sigma<{U32.is_lt(c, 128) == True{} : Bool}, _ =>
        +Sigma<{whole == text ++ tail : String}, _ => +Sigma<D.Accepts(f, node(e, c), text, prev, tail), _ => Spells(text, c)>>>>>>>

def combine(+n: R.Node, +f: Nat, +whole: String, +prev: Maybe<&2, Char>, +c: U32, +e: End,
    eq: {R.required.prefix(n) == Some{node(e, c)} : Maybe<&2, R.Node>}, ascii: {U32.is_lt(c, 128) == True{} : Bool},
    ready: Prefix.Found(Some{node(e, c)}, f, whole, prev)) -> Witness(n, f, whole, prev, c):
  (+s, (+t, (same, +ok))) = ready
  (e, (s, (t, (eq, (ascii, (same, (ok, ends(f, e, c, s, prev, t, ok))))))))

def pack(+n: R.Node, +f: Nat, +whole: String, +prev: Maybe<&2, Char>, +c: U32,
    selection: Chosen(Some{c}, R.required.prefix(n)), found: Prefix.Found(R.required.prefix(n), f, whole, prev)) ->
    Witness(n, f, whole, prev, c):
  (+e, (+eq, ascii)) = selection
  +ready : Prefix.Found(Some{node(e, c)}, f, whole, prev) = (
    %eq : Prefix.Found(_, f, whole, prev)
    found)
  combine(n, f, whole, prev, c, e, eq, ascii, ready)

def witness(+n: R.Node, +f: Nat, +s: String, +prev: Maybe<&2, Char>, +tail: String, +c: U32,
    eq: {R.required(n) == Some{c} : Maybe<&2, U32>}, ok: D.Accepts(f, n, s, prev, tail)) -> Witness(n, f, s ++ tail, prev, c):
  pack(n, f, s ++ tail, prev, c, (%eq : Chosen(_, R.required.prefix(n)); chosen(n)), Prefix.witness(f, n, s, prev, tail, ok))
