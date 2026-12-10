import Base
import ./regex.bend as R
import ../bytes/canonical-model.bend as M
import ../encoding/utf8-arithmetic-proof.bend as A
import ./string-anchor-check-proof.bend as Word
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def eq.le(+d: U32, +c: U32, eq: {d == c : U32}) -> {U32.is_le(d, c) == True{} : Bool}:
  %eq : {U32.is_le(d, _) == True{} : Bool}
  A.u32.le(d, d, N.le_refl(U32.to_nat(d)))

def exact.miss(flag: Bool, +d: U32, +c: U32, eq: {U32.is_eq(d, c) == flag : Bool},
    test: {U32.is_le(d, c) && U32.is_le(c, d) == False{} : Bool}) -> {False{} == flag : Bool}:
  match flag:
    case False{}:
      {==}
    case True{}:
      +same = A.eq.word(d, c, eq)
      no : {True{} == False{} : Bool} = (
        %eq.le(d, c, same) : {_ && True{} == False{} : Bool}
        %eq.le(c, d, Equal.sym(U32, d, c, same)) : {U32.is_le(d, c) && _ == False{} : Bool}
        test)
      Empty.absurd({False{} == True{} : Bool}, B.false_ne_true()(Equal.sym(Bool, True{}, False{}, no)))

def exact.hit(hit: Bool, +d: U32, +c: U32, +test: {U32.is_le(d, c) && U32.is_le(c, d) == hit : Bool}) -> {hit == U32.is_eq(d, c) : Bool}:
  match hit:
    case True{}:
      +same = A.le.antisym(d, c, M.and_left(U32.is_le(d, c), U32.is_le(c, d), test), M.and_right(U32.is_le(d, c), U32.is_le(c, d), test))
      %same : {True{} == U32.is_eq(d, _) : Bool}
      Equal.sym(Bool, U32.is_eq(d, d), True{}, Word.eq.refl(d))
    case False{}:
      exact.miss(U32.is_eq(d, c), d, c, {==}, test)

def range(+d: U32, +c: U32) -> {U32.is_le(d, c) && U32.is_le(c, d) == U32.is_eq(d, c) : Bool}:
  exact.hit(U32.is_le(d, c) && U32.is_le(c, d), d, c, {==})

def reorder(a: Bool, b: Bool, +c: Bool) -> {(a || b) || c == b || (a || c) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def Has(m: Maybe<&2, List<&2, U32>>, +c: U32) -> Data:
  match m:
    case None{}:
      Unit
    case Some{xs}:
      {R.pts.has(xs, c) == True{} : Bool}

def pick(same: Bool, +lo: U32, +acc: List<&2, U32>, +c: U32, +tail: List<&2, R.Item>, +hi: U32,
    rec: {R.items.has(tail, c) || R.pts.has(lo <> acc, c) == True{} : Bool} -> Has(R.set.pts(tail, lo <> acc), c),
    flag: {U32.is_eq(lo, hi) == same : Bool}, held: {R.items.has(R.Rng{lo, hi} <> tail, c) || R.pts.has(acc, c) == True{} : Bool}) ->
    Has(Bool.pick(Maybe<&2, List<&2, U32>>, same, R.set.pts(tail, lo <> acc), None{}), c):
  match same:
    case False{}:
      Unit{}
    case True{}:
      +a = U32.is_eq(lo, c)
      +b = R.items.has(tail, c)
      +d = R.pts.has(acc, c)
      rec((
        %reorder(a, b, d) : {_ == True{} : Bool}
        %range(lo, c) : {(_ || b) || d == True{} : Bool}
        %Equal.sym(U32, lo, hi, A.eq.word(lo, hi, flag)) : {((U32.is_le(lo, c) && U32.is_le(c, _)) || b) || d == True{} : Bool}
        held))

def hits(items: List<&2, R.Item>, +acc: List<&2, U32>, +c: U32,
    held: {R.items.has(items, c) || R.pts.has(acc, c) == True{} : Bool}) -> Has(R.set.pts(items, acc), c):
  match items:
    case Nil{}:
      held
    case Con{R.Rng{+lo, +hi}, +tail}:
      pick(U32.is_eq(lo, hi), lo, acc, c, tail, hi, proof => hits(tail, lo <> acc, c, proof), {==}, held)
    case Con{R.Prop{_, _}, _}:
      Unit{}
    case Con{R.Fold{_, _}, _}:
      Unit{}

def small(keep: Bool, +p: List<&2, U32>, +c: U32, hits: Has(Some{p}, c)) ->
    Has(Bool.pick(Maybe<&2, List<&2, U32>>, keep, Some{p}, None{}), c):
  match keep:
    case False{}:
      Unit{}
    case True{}:
      hits

def select(m: Maybe<&2, List<&2, U32>>, +c: U32, hits: Has(m, c)) -> Has(R.lt.small(m), c):
  match m:
    case None{}:
      Unit{}
    case Some{+p}:
      small(Nat.is_ge(4n, List.length(&2, U32, p)), p, c, hits)

def points(+items: List<&2, R.Item>, +c: U32, held: {R.items.has(items, c) == True{} : Bool}) ->
    Has(R.lt.small(R.set.pts(items, Nil{})), c):
  +on = R.items.has(items, c)
  +both : {on || False{} == True{} : Bool} = (%Equal.sym(Bool, on, True{}, held) : {_ || False{} == True{} : Bool}; {==})
  select(R.set.pts(items, Nil{}), c, hits(items, Nil{}, c, both))

def Spells(+l: List<&2, List<&2, U32>>, +s: String) -> Data:
  +Sigma<{R.lit.at(l, s) == True{} : Bool}, _ => {List.length(&2, List<&2, U32>, l) == String.length(s) : Nat}>

def Exact(m: Maybe<&2, List<&2, List<&2, U32>>>, +s: String) -> Data:
  match m:
    case None{}:
      Unit
    case Some{l}:
      Spells(l, s)

def str(m: Maybe<&2, List<&2, U32>>, +c: U32, known: Has(m, c)) -> Exact(R.lt.char(m), SCon{Chr{c}, SNil{}}):
  match m:
    case None{}:
      Unit{}
    case Some{+p}:
      ((%Equal.sym(Bool, R.pts.has(p, c), True{}, known) : {_ && True{} == True{} : Bool}; {==}), {==})

def string(+items: List<&2, R.Item>, +c: U32, held: {R.items.has(items, c) == True{} : Bool}) ->
    Exact(R.lt.char(R.lt.small(R.set.pts(items, Nil{}))), SCon{Chr{c}, SNil{}}):
  str(R.lt.small(R.set.pts(items, Nil{})), c, points(items, c, held))
