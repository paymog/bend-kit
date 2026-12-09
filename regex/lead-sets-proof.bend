import Base
import ./regex.bend as R
import ./lead-table-proof.bend as T
import ./lead-scan-proof.bend as S
import ./lead-range-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scan.item(+i: R.Item, +c: U32, +fit: N.lt(U32.to_nat(c), 128n)) ->
    {T.observe(c, R.item.scan(128n, 127, i, R.Asc{0, 0, 0, 0})) == R.item.has(i, c) : Bool}:
  +a : R.Asc = R.Asc{0, 0, 0, 0}
  +p = R.item.has(i, c)
  %T.zero(c, fit) : {T.observe(c, R.item.scan(128n, 127, i, a)) == Bool.or(_, p) : Bool}
  %fit : {T.observe(c, R.item.scan(128n, 127, i, a)) == Bool.or(T.observe(c, a), Bool.and(_, p)) : Bool}
  S.scan(128n, 127, c, i, a, fit, {==})

def item(+i: R.Item, +c: U32, fit: N.lt(U32.to_nat(c), 128n)) -> {T.observe(c, R.item.asc(i)) == R.item.has(i, c) : Bool}:
  match i:
    case R.Rng{lo, hi}:
      W.range(lo, hi, c, fit)
    case R.Prop{_, _}:
      scan.item(i, c, fit)
    case R.Fold{_, _}:
      scan.item(i, c, fit)

def items(xs: List<&2, R.Item>, +c: U32, +a: R.Asc, +fit: N.lt(U32.to_nat(c), 128n)) ->
    {T.observe(c, R.items.asc(xs, a)) == Bool.or(T.observe(c, a), R.items.has(xs, c)) : Bool}:
  match xs:
    case Nil{}:
      Equal.sym(Bool, Bool.or(T.observe(c, a), False{}), T.observe(c, a), T.or.false(T.observe(c, a)))
    case Con{+h, +t}:
      +b = R.item.asc(h)
      +next = R.asc.union(a, b)
      +old = T.observe(c, a)
      +p = R.item.has(h, c)
      +q = R.items.has(t, c)
      +e = T.observe(c, R.items.asc(t, next))
      %Equal.sym(Bool, e, Bool.or(T.observe(c, next), q), items(t, c, next, fit)) : {_ == Bool.or(old, Bool.or(p, q)) : Bool}
      %Equal.sym(Bool, T.observe(c, next), Bool.or(old, T.observe(c, b)), T.union(c, a, b, fit)) : {Bool.or(_, q) == Bool.or(old, Bool.or(p, q)) : Bool}
      %Equal.sym(Bool, T.observe(c, b), p, item(h, c, fit)) : {Bool.or(Bool.or(old, _), q) == Bool.or(old, Bool.or(p, q)) : Bool}
      S.assoc(old, p, q)

def in.set(+neg: Bool, +xs: List<&2, R.Item>, +c: U32, +fit: N.lt(U32.to_nat(c), 128n)) ->
    {T.observe(c, R.asc.flip(neg, R.items.asc(xs, R.Asc{0, 0, 0, 0}))) == Bool.xor(neg, R.items.has(xs, c)) : Bool}:
  +a : R.Asc = R.Asc{0, 0, 0, 0}
  +m = R.items.asc(xs, a)
  +p = R.items.has(xs, c)
  %Equal.sym(Bool, T.observe(c, R.asc.flip(neg, m)), Bool.xor(neg, T.observe(c, m)), T.flip(neg, c, m, fit)) :
    {_ == Bool.xor(neg, p) : Bool}
  %Equal.sym(Bool, T.observe(c, m), Bool.or(T.observe(c, a), p), items(xs, c, a, fit)) : {Bool.xor(neg, _) == Bool.xor(neg, p) : Bool}
  %Equal.sym(Bool, T.observe(c, a), False{}, T.zero(c, fit)) : {Bool.xor(neg, Bool.or(_, p)) == Bool.xor(neg, p) : Bool}
  {==}

def sets(xs: List<&2, R.Inst>, +c: U32, +a: R.Asc, +fit: N.lt(U32.to_nat(c), 128n)) ->
    {T.observe(c, R.sets.asc(xs, a)) == Bool.or(T.observe(c, a), R.starts(xs, c)) : Bool}:
  match xs:
    case Nil{}:
      Equal.sym(Bool, Bool.or(T.observe(c, a), False{}), T.observe(c, a), T.or.false(T.observe(c, a)))
    case Con{R.ISet{+neg, +members}, +t}:
      +b = R.asc.flip(neg, R.items.asc(members, R.Asc{0, 0, 0, 0}))
      +next = R.asc.union(a, b)
      +old = T.observe(c, a)
      +p = Bool.xor(neg, R.items.has(members, c))
      +q = R.starts(t, c)
      +e = T.observe(c, R.sets.asc(t, next))
      %Equal.sym(Bool, e, Bool.or(T.observe(c, next), q), sets(t, c, next, fit)) : {_ == Bool.or(old, Bool.or(p, q)) : Bool}
      %Equal.sym(Bool, T.observe(c, next), Bool.or(old, T.observe(c, b)), T.union(c, a, b, fit)) : {Bool.or(_, q) == Bool.or(old, Bool.or(p, q)) : Bool}
      %Equal.sym(Bool, T.observe(c, b), p, in.set(neg, members, c, fit)) : {Bool.or(Bool.or(old, _), q) == Bool.or(old, Bool.or(p, q)) : Bool}
      S.assoc(old, p, q)
    case Con{R.IAssert{_}, t}:
      sets(t, c, a, fit)
    case Con{R.ISplit{_, _}, t}:
      sets(t, c, a, fit)
    case Con{R.IJmp{_}, t}:
      sets(t, c, a, fit)
    case Con{R.ISave{_}, t}:
      sets(t, c, a, fit)
    case Con{R.IMatch{}, t}:
      sets(t, c, a, fit)

def ascii(+c: U32, +xs: List<&2, R.Inst>, +fit: N.lt(U32.to_nat(c), 128n)) ->
    {T.observe(c, R.sets.asc(xs, R.Asc{0, 0, 0, 0})) == R.starts(xs, c) : Bool}:
  +a : R.Asc = R.Asc{0, 0, 0, 0}
  %T.zero(c, fit) : {T.observe(c, R.sets.asc(xs, a)) == Bool.or(_, R.starts(xs, c)) : Bool}
  sets(xs, c, a, fit)

def membership.nat(small: Bool, +c: U32, +xs: List<&2, R.Inst>, e: {Nat.is_lt(U32.to_nat(c), 128n) == small : Bool}) ->
    {Bool.and(Bool.or(Nat.is_le(128n, U32.to_nat(c)), T.observe(c, R.sets.asc(xs, R.Asc{0, 0, 0, 0}))),
      Bool.or(small, R.starts(xs, c))) == R.starts(xs, c) : Bool}:
  match small:
    case True{}:
      +b = Nat.is_le(128n, U32.to_nat(c))
      +v = T.observe(c, R.sets.asc(xs, R.Asc{0, 0, 0, 0}))
      +p = R.starts(xs, c)
      +fit = e
      %Equal.sym(Bool, b, False{}, N.not_le_of_lt(U32.to_nat(c), 128n, fit)) : {Bool.and(Bool.or(_, v), True{}) == p : Bool}
      %Equal.sym(Bool, v, p, ascii(c, xs, fit)) : {Bool.and(_, True{}) == p : Bool}
      W.and.true(p)
    case False{}:
      +b = Nat.is_le(128n, U32.to_nat(c))
      +v = T.observe(c, R.sets.asc(xs, R.Asc{0, 0, 0, 0}))
      +p = R.starts(xs, c)
      %Equal.sym(Bool, b, True{}, N.le_of_not_lt(U32.to_nat(c), 128n, e)) : {Bool.and(Bool.or(_, v), p) == p : Bool}
      {==}

def membership.if(+small: Bool, +c: U32, +xs: List<&2, R.Inst>, +e: {U32.is_lt(c, 128) == small : Bool}) ->
    {R.lead.has(c, R.sets.asc(xs, R.Asc{0, 0, 0, 0}), xs) == R.starts(xs, c) : Bool}:
  +a = R.sets.asc(xs, R.Asc{0, 0, 0, 0})
  +p = R.starts(xs, c)
  %Equal.sym(Bool, R.asc.has(c, a), Bool.or(U32.is_le(128, c), T.observe(c, a)), T.has(c, a)) :
    {Bool.and(_, Bool.or(U32.is_lt(c, 128), p)) == p : Bool}
  %Equal.sym(Bool, U32.is_lt(c, 128), small, e) :
    {Bool.and(Bool.or(U32.is_le(128, c), T.observe(c, a)), Bool.or(_, p)) == p : Bool}
  %Equal.sym(Bool, U32.is_le(128, c), Nat.is_le(128n, U32.to_nat(c)), L.u32_is_le_nat(128, c)) :
    {Bool.and(Bool.or(_, T.observe(c, a)), Bool.or(small, p)) == p : Bool}
  membership.nat(small, c, xs, W.compare(c, 128, small, e))

def membership(+c: U32, +xs: List<&2, R.Inst>) ->
    {R.lead.has(c, R.sets.asc(xs, R.Asc{0, 0, 0, 0}), xs) == R.starts(xs, c) : Bool}:
  membership.if(U32.is_lt(c, 128), c, xs, {==})
