import Base
import ./regex.bend as R
import ./lead-table-proof.bend as T
import ../encoding/utf8-arithmetic-proof.bend as A
import ../bits/field-proof.bend as F

def or.true(a: Bool) -> {Bool.or(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def or.assoc(a: Bool, +b: Bool, +c: Bool) -> {Bool.or(Bool.or(a, b), c) == Bool.or(a, Bool.or(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def member.write(eq: Bool, +x: U32, +c: U32, same: {U32.is_eq(x, c) == eq : Bool}, ascii: {U32.is_lt(c, 128) == True{} : Bool}) ->
    {Bool.and(U32.is_lt(x, 128), eq) == eq : Bool}:
  match eq:
    case True{}:
      %Equal.sym(U32, x, c, A.eq.word(x, c, same)) : {Bool.and(U32.is_lt(_, 128), True{}) == True{} : Bool}
      %Equal.sym(Bool, U32.is_lt(c, 128), True{}, ascii) : {Bool.and(_, True{}) == True{} : Bool}
      {==}
    case False{}:
      F.and_false(U32.is_lt(x, 128))

def asc.observe(xs: List<&2, U32>, +c: U32, +a: R.Asc, +ascii: {U32.is_lt(c, 128) == True{} : Bool}) ->
    {T.observe(c, R.lits.asc(xs, a)) == Bool.or(T.observe(c, a), R.pts.has(xs, c)) : Bool}:
  match xs:
    case Nil{}:
      Equal.sym(Bool, Bool.or(T.observe(c, a), False{}), T.observe(c, a), T.or.false(T.observe(c, a)))
    case Con{+x, +t}:
      +hit = U32.is_lt(x, 128)
      +same = U32.is_eq(x, c)
      +old = T.observe(c, a)
      +new = R.asc.bit(hit, x, a)
      +next = T.observe(c, new)
      +rest = R.pts.has(t, c)
      +stored = T.write(hit, x, c, a, A.lt.nat(c, 128, ascii))
      +selected = member.write(same, x, c, {==}, ascii)
      +e = Equal.trans(Bool, next, Bool.or(old, Bool.and(hit, same)), Bool.or(old, same), stored,
        Equal.cong(Bool, Bool, bit => Bool.or(old, bit), Bool.and(hit, same), same, selected))
      %or.assoc(old, same, rest) : {T.observe(c, R.lits.asc(t, new)) == _ : Bool}
      %e : {T.observe(c, R.lits.asc(t, new)) == Bool.or(_, rest) : Bool}
      asc.observe(t, c, new, ascii)

def fst.has(small: Bool, +c: U32, +xs: List<&2, U32>, +eq: {U32.is_lt(c, 128) == small : Bool},
    +member: {R.pts.has(xs, c) == True{} : Bool}) -> {R.fst.has(c, R.lits.asc(xs, R.Asc{0, 0, 0, 0}), xs) == True{} : Bool}:
  match small:
    case True{}:
      +a : R.Asc = R.Asc{0, 0, 0, 0}
      +out = R.lits.asc(xs, a)
      +set : {T.observe(c, out) == True{} : Bool} = (
        %Equal.sym(Bool, T.observe(c, out), Bool.or(T.observe(c, a), R.pts.has(xs, c)), asc.observe(xs, c, a, eq)) : {_ == True{} : Bool}
        %Equal.sym(Bool, R.pts.has(xs, c), True{}, member) : {Bool.or(T.observe(c, a), _) == True{} : Bool}
        or.true(T.observe(c, a)))
      %Equal.sym(Bool, R.asc.has(c, out), Bool.or(U32.is_le(128, c), T.observe(c, out)), T.has(c, out)) :
        {Bool.and(_, Bool.or(U32.is_lt(c, 128), R.pts.has(xs, c))) == True{} : Bool}
      %Equal.sym(Bool, T.observe(c, out), True{}, set) : {Bool.and(Bool.or(U32.is_le(128, c), _), Bool.or(U32.is_lt(c, 128), R.pts.has(xs, c))) == True{} : Bool}
      %Equal.sym(Bool, U32.is_lt(c, 128), True{}, eq) : {Bool.and(Bool.or(U32.is_le(128, c), True{}), Bool.or(_, R.pts.has(xs, c))) == True{} : Bool}
      %Equal.sym(Bool, Bool.or(U32.is_le(128, c), True{}), True{}, or.true(U32.is_le(128, c))) :
        {Bool.and(_, True{}) == True{} : Bool}
      {==}
    case False{}:
      +out = R.lits.asc(xs, R.Asc{0, 0, 0, 0})
      %Equal.sym(Bool, R.asc.has(c, out), Bool.or(U32.is_le(128, c), T.observe(c, out)), T.has(c, out)) :
        {Bool.and(_, Bool.or(U32.is_lt(c, 128), R.pts.has(xs, c))) == True{} : Bool}
      %Equal.sym(Bool, U32.is_le(128, c), True{}, A.not.lt.le(c, 128, eq)) :
        {Bool.and(Bool.or(_, T.observe(c, out)), Bool.or(U32.is_lt(c, 128), R.pts.has(xs, c))) == True{} : Bool}
      %Equal.sym(Bool, R.pts.has(xs, c), True{}, member) : {Bool.or(U32.is_lt(c, 128), _) == True{} : Bool}
      or.true(U32.is_lt(c, 128))

def listed(+c: U32, +rest: String, +xs: List<&2, U32>, found: {R.pts.has(xs, c) == True{} : Bool}) ->
    {R.fst.head(SCon{Chr{c}, rest}, R.lits.asc(xs, R.Asc{0, 0, 0, 0}), xs) == True{} : Bool}:
  fst.has(U32.is_lt(c, 128), c, xs, {==}, found)
