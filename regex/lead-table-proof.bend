import Base
import ./regex.bend as R
import ./lead-bit-proof.bend as B
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def slot(+c: U32) -> Nat:
  U32.to_nat(U32.and(c, 31))

def slot.fit(c: U32) -> N.lt(slot(c), 32n):
  Field.mask_lt(c, 5)

def observe(+c: U32, a: R.Asc) -> Bool:
  B.bit(32n, slot(c), B.word(R.asc.word(U32.shrn(c, 5n), a)))

def has(+c: U32, +a: R.Asc) -> {R.asc.has(c, a) == Bool.or(U32.is_le(128, c), observe(c, a)) : Bool}:
  Equal.cong(Bool, Bool, x => Bool.or(U32.is_le(128, c), x),
    U32.is_ne(U32.and(U32.shrn(R.asc.word(U32.shrn(c, 5n), a), slot(c)), 1), 0), observe(c, a),
    B.observed(slot(c), R.asc.word(U32.shrn(c, 5n), a)))

type Row<-k: U32> is Data:
  Row0{eq: {k == 0 : U32}}
  Row1{eq: {k == 1 : U32}}
  Row2{eq: {k == 2 : U32}}
  Row3{eq: {k == 3 : U32}}

def row.num(n: Nat, +k: U32, eq: {U32.to_nat(k) == n : Nat}, small: N.lt(n, 4n)) -> Row<k>:
  match n:
    case 0n:
      Row0{L.u32_to_nat_inj(k, 0, eq)}
    case 1n:
      Row1{L.u32_to_nat_inj(k, 1, eq)}
    case 2n:
      Row2{L.u32_to_nat_inj(k, 2, eq)}
    case 3n:
      Row3{L.u32_to_nat_inj(k, 3, eq)}
    case 4n+p:
      Empty.absurd(Row<k>, N.lt_zero(p)(small))

def row(+c: U32, small: N.lt(U32.to_nat(c), 128n)) -> Row<U32.shrn(c, 5n)>:
  +n = U32.to_nat(c)
  +q = Nat.div(n, 32n)
  +k = U32.shrn(c, 5n)
  row.num(q, k, Field.shrn_nat(c, 5n), N.lt_succ_of_le(q, 3n, N.div_le_div(n, 127n, 31n, N.le_of_lt_succ(n, 127n, small))))

def SelectOr(+k: U32, +a: R.Asc, +b: R.Asc) -> Data:
  {R.asc.word(k, R.asc.union(a, b)) == U32.or(R.asc.word(k, a), R.asc.word(k, b)) : U32}

def select.or(-k: U32, r: Row<k>, +a: R.Asc, +b: R.Asc) -> SelectOr(k, a, b):
  match r a b:
    case Row0{eq} R.Asc{_, _, _, _} R.Asc{_, _, _, _}:
      %Equal.sym(U32, k, 0, eq) : SelectOr(_, a, b)
      {==}
    case Row1{eq} R.Asc{_, _, _, _} R.Asc{_, _, _, _}:
      %Equal.sym(U32, k, 1, eq) : SelectOr(_, a, b)
      {==}
    case Row2{eq} R.Asc{_, _, _, _} R.Asc{_, _, _, _}:
      %Equal.sym(U32, k, 2, eq) : SelectOr(_, a, b)
      {==}
    case Row3{eq} R.Asc{_, _, _, _} R.Asc{_, _, _, _}:
      %Equal.sym(U32, k, 3, eq) : SelectOr(_, a, b)
      {==}

def SelectNot(+k: U32, +a: R.Asc) -> Data:
  {R.asc.word(k, R.asc.flip(True{}, a)) == U32.not(R.asc.word(k, a)) : U32}

def select.not(-k: U32, r: Row<k>, +a: R.Asc) -> SelectNot(k, a):
  match r a:
    case Row0{eq} R.Asc{_, _, _, _}:
      %Equal.sym(U32, k, 0, eq) : SelectNot(_, a)
      {==}
    case Row1{eq} R.Asc{_, _, _, _}:
      %Equal.sym(U32, k, 1, eq) : SelectNot(_, a)
      {==}
    case Row2{eq} R.Asc{_, _, _, _}:
      %Equal.sym(U32, k, 2, eq) : SelectNot(_, a)
      {==}
    case Row3{eq} R.Asc{_, _, _, _}:
      %Equal.sym(U32, k, 3, eq) : SelectNot(_, a)
      {==}

def SelectZero(+k: U32) -> Data:
  {R.asc.word(k, R.Asc{0, 0, 0, 0}) == 0 : U32}

def select.zero(-k: U32, r: Row<k>) -> SelectZero(k):
  match r:
    case Row0{eq}:
      %Equal.sym(U32, k, 0, eq) : SelectZero(_)
      {==}
    case Row1{eq}:
      %Equal.sym(U32, k, 1, eq) : SelectZero(_)
      {==}
    case Row2{eq}:
      %Equal.sym(U32, k, 2, eq) : SelectZero(_)
      {==}
    case Row3{eq}:
      %Equal.sym(U32, k, 3, eq) : SelectZero(_)
      {==}

def word.or(+a: U32, +b: U32) -> {B.word(U32.or(a, b)) == Word.or(32n, B.word(a), B.word(b)) : Word(32n)}:
  match a b:
    case U32{_} U32{_}:
      {==}

def word.not(+a: U32) -> {B.word(U32.not(a)) == Word.not(32n, B.word(a)) : Word(32n)}:
  match a:
    case U32{_}:
      {==}

def union(+c: U32, +a: R.Asc, +b: R.Asc, small: N.lt(U32.to_nat(c), 128n)) -> {observe(c, R.asc.union(a, b)) == Bool.or(observe(c, a), observe(c, b)) : Bool}:
  +k = U32.shrn(c, 5n)
  +i = slot(c)
  +u = R.asc.word(k, a)
  +v = R.asc.word(k, b)
  %Equal.sym(U32, R.asc.word(k, R.asc.union(a, b)), U32.or(u, v), select.or(k, row(c, small), a, b)) :
    {B.bit(32n, i, B.word(_)) == Bool.or(observe(c, a), observe(c, b)) : Bool}
  %Equal.sym(Word(32n), B.word(U32.or(u, v)), Word.or(32n, B.word(u), B.word(v)), word.or(u, v)) :
    {B.bit(32n, i, _) == Bool.or(observe(c, a), observe(c, b)) : Bool}
  B.or(32n, i, B.word(u), B.word(v))

def flip(neg: Bool, +c: U32, +a: R.Asc, small: N.lt(U32.to_nat(c), 128n)) -> {observe(c, R.asc.flip(neg, a)) == Bool.xor(neg, observe(c, a)) : Bool}:
  match neg:
    case False{}:
      {==}
    case True{}:
      +k = U32.shrn(c, 5n)
      +i = slot(c)
      +u = R.asc.word(k, a)
      %Equal.sym(U32, R.asc.word(k, R.asc.flip(True{}, a)), U32.not(u), select.not(k, row(c, small), a)) :
        {B.bit(32n, i, B.word(_)) == Bool.not(observe(c, a)) : Bool}
      %Equal.sym(Word(32n), B.word(U32.not(u)), Word.not(32n, B.word(u)), word.not(u)) :
        {B.bit(32n, i, _) == Bool.not(observe(c, a)) : Bool}
      B.not(32n, i, B.word(u), slot.fit(c))

def zero(+c: U32, small: N.lt(U32.to_nat(c), 128n)) -> {observe(c, R.Asc{0, 0, 0, 0}) == False{} : Bool}:
  +k = U32.shrn(c, 5n)
  %Equal.sym(U32, R.asc.word(k, R.Asc{0, 0, 0, 0}), 0, select.zero(k, row(c, small))) :
    {B.bit(32n, slot(c), B.word(_)) == False{} : Bool}
  B.zero(32n, slot(c))

def index.nat(+x: U32) -> {Nat.add(Nat.mul(U32.to_nat(U32.shrn(x, 5n)), 32n), slot(x)) == U32.to_nat(x) : Nat}:
  +r = U32.to_nat(U32.shrn(x, 5n))
  +n = U32.to_nat(x)
  %Equal.sym(Nat, r, Nat.div(n, 32n), Field.shrn_nat(x, 5n)) : {Nat.add(Nat.mul(_, 32n), slot(x)) == n : Nat}
  %Equal.sym(Nat, slot(x), Nat.mod(n, 32n), Field.mask_mod(x, 5, {==})) : {Nat.add(Nat.mul(Nat.div(n, 32n), 32n), _) == n : Nat}
  N.div_mod_eq(n, 31n)

def index.inj(+x: U32, +c: U32, r: {U32.shrn(x, 5n) == U32.shrn(c, 5n) : U32}, s: {slot(x) == slot(c) : Nat}) ->
    {x == c : U32}:
  L.u32_to_nat_inj(x, c,
    (%index.nat(x) : {_ == U32.to_nat(c) : Nat}
     %Equal.sym(U32, U32.shrn(x, 5n), U32.shrn(c, 5n), r) : {Nat.add(Nat.mul(U32.to_nat(_), 32n), slot(x)) == U32.to_nat(c) : Nat}
     %Equal.sym(Nat, slot(x), slot(c), s) : {Nat.add(Nat.mul(U32.to_nat(U32.shrn(c, 5n)), 32n), _) == U32.to_nat(c) : Nat}
     index.nat(c)))

def word.eq(+a: U32, +b: U32, eq: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  L.u32_to_nat_inj(a, b, N.eq_of_is_eq(U32.to_nat(a), U32.to_nat(b),
    (%L.u32_is_eq_nat(a, b) : {_ == True{} : Bool}; eq)))

def refl.eq(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(x, x), Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), L.u32_is_eq_nat(x, x)) : {_ == True{} : Bool}
  N.is_eq_refl(U32.to_nat(x))

def addr.flag(row: Bool, col: Bool, +x: U32, +c: U32,
    er: {U32.is_eq(U32.shrn(x, 5n), U32.shrn(c, 5n)) == row : Bool},
    ec: {Nat.is_eq(slot(x), slot(c)) == col : Bool}, same: {x == c : U32}) -> {Bool.and(row, col) == True{} : Bool}:
  %er : {Bool.and(_, col) == True{} : Bool}
  %ec : {Bool.and(U32.is_eq(U32.shrn(x, 5n), U32.shrn(c, 5n)), _) == True{} : Bool}
  %same : {Bool.and(U32.is_eq(U32.shrn(x, 5n), U32.shrn(_, 5n)), Nat.is_eq(slot(x), slot(_))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(U32.shrn(x, 5n), U32.shrn(x, 5n)), True{}, refl.eq(U32.shrn(x, 5n))) :
    {Bool.and(_, Nat.is_eq(slot(x), slot(x))) == True{} : Bool}
  N.is_eq_refl(slot(x))

def addr.flag.false(row: Bool, col: Bool, +x: U32, +c: U32,
    er: {U32.is_eq(U32.shrn(x, 5n), U32.shrn(c, 5n)) == row : Bool},
    ec: {Nat.is_eq(slot(x), slot(c)) == col : Bool}, no: {U32.is_eq(x, c) == False{} : Bool}) ->
    {Bool.and(row, col) == False{} : Bool}:
  match row col:
    case True{} True{}:
      eq = index.inj(x, c, word.eq(U32.shrn(x, 5n), U32.shrn(c, 5n), er), N.eq_of_is_eq(slot(x), slot(c), ec))
      %no : {True{} == _ : Bool}
      %eq : {True{} == U32.is_eq(x, _) : Bool}
      Equal.sym(Bool, U32.is_eq(x, x), True{}, refl.eq(x))
    case False{} _:
      {==}
    case True{} False{}:
      {==}

def address(hit: Bool, +x: U32, +c: U32, e: {U32.is_eq(x, c) == hit : Bool}) ->
    {Bool.and(U32.is_eq(U32.shrn(x, 5n), U32.shrn(c, 5n)), Nat.is_eq(slot(x), slot(c))) == hit : Bool}:
  match hit:
    case True{}:
      addr.flag(U32.is_eq(U32.shrn(x, 5n), U32.shrn(c, 5n)), Nat.is_eq(slot(x), slot(c)), x, c, {==}, {==}, word.eq(x, c, e))
    case False{}:
      addr.flag.false(U32.is_eq(U32.shrn(x, 5n), U32.shrn(c, 5n)), Nat.is_eq(slot(x), slot(c)), x, c, {==}, {==}, e)

def SelectWrite(+k: U32, +x: U32, +a: R.Asc) -> Data:
  +w = R.asc.word(k, a)
  {R.asc.word(k, R.asc.bit(True{}, x, a)) ==
    Bool.pick(U32, U32.is_eq(U32.shrn(x, 5n), k), U32.or(w, U32.shln(1, slot(x))), w) : U32}

def select.write(-k: U32, r: Row<k>, +x: U32, +a: R.Asc) -> SelectWrite(k, x, a):
  match r a:
    case Row0{eq} R.Asc{_, _, _, _}:
      %Equal.sym(U32, k, 0, eq) : SelectWrite(_, x, a)
      {==}
    case Row1{eq} R.Asc{_, _, _, _}:
      %Equal.sym(U32, k, 1, eq) : SelectWrite(_, x, a)
      {==}
    case Row2{eq} R.Asc{_, _, _, _}:
      %Equal.sym(U32, k, 2, eq) : SelectWrite(_, x, a)
      {==}
    case Row3{eq} R.Asc{_, _, _, _}:
      %Equal.sym(U32, k, 3, eq) : SelectWrite(_, x, a)
      {==}

def power(+d: Nat, +k: Nat, +j: Nat, h: N.lt(j, d)) ->
    {B.bit(d, j, Field.power(d, k)) == Nat.is_eq(k, j) : Bool}:
  match d:
    case 0n:
      Empty.absurd({False{} == Nat.is_eq(k, j) : Bool}, N.lt_zero(j)(h))
    case 1n+p:
      match k j:
        case 0n 0n:
          {==}
        case 0n 1n+q:
          B.zero(p, q)
        case 1n+q 0n:
          {==}
        case 1n+q 1n+t:
          power(p, q, t, h)

def one(+k: Nat, +j: Nat, h: N.lt(j, 32n)) ->
    {B.bit(32n, j, B.word(U32.shln(1, k))) == Nat.is_eq(k, j) : Bool}:
  %Equal.sym(U32, U32.shln(1, k), U32{Field.power(32n, k)}, Field.shln_one(k)) :
    {B.bit(32n, j, B.word(_)) == Nat.is_eq(k, j) : Bool}
  power(32n, k, j, h)

def or.false(+a: Bool) -> {Bool.or(a, False{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def observe.write(same.row: Bool, +x: U32, +c: U32, +w: U32) ->
    {B.bit(32n, slot(c), B.word(Bool.pick(U32, same.row, U32.or(w, U32.shln(1, slot(x))), w))) ==
      Bool.or(B.bit(32n, slot(c), B.word(w)), Bool.and(same.row, Nat.is_eq(slot(x), slot(c)))) : Bool}:
  match same.row:
    case False{}:
      Equal.sym(Bool, Bool.or(B.bit(32n, slot(c), B.word(w)), False{}), B.bit(32n, slot(c), B.word(w)), or.false(B.bit(32n, slot(c), B.word(w))))
    case True{}:
      +v = U32.shln(1, slot(x))
      +j = slot(c)
      %Equal.sym(Word(32n), B.word(U32.or(w, v)), Word.or(32n, B.word(w), B.word(v)), word.or(w, v)) :
        {B.bit(32n, j, _) == Bool.or(B.bit(32n, j, B.word(w)), Nat.is_eq(slot(x), j)) : Bool}
      %one(slot(x), j, slot.fit(c)) :
        {B.bit(32n, j, Word.or(32n, B.word(w), B.word(v))) == Bool.or(B.bit(32n, j, B.word(w)), _) : Bool}
      B.or(32n, j, B.word(w), B.word(v))

def write(hit: Bool, +x: U32, +c: U32, +a: R.Asc, h: N.lt(U32.to_nat(c), 128n)) ->
    {observe(c, R.asc.bit(hit, x, a)) == Bool.or(observe(c, a), Bool.and(hit, U32.is_eq(x, c))) : Bool}:
  match hit:
    case False{}:
      Equal.sym(Bool, Bool.or(observe(c, a), False{}), observe(c, a), or.false(observe(c, a)))
    case True{}:
      +k = U32.shrn(c, 5n)
      +r = U32.is_eq(U32.shrn(x, 5n), k)
      +w = R.asc.word(k, a)
      +v = Bool.pick(U32, r, U32.or(w, U32.shln(1, slot(x))), w)
      %Equal.sym(U32, R.asc.word(k, R.asc.bit(True{}, x, a)), v, select.write(k, row(c, h), x, a)) :
        {B.bit(32n, slot(c), B.word(_)) == Bool.or(observe(c, a), U32.is_eq(x, c)) : Bool}
      %address(U32.is_eq(x, c), x, c, {==}) :
        {B.bit(32n, slot(c), B.word(v)) == Bool.or(observe(c, a), _) : Bool}
      observe.write(r, x, c, w)
