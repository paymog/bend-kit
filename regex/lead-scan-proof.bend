import Base
import ./regex.bend as R
import ./lead-table-proof.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def below.zero(n: Nat) -> {Nat.is_lt(n, 0n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def below.next(n: Nat, +c: Nat) -> {Nat.is_lt(c, 1n+n) == Bool.or(Nat.is_eq(n, c), Nat.is_lt(c, n)) : Bool}:
  match n c:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      below.zero(q)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      below.next(p, q)

def Position(n: Nat, +x: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      {U32.to_nat(x) == p : Nat}

def pred(n: Nat, +x: U32, +pos: {U32.to_nat(x) == n : Nat}) -> Position(n, U32.sub(x, 1)):
  match n:
    case 0n:
      Unit{}
    case 1n+ +p:
      le : N.le(1n, U32.to_nat(x)) = (%Equal.sym(Nat, U32.to_nat(x), 1n+p, pos) : N.le(1n, _); N.zero_le(p))
      %Equal.sym(Nat, U32.to_nat(U32.sub(x, 1)), Nat.sub(U32.to_nat(x), 1n), L.u32_sub_nat(x, 1, le)) : {_ == p : Nat}
      %Equal.sym(Nat, U32.to_nat(x), 1n+p, pos) : {Nat.sub(_, 1n) == p : Nat}
      N.sub_zero(p)

def merge.same(hit: Bool, +inside: Bool) -> {Bool.or(Bool.and(hit, True{}), Bool.and(inside, hit)) == hit : Bool}:
  match hit:
    case True{}:
      {==}
    case False{}:
      match inside:
        case True{}:
          {==}
        case False{}:
          {==}

def merge.miss(hit: Bool, +inside: Bool, +last: Bool) ->
    {Bool.or(Bool.and(hit, False{}), Bool.and(inside, last)) == Bool.and(inside, last) : Bool}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def assoc(+a: Bool, +b: Bool, +c: Bool) -> {Bool.or(Bool.or(a, b), c) == Bool.or(a, Bool.or(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def merge.if(hit: Bool, +inside: Bool, +i: R.Item, +x: U32, +c: U32, eq: {U32.is_eq(x, c) == hit : Bool}) ->
    {Bool.or(Bool.and(R.item.has(i, x), hit), Bool.and(inside, R.item.has(i, c))) == Bool.and(Bool.or(hit, inside), R.item.has(i, c)) : Bool}:
  match hit:
    case True{}:
      %Equal.sym(U32, x, c, T.word.eq(x, c, eq)) :
        {Bool.or(Bool.and(R.item.has(i, _), True{}), Bool.and(inside, R.item.has(i, c))) == R.item.has(i, c) : Bool}
      merge.same(R.item.has(i, c), inside)
    case False{}:
      merge.miss(R.item.has(i, x), inside, R.item.has(i, c))

def cover(+n: Nat, +x: U32, +c: U32, pos: {U32.to_nat(x) == n : Nat}) ->
    {Nat.is_lt(U32.to_nat(c), 1n+n) == Bool.or(U32.is_eq(x, c), Nat.is_lt(U32.to_nat(c), n)) : Bool}:
  %Equal.sym(Bool, U32.is_eq(x, c), Nat.is_eq(U32.to_nat(x), U32.to_nat(c)), L.u32_is_eq_nat(x, c)) :
    {Nat.is_lt(U32.to_nat(c), 1n+n) == Bool.or(_, Nat.is_lt(U32.to_nat(c), n)) : Bool}
  %Equal.sym(Nat, U32.to_nat(x), n, pos) :
    {Nat.is_lt(U32.to_nat(c), 1n+n) == Bool.or(Nat.is_eq(_, U32.to_nat(c)), Nat.is_lt(U32.to_nat(c), n)) : Bool}
  below.next(n, U32.to_nat(c))

def compose(+n: Nat, +x: U32, +c: U32, +i: R.Item, +old: Bool, pos: {U32.to_nat(x) == n : Nat}) ->
    {Bool.or(Bool.or(old, Bool.and(R.item.has(i, x), U32.is_eq(x, c))), Bool.and(Nat.is_lt(U32.to_nat(c), n), R.item.has(i, c))) ==
      Bool.or(old, Bool.and(Nat.is_lt(U32.to_nat(c), 1n+n), R.item.has(i, c))) : Bool}:
  +hit = U32.is_eq(x, c)
  +inside = Nat.is_lt(U32.to_nat(c), n)
  +added = Bool.and(R.item.has(i, x), hit)
  +tail = Bool.and(inside, R.item.has(i, c))
  %Equal.sym(Bool, Bool.or(Bool.or(old, added), tail), Bool.or(old, Bool.or(added, tail)), assoc(old, added, tail)) :
    {_ == Bool.or(old, Bool.and(Nat.is_lt(U32.to_nat(c), 1n+n), R.item.has(i, c))) : Bool}
  %Equal.sym(Bool, Bool.or(added, tail), Bool.and(Bool.or(hit, inside), R.item.has(i, c)), merge.if(hit, inside, i, x, c, {==})) :
    {Bool.or(old, _) == Bool.or(old, Bool.and(Nat.is_lt(U32.to_nat(c), 1n+n), R.item.has(i, c))) : Bool}
  %Equal.sym(Bool, Nat.is_lt(U32.to_nat(c), 1n+n), Bool.or(hit, inside), cover(n, x, c, pos)) :
    {Bool.or(old, Bool.and(Bool.or(hit, inside), R.item.has(i, c))) == Bool.or(old, Bool.and(_, R.item.has(i, c))) : Bool}
  {==}

def scan(+n: Nat, +x: U32, +c: U32, +i: R.Item, +a: R.Asc, +small: N.lt(U32.to_nat(c), 128n), +pos: Position(n, x)) ->
    {T.observe(c, R.item.scan(n, x, i, a)) == Bool.or(T.observe(c, a), Bool.and(Nat.is_lt(U32.to_nat(c), n), R.item.has(i, c))) : Bool}:
  match n:
    case 0n:
      %Equal.sym(Bool, Nat.is_lt(U32.to_nat(c), 0n), False{}, below.zero(U32.to_nat(c))) :
        {T.observe(c, a) == Bool.or(T.observe(c, a), Bool.and(_, R.item.has(i, c))) : Bool}
      Equal.sym(Bool, Bool.or(T.observe(c, a), False{}), T.observe(c, a), T.or.false(T.observe(c, a)))
    case 1n+p:
      +a2 = R.asc.bit(R.item.has(i, x), x, a)
      +x2 = U32.sub(x, 1)
      +prev = T.observe(c, a2)
      +added = Bool.or(T.observe(c, a), Bool.and(R.item.has(i, x), U32.is_eq(x, c)))
      +more = Bool.and(Nat.is_lt(U32.to_nat(c), p), R.item.has(i, c))
      +result = Bool.or(T.observe(c, a), Bool.and(Nat.is_lt(U32.to_nat(c), 1n+p), R.item.has(i, c)))
      %Equal.sym(Bool, T.observe(c, R.item.scan(p, x2, i, a2)), Bool.or(prev, more), scan(p, x2, c, i, a2, small, pred(p, x, pos))) : {_ == result : Bool}
      %Equal.sym(Bool, prev, added, T.write(R.item.has(i, x), x, c, a, small)) : {Bool.or(_, more) == result : Bool}
      compose(p, x, c, i, T.observe(c, a), pos)
