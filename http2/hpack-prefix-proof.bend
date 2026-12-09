import Base
import ./hpack.bend as Hp
import ../bits/field-proof.bend as Bits
import ../bytes/decimal-proof.bend as Decimal
import bend-mathlib@0.8.0.0/bool.bend as MBool

def distribute.bit(+a: Bool, +b: Bool, +m: Bool) ->
    {Bool.and(Bool.or(a, b), m) == Bool.or(Bool.and(a, m), Bool.and(b, m)) : Bool}:
  match a b m:
    case True{} True{} True{}: {==}
    case True{} False{} True{}: {==}
    case False{} True{} True{}: {==}
    case False{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} False{} False{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} False{}: {==}

def distribute.word(+d: Nat, +a: Word(d), +b: Word(d), +m: Word(d)) ->
    {Word.and(d, Word.or(d, a, b), m) == Word.or(d, Word.and(d, a, m), Word.and(d, b, m)) : Word(d)}:
  match d:
    case 0n: {==}
    case 1n+ +p:
      match a b m:
        case WCon{+x, +xs} WCon{+y, +ys} WCon{+z, +zs}:
          %distribute.bit(x, y, z) : {WCon{Bool.and(Bool.or(x, y), z), Word.and(p, Word.or(p, xs, ys), zs)} == WCon{_, Word.or(p, Word.and(p, xs, zs), Word.and(p, ys, zs))} : Word(1n+p)}
          %distribute.word(p, xs, ys, zs) : {WCon{Bool.and(Bool.or(x, y), z), Word.and(p, Word.or(p, xs, ys), zs)} == WCon{Bool.and(Bool.or(x, y), z), _} : Word(1n+p)}
          {==}

def distribute(+a: U32, +b: U32, +m: U32) ->
    {U32.and(U32.or(a, b), m) == U32.or(U32.and(a, m), U32.and(b, m)) : U32}:
  match a b m:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.or(32n, x, y), z), Word.or(32n, Word.and(32n, x, z), Word.and(32n, y, z)), distribute.word(32n, x, y, z))

def masked(+prefix: U32, +part: U32, +mask: U32, p: {U32.and(prefix, mask) == 0 : U32}, v: {U32.and(part, mask) == part : U32}) ->
    {U32.and(U32.or(prefix, part), mask) == part : U32}:
  %Equal.sym(U32, U32.and(U32.or(prefix, part), mask), U32.or(U32.and(prefix, mask), U32.and(part, mask)), distribute(prefix, part, mask)) : {_ == part : U32}
  %Equal.sym(U32, U32.and(prefix, mask), 0, p) : {U32.or(_, U32.and(part, mask)) == part : U32}
  %Equal.sym(U32, U32.and(part, mask), part, v) : {U32.or(0, _) == part : U32}
  Bits.u32_zero_or(part)

def less.not_equal(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: Empty.absurd({True{} == False{} : Bool}, MBool.false_ne_true()(h))
    case GT{}: Empty.absurd({False{} == False{} : Bool}, MBool.false_ne_true()(h))

def small(+prefix: U32, +part: U32, +mask: U32, -c: Hp.Cursor, fits: {U32.is_lt(part, mask) == True{} : Bool},
    low: {U32.and(U32.or(prefix, part), mask) == part : U32}) ->
    {Hp.integer.after(U32.or(prefix, part), mask, c) == Some{(c, part)} : Maybe<&1, Hp.Cursor & U32>}:
  %Equal.sym(U32, U32.and(U32.or(prefix, part), mask), part, low) :
    {Hp.integer.more(U32.is_eq(_, mask), c, _) == Some{(c, part)} : Maybe<&1, Hp.Cursor & U32>}
  %Equal.sym(Bool, U32.is_eq(part, mask), False{}, less.not_equal(U32.cmp(part, mask), fits)) :
    {Hp.integer.more(_, c, part) == Some{(c, part)} : Maybe<&1, Hp.Cursor & U32>}
  {==}

def full(+prefix: U32, +mask: U32, -c: Hp.Cursor,
    low: {U32.and(U32.or(prefix, mask), mask) == mask : U32}) ->
    {Hp.integer.after(U32.or(prefix, mask), mask, c) == Hp.integer.done(5n, True{}, c, 0, mask) : Maybe<&1, Hp.Cursor & U32>}:
  %Equal.sym(U32, U32.and(U32.or(prefix, mask), mask), mask, low) :
    {Hp.integer.more(U32.is_eq(_, mask), c, _) == Hp.integer.done(5n, True{}, c, 0, mask) : Maybe<&1, Hp.Cursor & U32>}
  %Equal.sym(Bool, U32.is_eq(mask, mask), True{}, Decimal.eq_refl(mask)) :
    {Hp.integer.more(_, c, mask) == Hp.integer.done(5n, True{}, c, 0, mask) : Maybe<&1, Hp.Cursor & U32>}
  {==}
