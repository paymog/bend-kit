import Base
import ./hpack-prefix-proof.bend as Prefix
import ../bits/field-proof.bend as Bits

def head(+rem: U32, +more: Bool) -> U32:
  U32.or(U32.and(rem, 127), Bool.pick(U32, more, 128, 0))

def high.zero(+d: Nat, +k: Nat, +w: Word(d)) ->
    {Word.and(d, Bits.low(d, k, w), Bits.power(d, k)) == Word.zero(d) : Word(d)}:
  match d:
    case 0n: {==}
    case 1n+ +p:
      match k:
        case 0n: Bits.zero_and(1n+p, Bits.power(1n+p, 0n))
        case 1n+ +q:
          match w:
            case WCon{+x, +t}:
              %Bits.and_false(x) : {WCon{Bool.and(x, False{}), Word.and(p, Bits.low(p, q, t), Bits.power(p, q))} == WCon{_, Word.zero(p)} : Word(1n+p)}
              %high.zero(p, q, t) : {WCon{Bool.and(x, False{}), Word.and(p, Bits.low(p, q, t), Bits.power(p, q))} == WCon{Bool.and(x, False{}), _} : Word(1n+p)}
              {==}

def digit.high.zero(+rem: U32) -> {U32.and(U32.and(rem, 127), 128) == 0 : U32}:
  match rem:
    case U32{+w}:
      %Equal.sym(U32, U32.and(U32{w}, 127), U32{Bits.low(32n, 7n, w)}, Bits.and_mask_word(U32{w}, 7)) :
        {U32.and(_, 128) == 0 : U32}
      Equal.cong(Word(32n), U32, x => U32{x}, Word.and(32n, Bits.low(32n, 7n, w), Bits.power(32n, 7n)), Word.zero(32n), high.zero(32n, 7n, w))

def digit.mask(+rem: U32) -> {U32.and(U32.and(rem, 127), 127) == U32.and(rem, 127) : U32}:
  Bits.and_mask_small(U32.and(rem, 127), 7, {==}, Bits.mask_lt(rem, 7))

def tag.low(+more: Bool) -> {U32.and(Bool.pick(U32, more, 128, 0), 127) == 0 : U32}:
  match more:
    case False{}: {==}
    case True{}: {==}

def digit(+more: Bool, +rem: U32) -> {U32.and(head(rem, more), 127) == U32.and(rem, 127) : U32}:
  +p = U32.and(rem, 127)
  +m = Bool.pick(U32, more, 128, 0)
  %Equal.sym(U32, U32.or(p, m), U32.or(m, p), Bits.u32_or_comm(p, m)) : {U32.and(_, 127) == p : U32}
  Prefix.masked(m, p, 127, tag.low(more), digit.mask(rem))

def tag.high(+more: Bool) -> {U32.and(Bool.pick(U32, more, 128, 0), 128) == Bool.pick(U32, more, 128, 0) : U32}:
  match more:
    case False{}: {==}
    case True{}: {==}

def tag.cont(+more: Bool) -> {U32.is_ne(Bool.pick(U32, more, 128, 0), 0) == more : Bool}:
  match more:
    case False{}: {==}
    case True{}: {==}

def cont(+more: Bool, +rem: U32) -> {U32.is_ne(U32.and(head(rem, more), 128), 0) == more : Bool}:
  +p = U32.and(rem, 127)
  +m = Bool.pick(U32, more, 128, 0)
  %Equal.sym(U32, U32.and(head(rem, more), 128), m, Prefix.masked(p, m, 128, digit.high.zero(rem), tag.high(more))) :
    {U32.is_ne(_, 0) == more : Bool}
  tag.cont(more)
