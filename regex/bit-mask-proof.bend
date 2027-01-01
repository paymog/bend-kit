import Base
import ./lead-bit-proof.bend as Bit
import ../bits/field-proof.bend as Field
import ../encoding/utf8-arithmetic-proof.bend as U
import bend-mathlib@0.8.0.0/nat.bend as N

def and.false(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def select.tail(flag: Bool, +d: Nat, +k: Nat) ->
    {WCon{False{}, Bool.pick(Word(d), flag, Field.power(d, k), Word.zero(d))} ==
      Bool.pick(Word(1n+d), flag, Field.power(1n+d, 1n+k), Word.zero(1n+d)) : Word(1n+d)}:
  match flag:
    case False{}:
      {==}
    case True{}:
      {==}

def select(+d: Nat, +k: Nat, +w: Word(d)) ->
    {Word.and(d, w, Field.power(d, k)) == Bool.pick(Word(d), Bit.bit(d, k, w), Field.power(d, k), Word.zero(d)) : Word(d)}:
  match d:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+ +p:
      match k w:
        case 0n WCon{False{}, +t}:
          %Equal.sym(Word(p), Word.and(p, t, Word.zero(p)), Word.zero(p), Bit.masked(p, t)) :
            {WCon{False{}, _} == Word.zero(1n+p) : Word(1n+p)}
          {==}
        case 0n WCon{True{}, +t}:
          %Equal.sym(Word(p), Word.and(p, t, Word.zero(p)), Word.zero(p), Bit.masked(p, t)) :
            {WCon{True{}, _} == Field.power(1n+p, 0n) : Word(1n+p)}
          {==}
        case 1n+ +j WCon{+h, +t}:
          %Equal.sym(Word(p), Word.and(p, t, Field.power(p, j)), Bool.pick(Word(p), Bit.bit(p, j, t), Field.power(p, j), Word.zero(p)), select(p, j, t)) :
            {WCon{Bool.and(h, False{}), _} == Bool.pick(Word(1n+p), Bit.bit(p, j, t), Field.power(1n+p, 1n+j), Word.zero(1n+p)) : Word(1n+p)}
          %Equal.sym(Bool, Bool.and(h, False{}), False{}, and.false(h)) :
            {WCon{_, Bool.pick(Word(p), Bit.bit(p, j, t), Field.power(p, j), Word.zero(p))} ==
              Bool.pick(Word(1n+p), Bit.bit(p, j, t), Field.power(1n+p, 1n+j), Word.zero(1n+p)) : Word(1n+p)}
          select.tail(Bit.bit(p, j, t), p, j)

def power.bit(d: Nat, +k: Nat, fits: N.lt(k, d)) -> {Bit.bit(d, k, Field.power(d, k)) == True{} : Bool}:
  match d:
    case 0n:
      Empty.absurd({False{} == True{} : Bool}, N.lt_zero(k)(fits))
    case 1n+p:
      match k:
        case 0n:
          {==}
        case 1n+j:
          power.bit(p, j, fits)

def power.nonzero(iszero: Bool, +k: Nat, fits: N.lt(k, 32n), eq: {U32.is_eq(U32{Field.power(32n, k)}, 0) == iszero : Bool}) ->
    {Bool.not(iszero) == True{} : Bool}:
  match iszero:
    case False{}:
      {==}
    case True{}:
      +w = Field.power(32n, k)
      +e = U.eq.word(U32{w}, 0, eq)
      nope : {False{} == True{} : Bool} = (
        %Bit.zero(32n, k) : {_ == True{} : Bool}
        %e : {Bit.bit(32n, k, Bit.word(_)) == True{} : Bool}
        power.bit(32n, k, fits))
      nope

def selected(bit: Bool, +k: Nat, fits: N.lt(k, 32n)) ->
    {U32.is_ne(U32{Bool.pick(Word(32n), bit, Field.power(32n, k), Word.zero(32n))}, 0) == bit : Bool}:
  match bit:
    case False{}:
      {==}
    case True{}:
      power.nonzero(U32.is_eq(U32{Field.power(32n, k)}, 0), k, fits, {==})

# A generated Bit mask tests exactly its instruction's PC.
def live(+cur: U32, +k: Nat, fits: N.lt(k, 32n)) ->
    {U32.is_ne(U32.and(cur, U32.shln(1, k)), 0) == Bit.bit(32n, k, Bit.word(cur)) : Bool}:
  match cur:
    case U32{+w}:
      %Equal.sym(U32, U32.shln(1, k), U32{Field.power(32n, k)}, Field.shln_one(k)) :
        {U32.is_ne(U32.and(U32{w}, _), 0) == Bit.bit(32n, k, w) : Bool}
      %Equal.sym(Word(32n), Word.and(32n, w, Field.power(32n, k)),
        Bool.pick(Word(32n), Bit.bit(32n, k, w), Field.power(32n, k), Word.zero(32n)), select(32n, k, w)) :
        {U32.is_ne(U32{_}, 0) == Bit.bit(32n, k, w) : Bool}
      selected(Bit.bit(32n, k, w), k, fits)
