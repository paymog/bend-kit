import Base
import ./crc-reference.bend as Ref

# Four-input rearrangement used when both low bits select the polynomial.
def regroup(a: Bool, b: Bool, c: Bool, d: Bool) ->
    {Bool.xor(Bool.xor(a, b), Bool.xor(c, d)) == Bool.xor(Bool.xor(a, c), Bool.xor(b, d)) : Bool}:
  match a b c d:
    case False{} False{} False{} _: {==}
    case False{} False{} True{} _: {==}
    case False{} True{} False{} False{}: {==}
    case False{} True{} False{} True{}: {==}
    case False{} True{} True{} False{}: {==}
    case False{} True{} True{} True{}: {==}
    case True{} False{} False{} False{}: {==}
    case True{} False{} False{} True{}: {==}
    case True{} False{} True{} False{}: {==}
    case True{} False{} True{} True{}: {==}
    case True{} True{} False{} False{}: {==}
    case True{} True{} False{} True{}: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}: {==}

def word_regroup(+n: Nat, +a: Word(n), +b: Word(n), +c: Word(n), +d: Word(n)) ->
    {Word.xor(n, Word.xor(n, a, b), Word.xor(n, c, d)) == Word.xor(n, Word.xor(n, a, c), Word.xor(n, b, d)) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n+p:
      match a b c d:
        case WCon{+a0, +at} WCon{+b0, +bt} WCon{+c0, +ct} WCon{+d0, +dt}:
          +ab = Bool.xor(Bool.xor(a0, b0), Bool.xor(c0, d0))
          +t = Word.xor(p, Word.xor(p, at, bt), Word.xor(p, ct, dt))
          +u = Word.xor(p, Word.xor(p, at, ct), Word.xor(p, bt, dt))
          %regroup(a0, b0, c0, d0) : {WCon{ab, t} == WCon{_, u} : Word(n)}
          %word_regroup(p, at, bt, ct, dt) : {WCon{ab, t} == WCon{ab, _} : Word(n)}
          {==}

def xor0(a: Bool) -> {Bool.xor(a, False{}) == a : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def word_xor0(n: Nat, w: Word(n)) -> {Word.xor(n, w, Word.zero(n)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{+b, +tail}:
          %xor0(b) : {Word.xor(1n+p, w, Word.zero(1n+p)) == WCon{_, tail} : Word(1n+p)}
          %word_xor0(p, tail) : {Word.xor(1n+p, w, Word.zero(1n+p)) == WCon{Bool.xor(b, False{}), _} : Word(1n+p)}
          {==}

def pad_xor(n: Nat, +a: Word(n), +b: Word(n)) ->
    {Word.shr.pad(n, Word.xor(n, a, b)) == Word.xor(1n+n, Word.shr.pad(n, a), Word.shr.pad(n, b)) : Word(1n+n)}:
  match n:
    case 0n: {==}
    case 1n+p:
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          %pad_xor(p, at, bt) : {Word.shr.pad(1n+p, Word.xor(1n+p, a, b)) == WCon{Bool.xor(x, y), _} : Word(2n+p)}
          {==}

def feedback(b: Bool) -> Word(32n):
  match b:
    case False{}: Word.zero(32n)
    case True{}: Ref.poly()

def feedback_xor(a: Bool, b: Bool) -> {feedback(Bool.xor(a, b)) == Word.xor(32n, feedback(a), feedback(b)) : Word(32n)}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def step_feedback(b: Bool, +t: Word(31n)) ->
    {Ref.step(WCon{b, t}) == Word.xor(32n, Word.shr.pad(31n, t), feedback(b)) : Word(32n)}:
  match b:
    case False{}: Equal.sym(Word(32n), Word.xor(32n, Word.shr.pad(31n, t), Word.zero(32n)), Word.shr.pad(31n, t), word_xor0(32n, Word.shr.pad(31n, t)))
    case True{}: {==}

def step_xor(+a: Word(32n), +b: Word(32n)) -> {Ref.step(Word.xor(32n, a, b)) == Word.xor(32n, Ref.step(a), Ref.step(b)) : Word(32n)}:
  match a b:
    case WCon{+x, +at} WCon{+y, +bt}:
      +p = Word.shr.pad(31n, at)
      +q = Word.shr.pad(31n, bt)
      %Equal.sym(Word(32n), Ref.step(a), Word.xor(32n, p, feedback(x)), step_feedback(x, at)) :
        {Ref.step(Word.xor(32n, a, b)) == Word.xor(32n, _, Ref.step(b)) : Word(32n)}
      %Equal.sym(Word(32n), Ref.step(b), Word.xor(32n, q, feedback(y)), step_feedback(y, bt)) :
        {Ref.step(Word.xor(32n, a, b)) == Word.xor(32n, Word.xor(32n, p, feedback(x)), _) : Word(32n)}
      %Equal.sym(Word(32n), Ref.step(Word.xor(32n, a, b)), Word.xor(32n, Word.shr.pad(31n, Word.xor(31n, at, bt)), feedback(Bool.xor(x, y))), step_feedback(Bool.xor(x, y), Word.xor(31n, at, bt))) :
        {_ == Word.xor(32n, Word.xor(32n, p, feedback(x)), Word.xor(32n, q, feedback(y))) : Word(32n)}
      %Equal.sym(Word(32n), Word.shr.pad(31n, Word.xor(31n, at, bt)), Word.xor(32n, p, q), pad_xor(31n, at, bt)) :
        {Word.xor(32n, _, feedback(Bool.xor(x, y))) == Word.xor(32n, Word.xor(32n, p, feedback(x)), Word.xor(32n, q, feedback(y))) : Word(32n)}
      %Equal.sym(Word(32n), feedback(Bool.xor(x, y)), Word.xor(32n, feedback(x), feedback(y)), feedback_xor(x, y)) :
        {Word.xor(32n, Word.xor(32n, p, q), _) == Word.xor(32n, Word.xor(32n, p, feedback(x)), Word.xor(32n, q, feedback(y))) : Word(32n)}
      word_regroup(32n, p, q, feedback(x), feedback(y))

def advance_xor(n: Nat, +a: Word(32n), +b: Word(32n)) ->
    {Ref.advance(n, Word.xor(32n, a, b)) == Word.xor(32n, Ref.advance(n, a), Ref.advance(n, b)) : Word(32n)}:
  match n:
    case 0n: {==}
    case 1n+p:
      %Equal.sym(Word(32n), Ref.step(Word.xor(32n, a, b)), Word.xor(32n, Ref.step(a), Ref.step(b)), step_xor(a, b)) :
        {Ref.advance(p, _) == Word.xor(32n, Ref.advance(p, Ref.step(a)), Ref.advance(p, Ref.step(b))) : Word(32n)}
      advance_xor(p, Ref.step(a), Ref.step(b))

def advance_add(first: Nat, +rest: Nat, +w: Word(32n)) ->
    {Ref.advance(Nat.add(first, rest), w) == Ref.advance(rest, Ref.advance(first, w)) : Word(32n)}:
  match first:
    case 0n: {==}
    case 1n+p: advance_add(p, rest, Ref.step(w))

def assoc_bit(a: Bool, b: Bool, c: Bool) -> {Bool.xor(Bool.xor(a, b), c) == Bool.xor(a, Bool.xor(b, c)) : Bool}:
  match a b c:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def assoc(n: Nat, +a: Word(n), +b: Word(n), +c: Word(n)) ->
    {Word.xor(n, Word.xor(n, a, b), c) == Word.xor(n, a, Word.xor(n, b, c)) : Word(n)}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      match a b c:
        case WCon{+x, +xs} WCon{+y, +ys} WCon{+z, +zs}:
          +h = Bool.xor(Bool.xor(x, y), z)
          +t = Word.xor(p, Word.xor(p, xs, ys), zs)
          %assoc_bit(x, y, z) : {WCon{h, t} == WCon{_, Word.xor(p, xs, Word.xor(p, ys, zs))} : Word(n)}
          %assoc(p, xs, ys, zs) : {WCon{h, t} == WCon{h, _} : Word(n)}
          {==}

def advance_zero(n: Nat) -> {Ref.advance(n, Word.zero(32n)) == Word.zero(32n) : Word(32n)}:
  match n:
    case 0n: {==}
    case 1n+p: advance_zero(p)
