import Base
import ./regex.bend as R
import ./byte-prior-proof.bend as Prior
import ./byte-pike-idle-proof.bend as Idle
import ./byte-pike-run-proof.bend as Input
import ./dfa-step-proof.bend as Dfa
import ./utf8-aligned-proof.bend as Align
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/bool.bend as B

# DbKind reads one raw predecessor byte. For wide scalars a continuation
# byte is enough: neither the original scalar nor its stand-in is a word char.
def kind(+wb: Bool, +pb: U32) -> U32:
  Bool.pick(U32, U32.is_lt(pb, 128), R.dk.of(wb, pb), 1)

def no.word(wb: Bool, +c: U32, no: {R.is_word(c) == False{} : Bool}) -> {R.dk.of(wb, c) == 1 : U32}:
  match wb:
    case True{}:
      %Equal.sym(Bool, R.is_word(c), False{}, no) : {Bool.pick(U32, _, 2, 1) == 1 : U32}
      {==}
    case False{}:
      {==}

def word.kind(+wb: Bool, +a: U32, +c: U32, same: {R.is_word(a) == R.is_word(c) : Bool}) -> {R.dk.of(wb, a) == R.dk.of(wb, c) : U32}:
  Equal.cong(Bool, U32, h => Bool.pick(U32, wb && h, 2, 1), R.is_word(a), R.is_word(c), same)

def kind.live(low: Bool, +wb: Bool, +b: U32, +c: U32, watch: {U32.is_lt(b, 128) == low : Bool},
    same: Dfa.context(Some{Chr{Bool.pick(U32, low, b, 65533)}}, Some{Chr{c}})) -> {kind(wb, b) == R.dk.of(wb, c) : U32}:
  match low:
    case True{}:
      (_, word) = same
      %Equal.sym(Bool, U32.is_lt(b, 128), True{}, watch) : {Bool.pick(U32, _, R.dk.of(wb, b), 1) == R.dk.of(wb, c) : U32}
      word.kind(wb, b, c, word)
    case False{}:
      (_, word) = same
      %Equal.sym(Bool, U32.is_lt(b, 128), False{}, watch) : {Bool.pick(U32, _, R.dk.of(wb, b), 1) == R.dk.of(wb, c) : U32}
      Equal.sym(U32, R.dk.of(wb, c), 1, no.word(wb, c, Equal.sym(Bool, False{}, R.is_word(c), word)))

def checked(zero: Bool, +wb: Bool, +b: U32, +c: U32,
    same: Dfa.context(Prior.prev.char(zero, b), Some{Chr{c}})) -> {kind(wb, b) == R.dk.of(wb, c) : U32}:
  match zero:
    case True{}:
      (bad, _) = same
      Empty.absurd({kind(wb, b) == R.dk.of(wb, c) : U32}, B.true_ne_false()(bad))
    case False{}:
      kind.live(U32.is_lt(b, 128), wb, b, c, {==}, same)

def encoded(+src: Input.Source, +wb: Bool, +p: U32, +i: U32, +s: String, +c: U32,
    bounds: Input.Bound(src), pos: Idle.Position(Input.source.whole(src), s, p, i, c)) ->
    {kind(wb, Prior.prev.raw(Idle.tree(Input.source.whole(src)), i)) == R.dk.of(wb, c) : U32}:
  Input.Source{+whole, _, +limit} = src
  (fit, (bytes, _)) = bounds
  (+pre, (split, (_, at))) = pos
  +j = Align.byte.pos(Idle.prefix(pre, c))
  +t = Idle.tree(whole)
  %Equal.sym(U32, i, j, at) : {kind(wb, Prior.prev.raw(t, _)) == R.dk.of(wb, c) : U32}
  checked(U32.is_eq(j, 0), wb, Prior.prev.raw(t, j), c, Prior.context.encoded(pre, c, s, whole, limit, fit, bytes, split))
