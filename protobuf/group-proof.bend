import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ./protobuf.bend as P
import ./depth-proof.bend as D
import ../bytes/word-proof.bend as W
import ../bits/field-proof.bend as Bits

# Each saved depth is one more than its child's remaining allowance.
def chain(+root: Nat, +depth: Nat, frames: List<&1, P.Frame>) -> Type:
  match frames:
    case Nil{}:
      {root == depth : Nat}
    case Con{P.Frame{n, fs, +parent}, tail}:
      {parent == 1n+depth : Nat} & D.within(parent, fs) & chain(root, parent, tail)

def safe(+root: Nat, state: P.DecodeState) -> Type:
  P.DecodeState{empty, c, +depth, frames, fs} = state
  chain(root, depth, frames) & D.within(depth, fs)

def step_safe(+root: Nat, r: Result<&2, &1, P.Error, P.DecodeState>) -> Type:
  match r:
    case Fail{e}:
      Unit
    case Done{st}:
      safe(root, st)

def established(+root: Nat, c: B.Cursor, +depth: Nat, -frames: List<&1, P.Frame>, -fs: List<&1, P.Field>,
    ch: chain(root, depth, frames), fit: D.within(depth, fs)) -> safe(root, P.decode.state(c, depth, frames, fs)):
  B.Cursor{b, pos, start, end} = c
  (ch, fit)

def nil(depth: Nat) -> D.within(depth, Nil{}):
  match depth:
    case 0n:
      Unit{}
    case 1n+p:
      Unit{}

def open_group(depth: Nat, +root: Nat, c: B.Cursor, -frames: List<&1, P.Frame>, -fs: List<&1, P.Field>, +n: U32,
    ch: chain(root, depth, frames), fit: D.within(depth, fs)) ->
    step_safe(root, P.decode.step.kind(3, c, depth, frames, fs, n)):
  match depth:
    case 0n:
      Unit{}
    case 1n+ +p:
      established(root, c, p, Con{P.Frame{n, fs, 1n+p}, frames}, Nil{}, ({==}, fit, ch), nil(p))

def pop(+depth: Nat, +root: Nat, c: B.Cursor, +n: U32, -outer: List<&1, P.Field>, -tail: List<&1, P.Frame>, fs: List<&1, P.Field>,
    fit: D.within(depth, fs), out: D.within(1n+depth, outer), ch: chain(root, 1n+depth, tail)) ->
    step_safe(root, P.decode.step.close(True{}, c, n, outer, 1n+depth, tail, fs)):
  established(root, c, 1n+depth, tail, Con{P.Field{n, P.Group{List.reverse(&1, P.Field, fs)}}, outer}, ch,
    (D.reversed(fs, depth, Nil{}, fit, nil(depth)), out))

def close_at(+root: Nat, +depth: Nat, +parent: Nat, c: B.Cursor, +n: U32,
    -outer: List<&1, P.Field>, -tail: List<&1, P.Frame>, fs: List<&1, P.Field>,
    fit: D.within(depth, fs), eq: {parent == 1n+depth : Nat},
    out: D.within(parent, outer), rest: chain(root, parent, tail)) ->
    step_safe(root, P.decode.step.close(True{}, c, n, outer, parent, tail, fs)):
  prove : D.within(parent, outer) -> chain(root, parent, tail) -> step_safe(root, P.decode.step.close(True{}, c, n, outer, parent, tail, fs)) =
    %Equal.sym(Nat, parent, 1n+depth, eq) :
      D.within(_, outer) -> chain(root, _, tail) -> step_safe(root, P.decode.step.close(True{}, c, n, outer, _, tail, fs))
    a => b => pop(depth, root, c, n, outer, tail, fs, fit, a, b)
  prove(out, rest)

def close(ok: Bool, +root: Nat, +depth: Nat, +parent: Nat, c: B.Cursor, +n: U32,
    -outer: List<&1, P.Field>, -tail: List<&1, P.Frame>, fs: List<&1, P.Field>, fit: D.within(depth, fs),
    top: {parent == 1n+depth : Nat} & D.within(parent, outer) & chain(root, parent, tail)) ->
    step_safe(root, P.decode.step.close(ok, c, n, outer, parent, tail, fs)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      (eq, out, rest) = top
      close_at(root, depth, parent, c, n, outer, tail, fs, fit, eq, out, rest)

def close_group(frames: List<&1, P.Frame>, +root: Nat, +depth: Nat, c: B.Cursor, +n: U32, fs: List<&1, P.Field>,
    ch: chain(root, depth, frames), fit: D.within(depth, fs)) ->
    step_safe(root, P.decode.step.kind(4, c, depth, frames, fs, n)):
  match frames:
    case Nil{}:
      Unit{}
    case Con{P.Frame{expected, outer, parent}, tail}:
      close(U32.is_eq(n, expected), root, depth, parent, c, n, outer, tail, fs, fit, ch)

def lift_value(~A: Type, ~wrap: (B.Cursor & A) -> Result<&2, &1, P.Error, B.Cursor & P.Value>, r: Result<&2, &1, P.Error, B.Cursor & A>) -> Result<&2, &1, P.Error, B.Cursor & P.Value>:
  do Result<&2, &1, P.Error, B.Cursor & P.Value>:
    pair : B.Cursor & A <- r
    wrap(pair)

def with_value(~A: Type, ~wrap: (B.Cursor & A) -> Result<&2, &1, P.Error, B.Cursor & P.Value>, r: Result<&2, &1, P.Error, B.Cursor & A>,
    depth: Nat, frames: List<&1, P.Frame>, fs: List<&1, P.Field>, n: U32) -> Result<&2, &1, P.Error, P.DecodeState>:
  do Result<&2, &1, P.Error, P.DecodeState>:
    v : B.Cursor & P.Value <- lift_value(~A, ~wrap, r)
    P.decode.step.value(depth, frames, fs, n, v)

def keep_value(~A: Type, ~wrap: A -> P.Value, ~convert: (B.Cursor & A) -> Result<&2, &1, P.Error, B.Cursor & P.Value>,
    r: Result<&2, &1, P.Error, B.Cursor & A>,
    +root: Nat, +depth: Nat, -frames: List<&1, P.Frame>, -fs: List<&1, P.Field>, +n: U32,
    ch: chain(root, depth, frames), fit: D.within(depth, fs),
    proof: @-v: A -> D.within_value(wrap(v), depth),
    exact: @-c: B.Cursor -> @-v: A -> {convert((c, v)) == Done{(c, wrap(v))} : Result<&2, &1, P.Error, B.Cursor & P.Value>}) ->
    step_safe(root, with_value(~A, ~convert, r, depth, frames, fs, n)):
  match r:
    case Fail{e}:
      Unit{}
    case Done{(c, v)}:
      %Equal.sym(Result<&2, &1, P.Error, B.Cursor & P.Value>, convert((c, v)), Done{(c, wrap(v))}, exact(c, v)) :
        step_safe(root, Result.bind(&2, &1, P.Error, B.Cursor & P.Value, P.DecodeState, _, r => P.decode.step.value(depth, frames, fs, n, r)))
      established(root, c, depth, frames, Con{P.Field{n, wrap(v)}, fs}, ch,
        D.cons(depth, P.Field{n, wrap(v)}, fs, proof(v), fit))

def low_kind(+a: Bool, +b: Bool, +c: Bool) -> U32:
  U32{WCon{a, WCon{b, WCon{c, Word.zero(29n)}}}}

def masked_kind(+a: Bool, +b: Bool, +c: Bool, +tail: Word(29n)) ->
    {U32.and(U32{WCon{a, WCon{b, WCon{c, tail}}}}, 7) == low_kind(a, b, c) : U32}:
  %Equal.sym(Word(29n), Word.and(29n, tail, Word.zero(29n)), Word.zero(29n), W.word_and_zero(29n, tail)) :
    {U32{WCon{Bool.and(a, True{}), WCon{Bool.and(b, True{}), WCon{Bool.and(c, True{}), _}}}} == low_kind(a, b, c) : U32}
  %Equal.sym(Bool, Bool.and(a, True{}), a, Bits.and_true(a)) : {U32{WCon{_, WCon{Bool.and(b, True{}), WCon{Bool.and(c, True{}), Word.zero(29n)}}}} == low_kind(a, b, c) : U32}
  %Equal.sym(Bool, Bool.and(b, True{}), b, Bits.and_true(b)) : {U32{WCon{a, WCon{_, WCon{Bool.and(c, True{}), Word.zero(29n)}}}} == low_kind(a, b, c) : U32}
  %Equal.sym(Bool, Bool.and(c, True{}), c, Bits.and_true(c)) : {U32{WCon{a, WCon{b, WCon{_, Word.zero(29n)}}}} == low_kind(a, b, c) : U32}
  {==}

def kind(a: Bool, b: Bool, c: Bool, +root: Nat, +depth: Nat, cur: B.Cursor, +n: U32,
    frames: List<&1, P.Frame>, fs: List<&1, P.Field>,
    ch: chain(root, depth, frames), fit: D.within(depth, fs)) ->
    step_safe(root, P.decode.step.kind(low_kind(a, b, c), cur, depth, frames, fs, n)):
  match a b c:
    case False{} False{} False{}:
      keep_value(~P.Word64, ~v => P.Varint{v}, ~P.read_value.varint, P.read_varint(cur), root, depth, frames, fs, n, ch, fit, v => Unit{}, c => v => {==})
    case True{} False{} False{}:
      keep_value(~P.Word64, ~v => P.Fixed64{v}, ~P.read_value.fixed64, P.read64(cur), root, depth, frames, fs, n, ch, fit, v => Unit{}, c => v => {==})
    case False{} True{} False{}:
      keep_value(~B.Bytes, ~v => P.Blob{v}, ~P.read_value.blob, P.read_blob(cur), root, depth, frames, fs, n, ch, fit, v => Unit{}, c => v => {==})
    case True{} True{} False{}:
      open_group(depth, root, cur, frames, fs, n, ch, fit)
    case False{} False{} True{}:
      close_group(frames, root, depth, cur, n, fs, ch, fit)
    case True{} False{} True{}:
      keep_value(~U32, ~v => P.Fixed32{v}, ~P.read_value.fixed32, P.read32(cur), root, depth, frames, fs, n, ch, fit, v => Unit{}, c => v => {==})
    case False{} True{} True{}:
      Unit{}
    case True{} True{} True{}:
      Unit{}

def masked(lo: U32, +root: Nat, +depth: Nat, cur: B.Cursor, +n: U32,
    frames: List<&1, P.Frame>, fs: List<&1, P.Field>,
    ch: chain(root, depth, frames), fit: D.within(depth, fs)) ->
    step_safe(root, P.decode.step.kind(U32.and(lo, 7), cur, depth, frames, fs, n)):
  U32{WCon{+a, WCon{+b, WCon{+c, +tail}}}} = lo
  %Equal.sym(U32, U32.and(U32{WCon{a, WCon{b, WCon{c, tail}}}}, 7), low_kind(a, b, c), masked_kind(a, b, c, tail)) :
    step_safe(root, P.decode.step.kind(_, cur, depth, frames, fs, n))
  kind(a, b, c, root, depth, cur, n, frames, fs, ch, fit)

def valid(ok: Bool, lo: U32, +root: Nat, +depth: Nat, cur: B.Cursor, +n: U32,
    frames: List<&1, P.Frame>, fs: List<&1, P.Field>,
    ch: chain(root, depth, frames), fit: D.within(depth, fs)) ->
    step_safe(root, P.decode.step.valid(ok, U32.and(lo, 7), cur, depth, frames, fs, n)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      masked(lo, root, depth, cur, n, frames, fs, ch, fit)

def tag_read(r: Result<&2, &1, P.Error, B.Cursor & P.Word64>, depth: Nat, frames: List<&1, P.Frame>, fs: List<&1, P.Field>) ->
    Result<&2, &1, P.Error, P.DecodeState>:
  do Result<&2, &1, P.Error, P.DecodeState>:
    tag : B.Cursor & P.Word64 <- r
    P.decode.step.tag(depth, frames, fs, tag)

def step(r: Result<&2, &1, P.Error, B.Cursor & P.Word64>, +root: Nat, +depth: Nat,
    frames: List<&1, P.Frame>, fs: List<&1, P.Field>, ch: chain(root, depth, frames), fit: D.within(depth, fs)) ->
    step_safe(root, tag_read(r, depth, frames, fs)):
  match r:
    case Fail{e}:
      Unit{}
    case Done{(c, P.Word64{hi, +lo})}:
      +n = U32.shrn(lo, 3n)
      valid(Bool.and(U32.is_zero(hi), P.valid_number(n)), lo, root, depth, c, n, frames, fs, ch, fit)
