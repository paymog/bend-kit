import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ./protobuf.bend as P
import ./state-view-proof.bend as V
import ./decode-depth-proof.bend as D
import ./group-proof.bend as G

type Fault is Data:
  OpenAtEnd{}
  ExtraClose{tag: U32}
  DeepOpen{tag: U32}

def error(f: Fault) -> P.Error:
  match f:
    case OpenAtEnd{}: P.Incomplete{}
    case ExtraClose{tag}: P.Malformed{}
    case DeepOpen{tag}: P.Limit{}

def number(tag: U32) -> U32:
  U32.shrn(tag, 3n)

def Tag(-c: B.Cursor, +tag: U32, +kind: U32) -> Type:
  &after: B.Cursor ->
    {P.read_varint32(c) == Done{(after, P.Word64{0, tag})} : Result<&2, &1, P.Error, B.Cursor & P.Word64>} &
    {P.valid_number(number(tag)) == True{} : Bool} & {U32.and(tag, 7) == kind : U32}

def wrong_close(frames: List<&1, P.Frame>, +n: U32) -> Type:
  match frames:
    case Nil{}: Unit
    case Con{P.Frame{expected, out, d}, t}: {U32.is_eq(n, expected) == False{} : Bool}

def nonempty(frames: List<&1, P.Frame>) -> Type:
  match frames:
    case Nil{}: Empty
    case Con{h, t}: Unit

def fault(f: Fault, s: P.DecodeState) -> Type:
  match f s:
    case OpenAtEnd{} P.DecodeState{True{}, c, d, stk, fs}:
      nonempty(stk)
    case ExtraClose{+tag} P.DecodeState{False{}, c, d, stk, fs}:
      Tag(c, tag, 4) & wrong_close(stk, number(tag))
    case DeepOpen{tag} P.DecodeState{False{}, c, 0n, stk, fs}:
      Tag(c, tag, 3)
    case _ _:
      Empty

def open_limit(+fuel: Nat, -c: B.Cursor, +tag: U32, -stk: List<&1, P.Frame>, -fs: List<&1, P.Field>, h: Tag(c, tag, 3)) ->
    {P.decode.go(1n+fuel, P.DecodeState{False{}, c, 0n, stk, fs}) == Fail{P.Limit{}} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  (after, (read, (valid, kind))) = h
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & P.Word64>, P.read_varint32(c), Done{(after, P.Word64{0, tag})}, read) :
    {D.run(fuel, G.tag_read(_, 0n, stk, fs)) == Fail{P.Limit{}} : Result<&2, &1, P.Error, List<&1, P.Field>>}
  %Equal.sym(Bool, P.valid_number(number(tag)), True{}, valid) :
    {D.run(fuel, P.decode.step.valid(_, U32.and(tag, 7), after, 0n, stk, fs, number(tag))) == Fail{P.Limit{}} : Result<&2, &1, P.Error, List<&1, P.Field>>}
  %Equal.sym(U32, U32.and(tag, 7), 3, kind) :
    {D.run(fuel, P.decode.step.kind(_, after, 0n, stk, fs, number(tag))) == Fail{P.Limit{}} : Result<&2, &1, P.Error, List<&1, P.Field>>}
  {==}

def close_kind(stk: List<&1, P.Frame>, +fuel: Nat, -after: B.Cursor, +depth: Nat, -fs: List<&1, P.Field>, +n: U32, wrong: wrong_close(stk, n)) ->
    {D.run(fuel, P.decode.step.kind(4, after, depth, stk, fs, n)) == Fail{P.Malformed{}} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  match stk:
    case Nil{}: {==}
    case Con{P.Frame{+expect, out, parent}, tail}:
      %Equal.sym(Bool, U32.is_eq(n, expect), False{}, wrong) :
        {D.run(fuel, P.decode.step.close(_, after, n, out, parent, tail, fs)) == Fail{P.Malformed{}} : Result<&2, &1, P.Error, List<&1, P.Field>>}
      {==}

def close_bad(+fuel: Nat, -c: B.Cursor, +tag: U32, +depth: Nat, stk: List<&1, P.Frame>, -fs: List<&1, P.Field>, h: Tag(c, tag, 4) & wrong_close(stk, number(tag))) ->
    {P.decode.go(1n+fuel, P.DecodeState{False{}, c, depth, stk, fs}) == Fail{P.Malformed{}} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  ((after, (read, (valid, kind))), wrong) = h
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & P.Word64>, P.read_varint32(c), Done{(after, P.Word64{0, tag})}, read) :
    {D.run(fuel, G.tag_read(_, depth, stk, fs)) == Fail{P.Malformed{}} : Result<&2, &1, P.Error, List<&1, P.Field>>}
  %Equal.sym(Bool, P.valid_number(number(tag)), True{}, valid) :
    {D.run(fuel, P.decode.step.valid(_, U32.and(tag, 7), after, depth, stk, fs, number(tag))) == Fail{P.Malformed{}} : Result<&2, &1, P.Error, List<&1, P.Field>>}
  %Equal.sym(U32, U32.and(tag, 7), 4, kind) :
    {D.run(fuel, P.decode.step.kind(_, after, depth, stk, fs, number(tag))) == Fail{P.Malformed{}} : Result<&2, &1, P.Error, List<&1, P.Field>>}
  close_kind(stk, fuel, after, depth, fs, number(tag), wrong)

def eof(stk: List<&1, P.Frame>, +fuel: Nat, -c: B.Cursor, +d: Nat, -fs: List<&1, P.Field>, h: nonempty(stk)) ->
    {P.decode.go(1n+fuel, P.DecodeState{True{}, c, d, stk, fs}) == Fail{P.Incomplete{}} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  match stk:
    case Nil{}: Empty.absurd({P.decode.go(1n+fuel, P.DecodeState{True{}, c, d, Nil{}, fs}) == Fail{P.Incomplete{}} : Result<&2, &1, P.Error, List<&1, P.Field>>}, h)
    case Con{x, xs}: {==}

def impossible(+fuel: Nat, -s: P.DecodeState, +e: P.Error, h: Empty) ->
    {P.decode.go(fuel, s) == Fail{e} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  Empty.absurd({P.decode.go(fuel, s) == Fail{e} : Result<&2, &1, P.Error, List<&1, P.Field>>}, h)

def reject_here(f: Fault, s: P.DecodeState, +fuel: Nat, h: fault(f, s)) ->
    {P.decode.go(1n+fuel, s) == Fail{error(f)} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  match f s:
    case OpenAtEnd{} P.DecodeState{True{}, c, d, stk, fs}:
      eof(stk, fuel, c, d, fs, h)
    case ExtraClose{tag} P.DecodeState{False{}, c, d, stk, fs}:
      close_bad(fuel, c, tag, d, stk, fs, h)
    case DeepOpen{tag} P.DecodeState{False{}, c, 0n, stk, fs}:
      open_limit(fuel, c, tag, stk, fs, h)
    case OpenAtEnd{} P.DecodeState{False{}, c, d, stk, fs}:
      impossible(1n+fuel, P.DecodeState{False{}, c, d, stk, fs}, P.Incomplete{}, h)
    case ExtraClose{tag} P.DecodeState{True{}, c, d, stk, fs}:
      impossible(1n+fuel, P.DecodeState{True{}, c, d, stk, fs}, P.Malformed{}, h)
    case DeepOpen{tag} P.DecodeState{True{}, c, d, stk, fs}:
      impossible(1n+fuel, P.DecodeState{True{}, c, d, stk, fs}, P.Limit{}, h)
    case DeepOpen{tag} P.DecodeState{False{}, c, 1n+p, stk, fs}:
      impossible(1n+fuel, P.DecodeState{False{}, c, 1n+p, stk, fs}, P.Limit{}, h)

def advance(s: P.DecodeState, -next: P.DecodeState) -> Type:
  match s:
    case P.DecodeState{True{}, c, d, stk, fs}:
      Empty
    case P.DecodeState{False{}, c, d, stk, fs}:
      {P.decode.step(c, d, stk, fs) == Done{next} : Result<&2, &1, P.Error, P.DecodeState>}

def after(+fuel: Nat, s: P.DecodeState, -next: P.DecodeState, +e: P.Error,
    w: advance(s, next), h: {P.decode.go(fuel, next) == Fail{e} : Result<&2, &1, P.Error, List<&1, P.Field>>}) ->
    {P.decode.go(1n+fuel, s) == Fail{e} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  match s:
    case P.DecodeState{True{}, c, d, stk, fs}:
      Empty.absurd({P.decode.go(1n+fuel, P.DecodeState{True{}, c, d, stk, fs}) == Fail{e} : Result<&2, &1, P.Error, List<&1, P.Field>>}, w)
    case P.DecodeState{False{}, c, d, stk, fs}:
      %Equal.sym(Result<&2, &1, P.Error, P.DecodeState>, P.decode.step(c, d, stk, fs), Done{next}, w) :
        {D.run(fuel, _) == Fail{e} : Result<&2, &1, P.Error, List<&1, P.Field>>}
      h

# A prefix records the real transitions before the offending tag or end of input.
def trail(fuel: Nat, path: List<&2, V.StateView>, s: P.DecodeState, +f: Fault) -> Type:
  match fuel path:
    case 0n _: Empty
    case 1n+p Nil{}: fault(f, s)
    case 1n+p Con{+v, tail}: advance(s, V.state(v)) & trail(p, tail, V.state(v), f)

def joined(+fuel: Nat, +f: Fault, s: P.DecodeState, -next: P.DecodeState,
    h: advance(s, next) & {P.decode.go(fuel, next) == Fail{error(f)} : Result<&2, &1, P.Error, List<&1, P.Field>>}) ->
    {P.decode.go(1n+fuel, s) == Fail{error(f)} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  (first, rest) = h
  after(fuel, s, next, error(f), first, rest)

def by_prefix(+fuel: Nat, path: List<&2, V.StateView>, +f: Fault, s: P.DecodeState, h: trail(fuel, path, s, f)) ->
    {P.decode.go(fuel, s) == Fail{error(f)} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  match fuel path:
    case 0n _:
      Empty.absurd({P.decode.go(0n, s) == Fail{error(f)} : Result<&2, &1, P.Error, List<&1, P.Field>>}, h)
    case 1n+p Nil{}:
      reject_here(f, s, p, h)
    case 1n+ +p Con{+v, tail}:
      (first, rest) = h
      joined(p, f, s, V.state(v), (first, by_prefix(p, tail, f, V.state(v), rest)))

def input(b: B.Bytes, +cap: U32, +d: Nat, path: List<&2, V.StateView>, +f: Fault) -> Type:
  B.Bytes{+n, buf} = b
  {U32.is_le(n, U32.min(cap, 2147483647)) == True{} : Bool} &
    trail(1n+U32.to_nat(n), path, P.decode.state(B.Cursor.new(B.Bytes{n, buf}), d, Nil{}, Nil{}), f)

def reject(b: B.Bytes, +cap: U32, +d: Nat, path: List<&2, V.StateView>, +f: Fault, h: input(b, cap, d, path, f)) ->
    {P.decode(b, cap, d) == Fail{error(f)} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  B.Bytes{+n, buf} = b
  (fits, trace) = h
  %Equal.sym(Bool, U32.is_le(n, U32.min(cap, 2147483647)), True{}, fits) :
    {P.decode.limit(_, B.Bytes{n, buf}, n, d) == Fail{error(f)} : Result<&2, &1, P.Error, List<&1, P.Field>>}
  by_prefix(1n+U32.to_nat(n), path, f, P.decode.state(B.Cursor.new(B.Bytes{n, buf}), d, Nil{}, Nil{}), trace)
