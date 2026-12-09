import Base
import ./hpack.bend as Hp
import ./hpack-block-proof.bend as Block
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# Each transition is on the same input block, at the cursor produced by the
# previous transition. The empty suffix ends exactly at the block boundary.
def Reads(xs: List<&2, Hp.Field>, +st: Hp.State, -c: Hp.Cursor, +ended: Bool, +seen: Bool, +final: Hp.State) -> Type:
  match xs:
    case Nil{}:
      {ended == True{} : Bool} & {st == final : Hp.State}
    case Con{+f, tail}:
      {ended == False{} : Bool} & (&next: Hp.State -> &b: Bytes.Bytes -> &at: U32 -> &len: U32 ->
        {Hp.decode.one(c, st, seen) == Some{Hp.Step{next, Hp.Cursor{b, at, len}, Some{f}}} : Maybe<&1, Hp.Step>} &
        Reads(tail, next, Hp.Cursor{b, at, len}, U32.is_eq(at, len), True{}, final))

def decode(+xs: List<&2, Hp.Field>, +extra: Nat, +st: Hp.State, -c: Hp.Cursor, +acc: List<&2, Hp.Field>, +ended: Bool, +seen: Bool, +final: Hp.State,
    trace: Reads(xs, st, c, ended, seen, final)) ->
    {Hp.decode.go(Nat.add(List.length(&2, Hp.Field, xs), extra), ended, c, st, acc, seen) ==
      Some{(final, List.reverse(&2, Hp.Field, List.reverse.go(&2, Hp.Field, xs, acc)))} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}:
  match xs:
    case Nil{}:
      (done, eq) = trace
      %Equal.sym(Bool, ended, True{}, done) : {Hp.decode.go(extra, _, c, st, acc, seen) == Some{(final, List.reverse(&2, Hp.Field, acc))} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}
      %eq : {Hp.decode.go(extra, True{}, c, st, acc, seen) == Some{(_, List.reverse(&2, Hp.Field, acc))} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}
      Block.decode.end(extra, c, st, acc, seen)
    case Con{+f, +tail}:
      (open, (+next, (b, (+at, (+len, (step, rest)))))) = trace
      +fuel = Nat.add(List.length(&2, Hp.Field, tail), extra)
      %Equal.sym(Bool, ended, False{}, open) : {Hp.decode.go(1n+fuel, _, c, st, acc, seen) ==
        Some{(final, List.reverse(&2, Hp.Field, List.reverse.go(&2, Hp.Field, tail, Con{f, acc})))} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}
      %Equal.sym(Maybe<&1, Hp.State & List<&2, Hp.Field>>, Hp.decode.go(1n+fuel, False{}, c, st, acc, seen),
        Hp.decode.go(fuel, U32.is_eq(at, len), Hp.Cursor{b, at, len}, next, Con{f, acc}, True{}),
        Block.decode.cons(fuel, c, st, acc, seen, next, b, at, len, f, step)) :
        {_ == Some{(final, List.reverse(&2, Hp.Field, List.reverse.go(&2, Hp.Field, tail, Con{f, acc})))} : Maybe<&1, Hp.State & List<&2, Hp.Field>>}
      decode(tail, extra, next, Hp.Cursor{b, at, len}, Con{f, acc}, U32.is_eq(at, len), True{}, final, rest)
