# Generated from json/parser-proof.bend by python3 scripts/gen-hub-proof.py.
import Base
import ../../lemmas/array.bend as ArrayModel
import ../../bytes/append-proof.bend as Packed
import bend-kit-json@0.7.3.3/json.bend as Json
import ../writer-proof.bend as PackedBridge
import ../parser-proof.bend as Shared
import bend-mathlib@0.8.0.0/nat.bend as MNat

def pk.pair(in_bounds: Bool, +t: ArrayModel.Tree<U32>, +j: U32) -> {(ArrayModel.reify(U32, t), Bool.pick(U32, in_bounds, Packed.peek(t, j), 256)) == Json.pk.if(in_bounds, ArrayModel.reify(U32, t), j) : Array<U32> & U32}:
  match in_bounds:
    case False{}:
      {==}
    case True{}:
      PackedBridge.peek.pair(t, j)

def pk.at(+t: ArrayModel.Tree<U32>, +len: U32, +j: U32, +c: U32, ok: {True{} == U32.is_lt(j, len) : Bool}, same: {Packed.peek(t, j) == c : U32}) -> {(ArrayModel.reify(U32, t), c) == Json.pk(ArrayModel.reify(U32, t), len, j) : Array<U32> & U32}:
  %ok : {(ArrayModel.reify(U32, t), c) == Json.pk.if(_, ArrayModel.reify(U32, t), j) : Array<U32> & U32}
  %same : {(ArrayModel.reify(U32, t), _) == Json.pk.if(True{}, ArrayModel.reify(U32, t), j) : Array<U32> & U32}
  PackedBridge.peek.pair(t, j)

def word.go(+s: String, +ok: Bool, +t: ArrayModel.Tree<U32>, +len: U32, +i: U32, reads: Packed.Reads(s, t, i), range: Shared.InRange(s, len, i)) -> {(ArrayModel.reify(U32, t), ok) == Json.word.go(s, ok, Json.pk(ArrayModel.reify(U32, t), len, i), len, i) : Array<U32> & Bool}:
  match s:
    case SNil{}:
      %pk.pair(U32.is_lt(i, len), t, i) : {(ArrayModel.reify(U32, t), ok) == Json.word.go(SNil{}, ok, _, len, i) : Array<U32> & Bool}
      {==}
    case SCon{Chr{+c}, +rest}:
      match reads range:
        case Tuple{e, reads_next} Tuple{h, range_next}:
          %pk.at(t, len, i, c, h, e) : {(ArrayModel.reify(U32, t), ok) == Json.word.go(s, ok, _, len, i) : Array<U32> & Bool}
          %Shared.eq.refl(c) : {(ArrayModel.reify(U32, t), ok) == Json.word.go(rest, ok && _, Json.pk(ArrayModel.reify(U32, t), len, U32.add(i, 1)), len, U32.add(i, 1)) : Array<U32> & Bool}
          %Shared.and_true(ok) : {(ArrayModel.reify(U32, t), ok) == Json.word.go(rest, _, Json.pk(ArrayModel.reify(U32, t), len, U32.add(i, 1)), len, U32.add(i, 1)) : Array<U32> & Bool}
          word.go(rest, ok, t, len, U32.add(i, 1), reads_next, range_next)

def word(+s: String, +t: ArrayModel.Tree<U32>, +len: U32, +i: U32, reads: Packed.Reads(s, t, i), inside: MNat.lt(Nat.add(String.length(s), U32.to_nat(i)), 1n+U32.to_nat(len))) -> {(ArrayModel.reify(U32, t), True{}) == Json.word(ArrayModel.reify(U32, t), len, s, i) : Array<U32> & Bool}:
  word.go(s, True{}, t, len, i, reads, Shared.range.of(s, len, i, inside))

def run.go.stopped(~ok: @+c: U32 -> Bool, f: Nat, -a: Array<U32>, +c: U32, +len: U32, +i: U32) -> {(a, i, c) == Json.run.go(~ok, f, (a, c, False{}), len, i) : Array<U32> & U32 & U32}:
  match f:
    case 0n:
      {==}
    case 1n+h:
      {==}

def literal.value(lit: Shared.Literal) -> Json.Val:
  match lit:
    case Shared.NullWord{}:
      Json.Null{}
    case Shared.TrueWord{}:
      Json.Flag{True{}}
    case Shared.FalseWord{}:
      Json.Flag{False{}}

def literal.step(+lit: Shared.Literal, -a: Array<U32>, +len: U32, +i: U32, -stack: List<&1, Json.Open>, found: {(a, True{}) == Json.word(a, len, Shared.literal.text(lit), i) : Array<U32> & Bool}) -> {(a, Json.BAfter{literal.value(lit), U32.add(i, Shared.literal.size(lit)), stack}) == Json.value.b((a, Shared.literal.first(lit)), len, i, stack) : Array<U32> & Json.Sb}:
  match lit:
    case Shared.NullWord{}:
      %found : {(a, Json.BAfter{Json.Null{}, U32.add(i, 4), stack}) == Json.lit.b(i, 4, Json.Null{}, stack, _) : Array<U32> & Json.Sb}
      {==}
    case Shared.TrueWord{}:
      %found : {(a, Json.BAfter{Json.Flag{True{}}, U32.add(i, 4), stack}) == Json.lit.b(i, 4, Json.Flag{True{}}, stack, _) : Array<U32> & Json.Sb}
      {==}
    case Shared.FalseWord{}:
      %found : {(a, Json.BAfter{Json.Flag{False{}}, U32.add(i, 5), stack}) == Json.lit.b(i, 5, Json.Flag{False{}}, stack, _) : Array<U32> & Json.Sb}
      {==}
