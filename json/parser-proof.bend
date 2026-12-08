import Base
import ./json.bend as Json
import ./writer-proof.bend as PackedBridge
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as ArrayModel
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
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

def eq.refl(+c: U32) -> {True{} == U32.is_eq(c, c) : Bool}:
  Equal.trans(Bool, True{}, Nat.is_eq(U32.to_nat(c), U32.to_nat(c)), U32.is_eq(c, c), Equal.sym(Bool, Nat.is_eq(U32.to_nat(c), U32.to_nat(c)), True{}, MNat.is_eq_refl(U32.to_nat(c))), Equal.sym(Bool, U32.is_eq(c, c), Nat.is_eq(U32.to_nat(c), U32.to_nat(c)), Lemmas.u32_is_eq_nat(c, c)))

def and_true(b: Bool) -> {b == (b && True{}) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def InRange(s: String, +len: U32, +i: U32) -> Type:
  match s:
    case SNil{}:
      Unit
    case SCon{c, t}:
      {True{} == U32.is_lt(i, len) : Bool} & InRange(t, len, U32.add(i, 1))

def word.go(+s: String, +ok: Bool, +t: ArrayModel.Tree<U32>, +len: U32, +i: U32, reads: Packed.Reads(s, t, i), range: InRange(s, len, i)) -> {(ArrayModel.reify(U32, t), ok) == Json.word.go(s, ok, Json.pk(ArrayModel.reify(U32, t), len, i), len, i) : Array<U32> & Bool}:
  match s:
    case SNil{}:
      %pk.pair(U32.is_lt(i, len), t, i) : {(ArrayModel.reify(U32, t), ok) == Json.word.go(SNil{}, ok, _, len, i) : Array<U32> & Bool}
      {==}
    case SCon{Chr{+c}, +rest}:
      match reads range:
        case Tuple{e, reads_next} Tuple{h, range_next}:
          %pk.at(t, len, i, c, h, e) : {(ArrayModel.reify(U32, t), ok) == Json.word.go(s, ok, _, len, i) : Array<U32> & Bool}
          %eq.refl(c) : {(ArrayModel.reify(U32, t), ok) == Json.word.go(rest, ok && _, Json.pk(ArrayModel.reify(U32, t), len, U32.add(i, 1)), len, U32.add(i, 1)) : Array<U32> & Bool}
          %and_true(ok) : {(ArrayModel.reify(U32, t), ok) == Json.word.go(rest, _, Json.pk(ArrayModel.reify(U32, t), len, U32.add(i, 1)), len, U32.add(i, 1)) : Array<U32> & Bool}
          word.go(rest, ok, t, len, U32.add(i, 1), reads_next, range_next)

def range.of(+s: String, +len: U32, +i: U32, +h: MNat.lt(Nat.add(String.length(s), U32.to_nat(i)), 1n+U32.to_nat(len))) -> InRange(s, len, i):
  match s:
    case SNil{}:
      Unit{}
    case SCon{c, +tail}:
      +n = String.length(tail)
      +p = U32.to_nat(i)
      +end = U32.to_nat(len)
      +room = MNat.lt_of_le_of_lt(1n+p, 1n+Nat.add(n, p), 1n+end, Packed.le_add_left(p, n), h)
      +inc = Packed.add_one_nat(i, MNat.lt_of_le_of_lt(1n+p, end, Lemmas.pow2(32n), MNat.le_of_lt_succ(1n+p, end, room), Lemmas.u32_to_nat_lt(len)))
      first = Equal.trans(Bool, True{}, Nat.is_lt(p, end), U32.is_lt(i, len),
        Equal.sym(Bool, Nat.is_lt(p, end), True{}, room),
        Equal.sym(Bool, U32.is_lt(i, len), Nat.is_lt(p, end), Lemmas.u32_is_lt_nat(i, len)))
      next = {(%Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+p, inc) : MNat.lt(Nat.add(n, _), 1n+end);
        %MNat.add_succ_sym(n, p) : MNat.lt(_, 1n+end); h) : MNat.lt(Nat.add(n, U32.to_nat(U32.add(i, 1))), 1n+end)}
      (first, range.of(tail, len, U32.add(i, 1), next))

def word(+s: String, +t: ArrayModel.Tree<U32>, +len: U32, +i: U32, reads: Packed.Reads(s, t, i), inside: MNat.lt(Nat.add(String.length(s), U32.to_nat(i)), 1n+U32.to_nat(len))) -> {(ArrayModel.reify(U32, t), True{}) == Json.word(ArrayModel.reify(U32, t), len, s, i) : Array<U32> & Bool}:
  word.go(s, True{}, t, len, i, reads, range.of(s, len, i, inside))

def run.go.stopped(~ok: @+c: U32 -> Bool, f: Nat, -a: Array<U32>, +c: U32, +len: U32, +i: U32) -> {(a, i, c) == Json.run.go(~ok, f, (a, c, False{}), len, i) : Array<U32> & U32 & U32}:
  match f:
    case 0n:
      {==}
    case 1n+h:
      {==}

def run.stopped(~ok: @+c: U32 -> Bool, f: Nat, +t: ArrayModel.Tree<U32>, +c: U32, +len: U32, +i: U32, inside: {True{} == U32.is_lt(i, len) : Bool}, same: {Packed.peek(t, i) == c : U32}, stop: {False{} == ok(c) : Bool}) -> {(ArrayModel.reify(U32, t), i, c) == Json.run(~ok, f, ArrayModel.reify(U32, t), len, i) : Array<U32> & U32 & U32}:
  %pk.at(t, len, i, c, inside, same) : {(ArrayModel.reify(U32, t), i, c) == Json.run.go(~ok, f, Json.run.cls(~ok, _), len, i) : Array<U32> & U32 & U32}
  %stop : {(ArrayModel.reify(U32, t), i, c) == Json.run.go(~ok, f, (ArrayModel.reify(U32, t), c, _), len, i) : Array<U32> & U32 & U32}
  run.go.stopped(~ok, f, ArrayModel.reify(U32, t), c, len, i)

type Literal is Data:
  NullWord{}
  TrueWord{}
  FalseWord{}

def literal.text(lit: Literal) -> String:
  match lit:
    case NullWord{}:
      "null"
    case TrueWord{}:
      "true"
    case FalseWord{}:
      "false"

def literal.value(lit: Literal) -> Json.Val:
  match lit:
    case NullWord{}:
      Json.Null{}
    case TrueWord{}:
      Json.Flag{True{}}
    case FalseWord{}:
      Json.Flag{False{}}

def literal.first(lit: Literal) -> U32:
  match lit:
    case NullWord{}:
      110
    case TrueWord{}:
      116
    case FalseWord{}:
      102

def literal.size(lit: Literal) -> U32:
  match lit:
    case NullWord{}:
      4
    case TrueWord{}:
      4
    case FalseWord{}:
      5

def literal.step(+lit: Literal, -a: Array<U32>, +len: U32, +i: U32, -stack: List<&1, Json.Open>, found: {(a, True{}) == Json.word(a, len, literal.text(lit), i) : Array<U32> & Bool}) -> {(a, Json.BAfter{literal.value(lit), U32.add(i, literal.size(lit)), stack}) == Json.value.b((a, literal.first(lit)), len, i, stack) : Array<U32> & Json.Sb}:
  match lit:
    case NullWord{}:
      %found : {(a, Json.BAfter{Json.Null{}, U32.add(i, 4), stack}) == Json.lit.b(i, 4, Json.Null{}, stack, _) : Array<U32> & Json.Sb}
      {==}
    case TrueWord{}:
      %found : {(a, Json.BAfter{Json.Flag{True{}}, U32.add(i, 4), stack}) == Json.lit.b(i, 4, Json.Flag{True{}}, stack, _) : Array<U32> & Json.Sb}
      {==}
    case FalseWord{}:
      %found : {(a, Json.BAfter{Json.Flag{False{}}, U32.add(i, 5), stack}) == Json.lit.b(i, 5, Json.Flag{False{}}, stack, _) : Array<U32> & Json.Sb}
      {==}
