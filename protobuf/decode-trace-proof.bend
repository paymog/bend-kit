import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/lane-proof.bend as Lane
import ./protobuf.bend as P
import ./field-wire-proof.bend as Field
import ./state-view-proof.bend as S
import ./wire-cursor-proof.bend as Window
import ./wire-segment-proof.bend as Segment
import ./cursor-proof.bend as C
import ./read-tag-proof.bend as Tag
import ./varint-roundtrip-proof.bend as Varint
import ./varint-wire-write-proof.bend as W

def At(+n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>) -> P.DecodeState:
  P.decode.state(C.cursor(Window.at(n, t, i)), d, S.frames(s), S.reify(a))

def Trace(+k: Nat, -from: P.DecodeState, -to: P.DecodeState) -> Type:
  @+fuel: Nat -> {P.decode.go(Nat.add(k, fuel), from) == P.decode.go(fuel, to) : Result<&2, &1, P.Error, List<&1, P.Field>>}

def single(+n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, -out: P.DecodeState,
    more: {U32.is_ge(i, n) == False{} : Bool},
    step: {P.decode.step(C.cursor(Window.at(n, t, i)), d, S.frames(s), S.reify(a)) == Done{out} : Result<&2, &1, P.Error, P.DecodeState>}) ->
    Trace(1n, At(n, t, i, d, s, a), out):
  +fuel =>
    %Equal.sym(Bool, U32.is_ge(i, n), False{}, more) :
      {P.decode.go(1n+fuel, P.DecodeState{_, C.cursor(Window.at(n, t, i)), d, S.frames(s), S.reify(a)}) == P.decode.go(fuel, out) : Result<&2, &1, P.Error, List<&1, P.Field>>}
    %Equal.sym(Result<&2, &1, P.Error, P.DecodeState>, P.decode.step(C.cursor(Window.at(n, t, i)), d, S.frames(s), S.reify(a)), Done{out}, step) :
      {Result.bind(&2, &1, P.Error, P.DecodeState, List<&1, P.Field>, _, r => P.decode.go(fuel, r)) == P.decode.go(fuel, out) : Result<&2, &1, P.Error, List<&1, P.Field>>}
    {==}

def join(+k: Nat, +l: Nat, -from: P.DecodeState, -mid: P.DecodeState, -out: P.DecodeState,
    first: Trace(k, from, mid), rest: Trace(l, mid, out)) -> Trace(Nat.add(k, l), from, out):
  +fuel =>
    %Equal.sym(Nat, Nat.add(Nat.add(k, l), fuel), Nat.add(k, Nat.add(l, fuel)), N.add_assoc(k, l, fuel)) :
      {P.decode.go(_, from) == P.decode.go(fuel, out) : Result<&2, &1, P.Error, List<&1, P.Field>>}
    Equal.trans(Result<&2, &1, P.Error, List<&1, P.Field>>, P.decode.go(Nat.add(k, Nat.add(l, fuel)), from), P.decode.go(Nat.add(l, fuel), mid),
      P.decode.go(fuel, out), first(Nat.add(l, fuel)), rest(fuel))

def accumulate(fs: List<&2, S.FieldView>, +a: List<&2, S.FieldView>) -> List<&2, S.FieldView>:
  match fs:
    case Nil{}: a
    case Con{h, t}: accumulate(t, Con{h, a})

def count(fs: List<&2, S.FieldView>) -> Nat:
  match fs:
    case Nil{}: 0n
    case Con{S.FGroup{n, g}, t}: 1n+Nat.add(count(g), 1n+count(t))
    case Con{h, t}: 1n+count(t)

def Decoded(+n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, +fs: List<&2, S.FieldView>, +pre: String) -> Type:
  &j: U32 -> {U32.to_nat(j) == String.length(pre ++ Field.bytes(fs)) : Nat} &
    Trace(count(fs), At(n, t, i, d, s, a), At(n, t, j, d, s, accumulate(fs, a)))

def Open(+num: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, +pre: String) -> Type:
  &j: U32 -> {U32.to_nat(j) == String.length(pre ++ Field.tag(num, 3)) : Nat} &
    Trace(1n, At(n, t, i, 1n+d, s, a), At(n, t, j, d, Con{S.FFrame{num, a, 1n+d}, s}, Nil{}))

def open_group(+num: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +pre: String, +rest: String, +bound: Nat, +room: N.lt(U32.to_nat(n), bound), +wide: N.le(bound, L.pow2(32n)),
    vn: Field.valid(num), +obs: {W.observe(n, t) == pre ++ (Field.tag(num, 3) ++ rest) : String}, +pos: {U32.to_nat(i) == String.length(pre) : Nat}) ->
    Open(num, n, t, i, d, s, a, pre):
  +wire = Field.tag(num, 3)
  +j = Packed.advance(String.length(wire), i)
  (j, (Tag.next(n, t, i, wire, bound, room, wide, pre, rest, obs, pos),
    single(n, t, i, 1n+d, s, a, At(n, t, j, d, Con{S.FFrame{num, a, 1n+d}, s}, Nil{}),
      Tag.more(n, t, i, pre, wire, rest, Varint.nonempty(Field.tag_word(num, 3)), obs, pos),
      Tag.exact(num, 3, n, t, i, 1n+d, s, a, pre, rest, bound, room, wide, vn, {==}, obs, pos))))

def reverse_acc(fs: List<&2, S.FieldView>, +a: List<&2, S.FieldView>, -b: List<&1, P.Field>) ->
    {List.reverse.go(&1, P.Field, S.reify(accumulate(fs, a)), b) ==
      List.reverse.go(&1, P.Field, S.reify(a), List.append(&1, P.Field, S.reify(fs), b)) : List<&1, P.Field>}:
  match fs:
    case Nil{}: {==}
    case Con{S.FVarint{+n, +w}, tail}:
      reverse_acc(tail, Con{S.FVarint{n, w}, a}, b)
    case Con{S.FFixed32{+n, +w}, tail}:
      reverse_acc(tail, Con{S.FFixed32{n, w}, a}, b)
    case Con{S.FFixed64{+n, +w}, tail}:
      reverse_acc(tail, Con{S.FFixed64{n, w}, a}, b)
    case Con{S.FBlob{+n, +m, +t}, tail}:
      reverse_acc(tail, Con{S.FBlob{n, m, t}, a}, b)
    case Con{S.FGroup{+n, +g}, tail}:
      reverse_acc(tail, Con{S.FGroup{n, g}, a}, b)

def append_nil(xs: List<&1, P.Field>) -> {List.append(&1, P.Field, xs, Nil{}) == xs : List<&1, P.Field>}:
  match xs:
    case Nil{}: {==}
    case Con{h, t}:
      Equal.cong(List<&1, P.Field>, List<&1, P.Field>, a => Con{h, a}, List.append(&1, P.Field, t, Nil{}), t, append_nil(t))

def reverse_fields(+fs: List<&2, S.FieldView>) -> {List.reverse(&1, P.Field, S.reify(accumulate(fs, Nil{}))) == S.reify(fs) : List<&1, P.Field>}:
  Equal.trans(List<&1, P.Field>, List.reverse(&1, P.Field, S.reify(accumulate(fs, Nil{}))), List.append(&1, P.Field, S.reify(fs), Nil{}), S.reify(fs),
    reverse_acc(fs, Nil{}, Nil{}), append_nil(S.reify(fs)))

def Close(+num: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +g: List<&2, S.FieldView>, +pre: String) -> Type:
  &j: U32 -> {U32.to_nat(j) == String.length(pre ++ Field.tag(num, 4)) : Nat} &
    Trace(1n, At(n, t, i, d, Con{S.FFrame{num, a, 1n+d}, s}, accumulate(g, Nil{})), At(n, t, j, 1n+d, s, Con{S.FGroup{num, g}, a}))

def close_step(+num: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32, +d: Nat, +s: List<&2, S.FrameView>,
    +a: List<&2, S.FieldView>, +g: List<&2, S.FieldView>,
    tag: {P.decode.step(C.cursor(Window.at(n, t, i)), d, S.frames(Con{S.FFrame{num, a, 1n+d}, s}), S.reify(accumulate(g, Nil{}))) ==
      P.decode.step.kind(4, C.cursor(Window.at(n, t, j)), d, S.frames(Con{S.FFrame{num, a, 1n+d}, s}), S.reify(accumulate(g, Nil{})), num) : Result<&2, &1, P.Error, P.DecodeState>}) ->
    {P.decode.step(C.cursor(Window.at(n, t, i)), d, S.frames(Con{S.FFrame{num, a, 1n+d}, s}), S.reify(accumulate(g, Nil{}))) ==
      Done{At(n, t, j, 1n+d, s, Con{S.FGroup{num, g}, a})} : Result<&2, &1, P.Error, P.DecodeState>}:
  +jcur = Window.at(n, t, j)
  -stack = S.frames(Con{S.FFrame{num, a, 1n+d}, s})
  -children = S.reify(accumulate(g, Nil{}))
  -rhs : Result<&2, &1, P.Error, P.DecodeState> = Done{At(n, t, j, 1n+d, s, Con{S.FGroup{num, g}, a})}
  %Equal.sym(Result<&2, &1, P.Error, P.DecodeState>, P.decode.step(C.cursor(Window.at(n, t, i)), d, stack, children),
    P.decode.step.kind(4, C.cursor(jcur), d, stack, children, num), tag) : {_ == rhs : Result<&2, &1, P.Error, P.DecodeState>}
  %Equal.sym(Bool, U32.is_eq(num, num), True{}, Equal.trans(Bool, U32.is_eq(num, num), Nat.is_eq(U32.to_nat(num), U32.to_nat(num)), True{},
    L.u32_is_eq_nat(num, num), N.is_eq_refl(U32.to_nat(num)))) :
    {P.decode.step.close(_, C.cursor(jcur), num, S.reify(a), 1n+d, S.frames(s), children) == rhs : Result<&2, &1, P.Error, P.DecodeState>}
  %Equal.sym(List<&1, P.Field>, List.reverse(&1, P.Field, children), S.reify(g), reverse_fields(g)) :
    {Done{P.decode.state(C.cursor(jcur), 1n+d, S.frames(s), Con{P.Field{num, P.Group{_}}, S.reify(a)})} == rhs : Result<&2, &1, P.Error, P.DecodeState>}
  {==}

def close_group(+num: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, +g: List<&2, S.FieldView>,
    +pre: String, +rest: String, +bound: Nat, +room: N.lt(U32.to_nat(n), bound), +wide: N.le(bound, L.pow2(32n)),
    vn: Field.valid(num), +obs: {W.observe(n, t) == pre ++ (Field.tag(num, 4) ++ rest) : String}, +pos: {U32.to_nat(i) == String.length(pre) : Nat}) ->
    Close(num, n, t, i, d, s, a, g, pre):
  +wire = Field.tag(num, 4)
  +j = Packed.advance(String.length(wire), i)
  +stack : List<&2, S.FrameView> = Con{S.FFrame{num, a, 1n+d}, s}
  +acc = accumulate(g, Nil{})
  (j, (Tag.next(n, t, i, wire, bound, room, wide, pre, rest, obs, pos),
    single(n, t, i, d, stack, acc, At(n, t, j, 1n+d, s, Con{S.FGroup{num, g}, a}),
      Tag.more(n, t, i, pre, wire, rest, Varint.nonempty(Field.tag_word(num, 4)), obs, pos),
      close_step(num, n, t, i, j, d, s, a, g, Tag.exact(num, 4, n, t, i, d, stack, acc, pre, rest, bound, room, wide, vn, {==}, obs, pos)))))

def length_sum(+a: String, +b: String, +k: Nat, +l: Nat, ha: N.le(k, String.length(a)), hb: N.le(l, String.length(b))) ->
    N.le(Nat.add(k, l), String.length(a ++ b)):
  %Equal.sym(Nat, String.length(a ++ b), Nat.add(String.length(a), String.length(b)), Packed.length_append(a, b)) :
    N.le(Nat.add(k, l), _)
  N.add_le_add(k, l, String.length(a), String.length(b), ha, hb)

def tag_count(+num: U32, +k: U32) -> N.le(1n, String.length(Field.tag(num, k))):
  N.succ_le_of_lt(0n, String.length(Field.tag(num, k)), Varint.nonempty(Field.tag_word(num, k)))

def leaf_count(+num: U32, +kind: U32, +payload: String, +tail: String, +k: Nat, h: N.le(k, String.length(tail))) ->
    N.le(1n+k, String.length((Field.tag(num, kind) ++ payload) ++ tail)):
  +tag = Field.tag(num, kind)
  length_sum(tag ++ payload, tail, 1n, k, length_sum(tag, payload, 1n, 0n, tag_count(num, kind), N.zero_le(String.length(payload))), h)

def count_le(fs: List<&2, S.FieldView>) -> N.le(count(fs), String.length(Field.bytes(fs))):
  match fs:
    case Nil{}: {==}
    case Con{S.FVarint{+n, +w}, +t}:
      leaf_count(n, 0, Varint.wire(w), Field.bytes(t), count(t), count_le(t))
    case Con{S.FFixed32{+n, +w}, +t}:
      leaf_count(n, 5, Lane.lanes(4n, w), Field.bytes(t), count(t), count_le(t))
    case Con{S.FFixed64{+n, P.Word64{+h, +l}}, +t}:
      leaf_count(n, 1, Lane.lanes(4n, l) ++ Lane.lanes(4n, h), Field.bytes(t), count(t), count_le(t))
    case Con{S.FBlob{+n, +m, +b}, +t}:
      leaf_count(n, 2, Varint.wire(P.Word64{0, m}) ++ W.observe(m, b), Field.bytes(t), count(t), count_le(t))
    case Con{S.FGroup{+n, +g}, +t}:
      +close = Field.tag(n, 4) ++ Field.bytes(t)
      +inner = Field.bytes(g)
      +k = count(g)
      +l = count(t)
      length_sum(Field.tag(n, 3), inner ++ close, 1n, Nat.add(k, 1n+l), tag_count(n, 3),
        length_sum(inner, close, k, 1n+l, count_le(g),
          length_sum(Field.tag(n, 4), Field.bytes(t), 1n, l, tag_count(n, 4), count_le(t))))
