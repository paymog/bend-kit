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
import ./read-leaf-proof.bend as Leaf
import ./decode-trace-proof.bend as Run
import ./varint-roundtrip-proof.bend as Varint
import ./varint-wire-write-proof.bend as W
import ../bytes/slice-proof.bend as Slice
import ./varint-encode-proof.bend as V
import ./varint-wire-capacity-proof.bend as Cap

# A recursive decoder proof can start anywhere in the original buffer.
def Reader(+fs: List<&2, S.FieldView>, +n: U32, +t: Tree.Tree<U32>, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, +pre: String, +after: String) -> Type:
  @+i: U32 -> {U32.to_nat(i) == String.length(pre) : Nat} -> {W.observe(n, t) == pre ++ (Field.bytes(fs) ++ after) : String} ->
    Run.Decoded(n, t, i, d, s, a, fs, pre)

def assoc_obs(+n: U32, +t: Tree.Tree<U32>, +pre: String, +a: String, +b: String, +c: String,
    e: {W.observe(n, t) == pre ++ ((a ++ b) ++ c) : String}) -> {W.observe(n, t) == pre ++ (a ++ (b ++ c)) : String}:
  %Packed.append_assoc(a, b, c) : {W.observe(n, t) == pre ++ _ : String}
  e

def append_prefix(+n: U32, +t: Tree.Tree<U32>, +pre: String, +a: String, +b: String, +c: String,
    e: {W.observe(n, t) == pre ++ ((a ++ b) ++ c) : String}) -> {W.observe(n, t) == (pre ++ a) ++ (b ++ c) : String}:
  Tag.after_tag(n, t, pre, a, b ++ c, assoc_obs(n, t, pre, a, b, c, e))

def join_leaf(+n: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +h: S.FieldView, +tail: List<&2, S.FieldView>, +pre: String, +wire: String,
    first: Run.Trace(1n, Run.At(n, t, i, d, s, a), Run.At(n, t, j, d, s, Con{h, a})),
    rest: Run.Decoded(n, t, j, d, s, Con{h, a}, tail, pre ++ wire)) ->
    &k: U32 -> {U32.to_nat(k) == String.length(pre ++ (wire ++ Field.bytes(tail))) : Nat} &
      Run.Trace(1n+Run.count(tail), Run.At(n, t, i, d, s, a), Run.At(n, t, k, d, s, Run.accumulate(tail, Con{h, a}))):
  (+k, (pos, last)) = rest
  (k, ((%Packed.append_assoc(pre, wire, Field.bytes(tail)) : {U32.to_nat(k) == String.length(_) : Nat}; pos),
    Run.join(1n, Run.count(tail), Run.At(n, t, i, d, s, a), Run.At(n, t, j, d, s, Con{h, a}), Run.At(n, t, k, d, s, Run.accumulate(tail, Con{h, a})), first, last)))

def leaf(+n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +h: S.FieldView, +tail: List<&2, S.FieldView>, +pre: String, +wire: String, +after: String,
    obs: {W.observe(n, t) == pre ++ ((wire ++ Field.bytes(tail)) ++ after) : String},
    more: {U32.is_ge(i, n) == False{} : Bool},
    first: Leaf.Transition(n, t, i, d, s, a, Con{h, a}, pre ++ wire), reader: Reader(tail, n, t, d, s, Con{h, a}, pre ++ wire, after)) ->
    &k: U32 -> {U32.to_nat(k) == String.length(pre ++ (wire ++ Field.bytes(tail))) : Nat} &
      Run.Trace(1n+Run.count(tail), Run.At(n, t, i, d, s, a), Run.At(n, t, k, d, s, Run.accumulate(tail, Con{h, a}))):
  (+j, (pos, e)) = first
  join_leaf(n, t, i, j, d, s, a, h, tail, pre, wire,
    Run.single(n, t, i, d, s, a, Run.At(n, t, j, d, s, Con{h, a}), more, e),
    reader(j, pos, append_prefix(n, t, pre, wire, Field.bytes(tail), after, obs)))

def leaf_obs(+n: U32, +t: Tree.Tree<U32>, +pre: String, +tag: String, +payload: String, +tail: String, +after: String,
    obs: {W.observe(n, t) == pre ++ (((tag ++ payload) ++ tail) ++ after) : String}) ->
    {W.observe(n, t) == pre ++ ((tag ++ payload) ++ (tail ++ after)) : String}:
  assoc_obs(n, t, pre, tag ++ payload, tail, after, obs)

def leaf_more(+num: U32, +kind: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +pre: String, +payload: String, +rest: String,
    obs: {W.observe(n, t) == pre ++ ((Field.tag(num, kind) ++ payload) ++ rest) : String}, pos: {U32.to_nat(i) == String.length(pre) : Nat}) ->
    {U32.is_ge(i, n) == False{} : Bool}:
  +tag = Field.tag(num, kind)
  Tag.more(n, t, i, pre, tag, payload ++ rest, Varint.nonempty(Field.tag_word(num, kind)), assoc_obs(n, t, pre, tag, payload, rest, obs), pos)

def size_le(+m: U32, +n: U32, +max: U32, +j: U32, h: N.le(Nat.add(U32.to_nat(m), U32.to_nat(j)), U32.to_nat(n)),
    cap: {U32.is_le(n, max) == True{} : Bool}) -> {U32.is_le(m, max) == True{} : Bool}:
  +a = U32.to_nat(m)
  +b = U32.to_nat(j)
  +c = U32.to_nat(n)
  +k = U32.to_nat(max)
  %Equal.sym(Bool, U32.is_le(m, max), Nat.is_le(a, k), L.u32_is_le_nat(m, max)) : {_ == True{} : Bool}
  N.le_trans(a, c, k, N.le_trans(a, Nat.add(a, b), c, N.le_add_right(a, b), h),
    (%L.u32_is_le_nat(n, max) : {_ == True{} : Bool}; cap))

def blob_limit(+m: U32, +part: Tree.Tree<U32>, +n: U32, +t: Tree.Tree<U32>, +i: U32, +pre: String, +after: String, +bound: Nat,
    +room: N.lt(U32.to_nat(n), bound), +wide: N.le(bound, L.pow2(32n)), cap: {U32.is_le(n, 2147483647) == True{} : Bool},
    +obs: {W.observe(n, t) == pre ++ ((Varint.wire(P.Word64{0, m}) ++ W.observe(m, part)) ++ after) : String}, +pos: {U32.to_nat(i) == String.length(pre) : Nat}) ->
    {U32.is_le(m, 2147483647) == True{} : Bool}:
  +head = Varint.wire(P.Word64{0, m})
  +p = W.observe(m, part)
  +j = Packed.advance(String.length(head), i)
  +e = assoc_obs(n, t, pre, head, p, after, obs)
  +within : N.le(Nat.add(U32.to_nat(m), U32.to_nat(j)), U32.to_nat(n)) =
    %W.observed_length(m, part) : N.le(Nat.add(_, U32.to_nat(j)), U32.to_nat(n))
    Segment.inside_span(n, t, j, pre ++ head, p, after, Tag.after_tag(n, t, pre, head, p ++ after, e),
      Tag.next(n, t, i, head, bound, room, wide, pre, p ++ after, e, pos))
  size_le(m, n, 2147483647, j, within, cap)

def finish_close(+num: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +g: List<&2, S.FieldView>, +tail: List<&2, S.FieldView>, +pre: String,
    close: Run.Trace(1n, Run.At(n, t, i, d, Con{S.FFrame{num, a, 1n+d}, s}, Run.accumulate(g, Nil{})), Run.At(n, t, j, 1n+d, s, Con{S.FGroup{num, g}, a})),
    rest: Run.Decoded(n, t, j, 1n+d, s, Con{S.FGroup{num, g}, a}, tail, pre ++ Field.tag(num, 4))) ->
    &k: U32 -> {U32.to_nat(k) == String.length(pre ++ (Field.tag(num, 4) ++ Field.bytes(tail))) : Nat} &
      Run.Trace(1n+Run.count(tail), Run.At(n, t, i, d, Con{S.FFrame{num, a, 1n+d}, s}, Run.accumulate(g, Nil{})),
        Run.At(n, t, k, 1n+d, s, Run.accumulate(tail, Con{S.FGroup{num, g}, a}))):
  (+k, (pos, more)) = rest
  (k, ((%Packed.append_assoc(pre, Field.tag(num, 4), Field.bytes(tail)) : {U32.to_nat(k) == String.length(_) : Nat}; pos),
    Run.join(1n, Run.count(tail),
      Run.At(n, t, i, d, Con{S.FFrame{num, a, 1n+d}, s}, Run.accumulate(g, Nil{})), Run.At(n, t, j, 1n+d, s, Con{S.FGroup{num, g}, a}),
      Run.At(n, t, k, 1n+d, s, Run.accumulate(tail, Con{S.FGroup{num, g}, a})), close, more)))

def group_close_rest(+num: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +g: List<&2, S.FieldView>, +tail: List<&2, S.FieldView>, +pre: String, +after: String,
    obs: {W.observe(n, t) == pre ++ (Field.tag(num, 4) ++ (Field.bytes(tail) ++ after)) : String},
    done: Run.Close(num, n, t, i, d, s, a, g, pre), reader: Reader(tail, n, t, 1n+d, s, Con{S.FGroup{num, g}, a}, pre ++ Field.tag(num, 4), after)) ->
    &k: U32 -> {U32.to_nat(k) == String.length(pre ++ (Field.tag(num, 4) ++ Field.bytes(tail))) : Nat} &
      Run.Trace(1n+Run.count(tail), Run.At(n, t, i, d, Con{S.FFrame{num, a, 1n+d}, s}, Run.accumulate(g, Nil{})),
        Run.At(n, t, k, 1n+d, s, Run.accumulate(tail, Con{S.FGroup{num, g}, a}))):
  (+j, (pos, close)) = done
  finish_close(num, n, t, i, j, d, s, a, g, tail, pre, close, reader(j, pos, Tag.after_tag(n, t, pre, Field.tag(num, 4), Field.bytes(tail) ++ after, obs)))


def Body(+num: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +g: List<&2, S.FieldView>, +tail: List<&2, S.FieldView>, +pre: String) -> Type:
  &k: U32 -> {U32.to_nat(k) == String.length(pre ++ (Field.bytes(g) ++ (Field.tag(num, 4) ++ Field.bytes(tail)))) : Nat} &
    Run.Trace(Nat.add(Run.count(g), 1n+Run.count(tail)), Run.At(n, t, i, d, Con{S.FFrame{num, a, 1n+d}, s}, Nil{}),
      Run.At(n, t, k, 1n+d, s, Run.accumulate(tail, Con{S.FGroup{num, g}, a})))

def join_body(+num: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +g: List<&2, S.FieldView>, +tail: List<&2, S.FieldView>, +pre: String,
    inside: Run.Trace(Run.count(g), Run.At(n, t, i, d, Con{S.FFrame{num, a, 1n+d}, s}, Nil{}),
      Run.At(n, t, j, d, Con{S.FFrame{num, a, 1n+d}, s}, Run.accumulate(g, Nil{}))),
    rest: &k: U32 -> {U32.to_nat(k) == String.length((pre ++ Field.bytes(g)) ++ (Field.tag(num, 4) ++ Field.bytes(tail))) : Nat} &
      Run.Trace(1n+Run.count(tail), Run.At(n, t, j, d, Con{S.FFrame{num, a, 1n+d}, s}, Run.accumulate(g, Nil{})),
        Run.At(n, t, k, 1n+d, s, Run.accumulate(tail, Con{S.FGroup{num, g}, a})))) ->
    Body(num, n, t, i, d, s, a, g, tail, pre):
  (+k, (pos, last)) = rest
  (k, ((%Packed.append_assoc(pre, Field.bytes(g), Field.tag(num, 4) ++ Field.bytes(tail)) : {U32.to_nat(k) == String.length(_) : Nat}; pos),
    Run.join(Run.count(g), 1n+Run.count(tail), Run.At(n, t, i, d, Con{S.FFrame{num, a, 1n+d}, s}, Nil{}),
      Run.At(n, t, j, d, Con{S.FFrame{num, a, 1n+d}, s}, Run.accumulate(g, Nil{})),
      Run.At(n, t, k, 1n+d, s, Run.accumulate(tail, Con{S.FGroup{num, g}, a})), inside, last)))

def body(+num: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +g: List<&2, S.FieldView>, +tail: List<&2, S.FieldView>, +pre: String, +after: String, +bound: Nat,
    +room: N.lt(U32.to_nat(n), bound), +wide: N.le(bound, L.pow2(32n)), vn: Field.valid(num),
    obs: {W.observe(n, t) == pre ++ (Field.bytes(g) ++ (Field.tag(num, 4) ++ (Field.bytes(tail) ++ after))) : String},
    inside: Run.Decoded(n, t, i, d, Con{S.FFrame{num, a, 1n+d}, s}, Nil{}, g, pre),
    reader: Reader(tail, n, t, 1n+d, s, Con{S.FGroup{num, g}, a}, (pre ++ Field.bytes(g)) ++ Field.tag(num, 4), after)) ->
    Body(num, n, t, i, d, s, a, g, tail, pre):
  (+j, (+pos, proof)) = inside
  +last = Field.bytes(tail) ++ after
  +cl = Field.tag(num, 4)
  +e = Tag.after_tag(n, t, pre, Field.bytes(g), cl ++ last, obs)
  +here = pre ++ Field.bytes(g)
  join_body(num, n, t, i, j, d, s, a, g, tail, pre, proof,
    group_close_rest(num, n, t, j, d, s, a, g, tail, here, after, e,
      Run.close_group(num, n, t, j, d, s, a, g, here, last, bound, room, wide, vn, e, pos), reader))

def finish_group(+num: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +g: List<&2, S.FieldView>, +tail: List<&2, S.FieldView>, +pre: String,
    first: Run.Trace(1n, Run.At(n, t, i, 1n+d, s, a), Run.At(n, t, j, d, Con{S.FFrame{num, a, 1n+d}, s}, Nil{})),
    rest: Body(num, n, t, j, d, s, a, g, tail, pre ++ Field.tag(num, 3))) ->
    Run.Decoded(n, t, i, 1n+d, s, a, Con{S.FGroup{num, g}, tail}, pre):
  (+k, (pos, later)) = rest
  +suffix = Field.bytes(g) ++ (Field.tag(num, 4) ++ Field.bytes(tail))
  (k, ((%Packed.append_assoc(pre, Field.tag(num, 3), suffix) : {U32.to_nat(k) == String.length(_) : Nat}; pos),
    Run.join(1n, Nat.add(Run.count(g), 1n+Run.count(tail)), Run.At(n, t, i, 1n+d, s, a), Run.At(n, t, j, d, Con{S.FFrame{num, a, 1n+d}, s}, Nil{}),
      Run.At(n, t, k, 1n+d, s, Run.accumulate(tail, Con{S.FGroup{num, g}, a})), first, later)))

def opened(+num: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +g: List<&2, S.FieldView>, +tail: List<&2, S.FieldView>, +pre: String, +after: String, +bound: Nat,
    room: N.lt(U32.to_nat(n), bound), wide: N.le(bound, L.pow2(32n)), vn: Field.valid(num),
    obs: {W.observe(n, t) == pre ++ (Field.tag(num, 3) ++ (Field.bytes(g) ++ (Field.tag(num, 4) ++ (Field.bytes(tail) ++ after)))) : String},
    start: Run.Open(num, n, t, i, d, s, a, pre),
    inside: Reader(g, n, t, d, Con{S.FFrame{num, a, 1n+d}, s}, Nil{}, pre ++ Field.tag(num, 3), Field.tag(num, 4) ++ (Field.bytes(tail) ++ after)),
    rest: Reader(tail, n, t, 1n+d, s, Con{S.FGroup{num, g}, a}, ((pre ++ Field.tag(num, 3)) ++ Field.bytes(g)) ++ Field.tag(num, 4), after)) ->
    Run.Decoded(n, t, i, 1n+d, s, a, Con{S.FGroup{num, g}, tail}, pre):
  (+j, (pos, first)) = start
  +op = Field.tag(num, 3)
  +tail_wire = Field.bytes(g) ++ (Field.tag(num, 4) ++ (Field.bytes(tail) ++ after))
  +e = Tag.after_tag(n, t, pre, op, tail_wire, obs)
  finish_group(num, n, t, i, j, d, s, a, g, tail, pre, first,
    body(num, n, t, j, d, s, a, g, tail, pre ++ op, after, bound, room, wide, vn, e, inside(j, pos, e), rest))

def tree(fs: List<&2, S.FieldView>, +n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +pre: String, +after: String, +bound: Nat, +room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), +wide: N.le(bound, L.pow2(32n)),
    +cap: {U32.is_le(n, 2147483647) == True{} : Bool}, +clean: W.canon(n, t), valid: Field.Valid(fs, d),
    +obs: {W.observe(n, t) == pre ++ (Field.bytes(fs) ++ after) : String}, +pos: {U32.to_nat(i) == String.length(pre) : Nat}) ->
    Run.Decoded(n, t, i, d, s, a, fs, pre):
  match fs d:
    case Nil{} _:
      (i, ((%Equal.sym(String, pre ++ SNil{}, pre, Packed.append_nil(pre)) : {U32.to_nat(i) == String.length(_) : Nat}; pos), fuel => {==}))
    case Con{S.FVarint{+num, +w}, +tail} _:
      (vn, rest) = valid
      +h : S.FieldView = S.FVarint{num, w}
      +tag = Field.tag(num, 0)
      +v = Varint.wire(w)
      +wire = tag ++ v
      +left = pre ++ tag
      +r = Field.bytes(tail) ++ after
      +e = leaf_obs(n, t, pre, tag, v, Field.bytes(tail), after, obs)
      +short = N.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), bound, N.le_add_right(U32.to_nat(n), 3n), room)
      leaf(n, t, i, d, s, a, h, tail, pre, wire, after, obs, leaf_more(num, 0, n, t, i, pre, v, r, e, pos),
        Leaf.tagged(num, 0, n, t, i, d, s, a, Con{h, a}, P.Varint{w}, pre, v, r, bound, short, wide, vn, {==}, e, pos, {==}, _ => {==},
          +j => read_obs => start => Leaf.word(w, n, t, j, left, r, bound, short, wide, read_obs, start)),
        +j => start => read_obs => tree(tail, n, t, j, d, s, Con{h, a}, pre ++ wire, after, bound, room, wide, cap, clean, rest, read_obs, start))
    case Con{S.FFixed32{+num, +w}, +tail} _:
      (vn, rest) = valid
      +h : S.FieldView = S.FFixed32{num, w}
      +tag = Field.tag(num, 5)
      +v = Lane.lanes(4n, w)
      +wire = tag ++ v
      +left = pre ++ tag
      +r = Field.bytes(tail) ++ after
      +e = leaf_obs(n, t, pre, tag, v, Field.bytes(tail), after, obs)
      +short = N.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), bound, N.le_add_right(U32.to_nat(n), 3n), room)
      leaf(n, t, i, d, s, a, h, tail, pre, wire, after, obs, leaf_more(num, 5, n, t, i, pre, v, r, e, pos),
        Leaf.tagged(num, 5, n, t, i, d, s, a, Con{h, a}, P.Fixed32{w}, pre, v, r, bound, short, wide, vn, {==}, e, pos, {==}, _ => {==},
          +j => read_obs => start => Leaf.fixed32(w, n, t, j, left, r, bound, short, wide, read_obs, start)),
        +j => start => read_obs => tree(tail, n, t, j, d, s, Con{h, a}, pre ++ wire, after, bound, room, wide, cap, clean, rest, read_obs, start))
    case Con{S.FFixed64{+num, P.Word64{+hi, +lo}}, +tail} _:
      (vn, rest) = valid
      +h : S.FieldView = S.FFixed64{num, P.Word64{hi, lo}}
      +tag = Field.tag(num, 1)
      +v = Lane.lanes(4n, lo) ++ Lane.lanes(4n, hi)
      +wire = tag ++ v
      +left = pre ++ tag
      +r = Field.bytes(tail) ++ after
      +e = leaf_obs(n, t, pre, tag, v, Field.bytes(tail), after, obs)
      +short = N.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), bound, N.le_add_right(U32.to_nat(n), 3n), room)
      leaf(n, t, i, d, s, a, h, tail, pre, wire, after, obs, leaf_more(num, 1, n, t, i, pre, v, r, e, pos),
        Leaf.tagged(num, 1, n, t, i, d, s, a, Con{h, a}, P.Fixed64{P.Word64{hi, lo}}, pre, v, r, bound, short, wide, vn, {==}, e, pos, {==}, _ => {==},
          +j => read_obs => start => Leaf.fixed64(hi, lo, n, t, j, left, r, bound, short, wide, read_obs, start)),
        +j => start => read_obs => tree(tail, n, t, j, d, s, Con{h, a}, pre ++ wire, after, bound, room, wide, cap, clean, rest, read_obs, start))
    case Con{S.FBlob{+num, +m, +b}, +tail} _:
      (vn, (part_clean, rest)) = valid
      +h : S.FieldView = S.FBlob{num, m, b}
      +tag = Field.tag(num, 2)
      +v = Varint.wire(P.Word64{0, m}) ++ W.observe(m, b)
      +wire = tag ++ v
      +left = pre ++ tag
      +r = Field.bytes(tail) ++ after
      +e = leaf_obs(n, t, pre, tag, v, Field.bytes(tail), after, obs)
      +short = N.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), bound, N.le_add_right(U32.to_nat(n), 3n), room)
      leaf(n, t, i, d, s, a, h, tail, pre, wire, after, obs, leaf_more(num, 2, n, t, i, pre, v, r, e, pos),
        Leaf.tagged(num, 2, n, t, i, d, s, a, Con{h, a}, P.Blob{V.bytes(m, b)}, pre, v, r, bound, short, wide, vn, {==}, e, pos, {==}, _ => {==},
          +j => +read_obs => +start => Leaf.blob(m, b, n, t, j, left, r, bound, clean, part_clean, room, wide,
            blob_limit(m, b, n, t, j, left, r, bound, short, wide, cap, read_obs, start), read_obs, start)),
        +j => start => read_obs => tree(tail, n, t, j, d, s, Con{h, a}, pre ++ wire, after, bound, room, wide, cap, clean, rest, read_obs, start))
    case Con{S.FGroup{num, g}, tail} 0n:
      Empty.absurd(Run.Decoded(n, t, i, 0n, s, a, Con{S.FGroup{num, g}, tail}, pre), valid)
    case Con{S.FGroup{+num, +g}, +tail} 1n+ +p:
      (+vn, (inside, rest)) = valid
      +op = Field.tag(num, 3)
      +cl = Field.tag(num, 4)
      +body = Field.bytes(g)
      +r = Field.bytes(tail) ++ after
      +child_after = cl ++ r
      +left = pre ++ op
      +outer = body ++ (cl ++ Field.bytes(tail))
      +last = Field.bytes(tail)
      +e : {W.observe(n, t) == pre ++ (op ++ (body ++ child_after)) : String} =
        %Packed.append_assoc(cl, last, after) : {W.observe(n, t) == pre ++ (op ++ (body ++ _)) : String}
        %Packed.append_assoc(body, cl ++ last, after) : {W.observe(n, t) == pre ++ (op ++ _) : String}
        %Packed.append_assoc(op, outer, after) : {W.observe(n, t) == pre ++ _ : String}
        obs
      +short = N.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), bound, N.le_add_right(U32.to_nat(n), 3n), room)
      opened(num, n, t, i, p, s, a, g, tail, pre, after, bound, short, wide, vn, e,
        Run.open_group(num, n, t, i, p, s, a, pre, body ++ child_after, bound, short, wide, vn, e, pos),
        +j => start => read_obs => tree(g, n, t, j, p, Con{S.FFrame{num, a, 1n+p}, s}, Nil{}, left, child_after, bound, room, wide, cap, clean, inside, read_obs, start),
        +j => start => read_obs => tree(tail, n, t, j, 1n+p, s, Con{S.FGroup{num, g}, a}, (left ++ body) ++ cl, after, bound, room, wide, cap, clean, rest, read_obs, start))

def ge_of_eq(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {Cmp.is_ge(c) == True{} : Bool}:
  match c:
    case LT{}: h
    case EQ{}: {==}
    case GT{}: {==}

def eof(+n: U32, +t: Tree.Tree<U32>, +p: Nat, +d: Nat, +fs: List<&2, S.FieldView>) ->
    {P.decode.go(1n+p, Run.At(n, t, n, d, Nil{}, Run.accumulate(fs, Nil{}))) == Done{S.reify(fs)} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  +e = Equal.trans(Bool, U32.is_eq(n, n), Nat.is_eq(U32.to_nat(n), U32.to_nat(n)), True{}, L.u32_is_eq_nat(n, n), N.is_eq_refl(U32.to_nat(n)))
  %Equal.sym(Bool, U32.is_ge(n, n), True{}, ge_of_eq(U32.cmp(n, n), e)) :
    {P.decode.go(1n+p, P.DecodeState{_, C.cursor(Window.at(n, t, n)), d, Nil{}, S.reify(Run.accumulate(fs, Nil{}))}) ==
      Done{S.reify(fs)} : Result<&2, &1, P.Error, List<&1, P.Field>>}
  Equal.cong(List<&1, P.Field>, Result<&2, &1, P.Error, List<&1, P.Field>>, x => Done{x}, List.reverse(&1, P.Field, S.reify(Run.accumulate(fs, Nil{}))),
    S.reify(fs), Run.reverse_fields(fs))

def finish(+fs: List<&2, S.FieldView>, +n: U32, +t: Tree.Tree<U32>, +d: Nat, +size: {String.length(Field.bytes(fs)) == U32.to_nat(n) : Nat},
    done: Run.Decoded(n, t, 0, d, Nil{}, Nil{}, fs, SNil{})) ->
    {P.decode.go(1n+U32.to_nat(n), Run.At(n, t, 0, d, Nil{}, Nil{})) == Done{S.reify(fs)} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  (+j, (pos, trace)) = done
  +len = U32.to_nat(n)
  +wire = String.length(Field.bytes(fs))
  +count = Run.count(fs)
  +left = Nat.sub(len, count)
  +fuel : {Nat.add(count, 1n+left) == 1n+len : Nat} =
    Equal.trans(Nat, Nat.add(count, 1n+left), 1n+Nat.add(count, left), 1n+len, N.add_succ(count, left),
      Equal.cong(Nat, Nat, a => 1n+a, Nat.add(count, left), len, N.add_sub_of_le(count, len, (%size : N.le(count, _); Run.count_le(fs)))))
  +at_end = L.u32_to_nat_inj(j, n, Equal.trans(Nat, U32.to_nat(j), wire, len, pos, size))
  %fuel : {P.decode.go(_, Run.At(n, t, 0, d, Nil{}, Nil{})) == Done{S.reify(fs)} : Result<&2, &1, P.Error, List<&1, P.Field>>}
  Equal.trans(Result<&2, &1, P.Error, List<&1, P.Field>>, P.decode.go(Nat.add(count, 1n+left), Run.At(n, t, 0, d, Nil{}, Nil{})),
    P.decode.go(1n+left, Run.At(n, t, j, d, Nil{}, Run.accumulate(fs, Nil{}))), Done{S.reify(fs)}, trace(1n+left),
    (%Equal.sym(U32, j, n, at_end) : {P.decode.go(1n+left, Run.At(n, t, _, d, Nil{}, Run.accumulate(fs, Nil{}))) == Done{S.reify(fs)} : Result<&2, &1, P.Error, List<&1, P.Field>>};
     eof(n, t, left, d, fs)))

def le_word(+n: U32, +m: U32, h: N.le(U32.to_nat(n), U32.to_nat(m))) -> {U32.is_le(n, m) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(n, m), Nat.is_le(U32.to_nat(n), U32.to_nat(m)), L.u32_is_le_nat(n, m)) : {_ == True{} : Bool}
  h

def le_max(+n: U32, +cap: U32, +max: U32, h: N.le(U32.to_nat(n), U32.to_nat(U32.min(cap, max)))) -> {U32.is_le(n, max) == True{} : Bool}:
  le_word(n, max, N.le_trans(U32.to_nat(n), U32.to_nat(U32.min(cap, max)), U32.to_nat(max), h, Slice.min_le(cap, max)))

def decode(+fs: List<&2, S.FieldView>, +n: U32, +t: Tree.Tree<U32>, +d: Nat, +cap: U32, +bound: Nat,
    +fit: N.le(U32.to_nat(n), Cap.cap_at(cap)), room: N.lt(Nat.add(U32.to_nat(n), 3n), bound),
    wide: N.le(bound, L.pow2(32n)), valid: Field.Valid(fs, d), clean: W.canon(n, t), +obs: {W.observe(n, t) == Field.bytes(fs) : String}) ->
    {P.decode(V.bytes(n, t), cap, d) == Done{S.reify(fs)} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  +max = U32.min(cap, 2147483647)
  +ok = le_word(n, max, fit)
  +ec = le_max(n, cap, 2147483647, fit)
  %Equal.sym(Bool, U32.is_le(n, max), True{}, ok) :
    {P.decode.limit(_, V.bytes(n, t), n, d) == Done{S.reify(fs)} : Result<&2, &1, P.Error, List<&1, P.Field>>}
  finish(fs, n, t, d, Segment.size_observation(n, t, Field.bytes(fs), obs),
    tree(fs, n, t, 0, d, Nil{}, Nil{}, SNil{}, SNil{}, bound, room, wide, ec, clean, valid,
      (%Equal.sym(String, Field.bytes(fs) ++ SNil{}, Field.bytes(fs), Packed.append_nil(Field.bytes(fs))) : {W.observe(n, t) == _ : String}; obs), {==}))
