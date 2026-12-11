import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/lane-proof.bend as Lane
import ../bytes/append-proof.bend as Packed
import ./protobuf.bend as P
import ./state-view-proof.bend as State
import ./varint-encode-proof.bend as V
import ./varint-wire-write-proof.bend as W
import ./varint-wire-capacity-proof.bend as Cap
import ./varint-roundtrip-proof.bend as Varint
import ./tag-proof.bend as Tag
import ./wire-cursor-proof.bend as Window
import ./cursor-proof.bend as C

def tag_word(+n: U32, +k: U32) -> P.Word64:
  P.Word64{0, U32.or(U32.shln(n, 3n), k)}

def tag(+n: U32, +k: U32) -> String:
  Varint.wire(tag_word(n, k))

def bytes(fs: List<&2, State.FieldView>) -> String:
  match fs:
    case Nil{}: SNil{}
    case Con{State.FVarint{n, w}, tail}:
      (tag(n, 0) ++ Varint.wire(w)) ++ bytes(tail)
    case Con{State.FFixed64{n, P.Word64{h, l}}, tail}:
      (tag(n, 1) ++ (Lane.lanes(4n, l) ++ Lane.lanes(4n, h))) ++ bytes(tail)
    case Con{State.FBlob{n, +len, t}, tail}:
      (tag(n, 2) ++ (Varint.wire(P.Word64{0, len}) ++ W.observe(len, t))) ++ bytes(tail)
    case Con{State.FFixed32{n, w}, tail}:
      (tag(n, 5) ++ Lane.lanes(4n, w)) ++ bytes(tail)
    case Con{State.FGroup{+n, inner}, tail}:
      tag(n, 3) ++ (bytes(inner) ++ (tag(n, 4) ++ bytes(tail)))

def valid(+n: U32) -> Data:
  {P.valid_number(n) == True{} : Bool}

def Valid(fs: List<&2, State.FieldView>, +depth: Nat) -> Type:
  match fs:
    case Nil{}: Unit
    case Con{State.FVarint{n, w}, tail}: valid(n) & Valid(tail, depth)
    case Con{State.FFixed32{n, w}, tail}: valid(n) & Valid(tail, depth)
    case Con{State.FFixed64{n, w}, tail}: valid(n) & Valid(tail, depth)
    case Con{State.FBlob{n, len, t}, tail}: valid(n) & W.canon(len, t) & Valid(tail, depth)
    case Con{State.FGroup{n, inner}, tail}:
      match depth:
        case 0n: Empty
        case 1n+d: valid(n) & Valid(inner, d) & Valid(tail, 1n+d)

def write_tag(+n: U32, +k: U32, +i: U32, +t: Tree.Tree<U32>, +cap: U32, +bound: Nat, valid_number: valid(n), clean: W.canon(i, t),
    fits: N.le(Cap.size(i, tag(n, k)), Cap.cap_at(cap)), room: N.lt(Nat.add(Cap.size(i, tag(n, k)), 3n), bound), wide: N.le(bound, L.pow2(32n))) ->
    Cap.Encoded(P.write_tag(n, k, V.bytes(i, t), cap), W.observe(i, t) ++ tag(n, k)):
  %Equal.sym(Bool, P.valid_number(n), True{}, valid_number) : Cap.Encoded(P.write_tag.valid(_, n, k, V.bytes(i, t), cap), W.observe(i, t) ++ tag(n, k))
  Cap.encode(tag_word(n, k), i, t, cap, bound, clean, fits, room, wide)

def tag_result(+n: U32, +k: U32, +j: C.PbWindow, +d: Nat, +s: List<&2, State.FrameView>, +a: List<&2, State.FieldView>, vn: valid(n),
    split: {U32.shrn(U32.or(U32.shln(n, 3n), k), 3n) == n : U32} & {U32.and(U32.or(U32.shln(n, 3n), k), 7) == k : U32}) ->
    {P.decode.step.tag(d, State.frames(s), State.reify(a), (C.cursor(j), tag_word(n, k))) ==
      P.decode.step.kind(k, C.cursor(j), d, State.frames(s), State.reify(a), n) : Result<&2, &1, P.Error, P.DecodeState>}:
  (num, kind) = split
  +word = U32.or(U32.shln(n, 3n), k)
  -out : Result<&2, &1, P.Error, P.DecodeState> = P.decode.step.kind(k, C.cursor(j), d, State.frames(s), State.reify(a), n)
  %Equal.sym(U32, U32.shrn(word, 3n), n, num) :
    {P.decode.step.valid(P.valid_number(_), U32.and(word, 7), C.cursor(j), d, State.frames(s), State.reify(a), _) == out :
      Result<&2, &1, P.Error, P.DecodeState>}
  %Equal.sym(U32, U32.and(word, 7), k, kind) :
    {P.decode.step.valid(P.valid_number(n), _, C.cursor(j), d, State.frames(s), State.reify(a), n) == out :
      Result<&2, &1, P.Error, P.DecodeState>}
  %Equal.sym(Bool, P.valid_number(n), True{}, vn) :
    {P.decode.step.valid(_, k, C.cursor(j), d, State.frames(s), State.reify(a), n) == out :
      Result<&2, &1, P.Error, P.DecodeState>}
  {==}

def tag_kind(+n: U32, +k: U32, +c: C.PbWindow, +j: C.PbWindow, +d: Nat, +s: List<&2, State.FrameView>, +a: List<&2, State.FieldView>,
    +vn: valid(n), vk: {U32.and(k, 7) == k : U32},
    read: {P.read_varint32(C.cursor(c)) == Done{(C.cursor(j), tag_word(n, k))} : Result<&2, &1, P.Error, B.Cursor & P.Word64>}) ->
    {P.decode.step(C.cursor(c), d, State.frames(s), State.reify(a)) ==
      P.decode.step.kind(k, C.cursor(j), d, State.frames(s), State.reify(a), n) : Result<&2, &1, P.Error, P.DecodeState>}:
  -tagged : Result<&2, &1, P.Error, B.Cursor & P.Word64> = Done{(C.cursor(j), tag_word(n, k))}
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & P.Word64>, P.read_varint32(C.cursor(c)), tagged, read) :
    {Result.bind(&2, &1, P.Error, B.Cursor & P.Word64, P.DecodeState, _, t => P.decode.step.tag(d, State.frames(s), State.reify(a), t)) ==
      P.decode.step.kind(k, C.cursor(j), d, State.frames(s), State.reify(a), n) : Result<&2, &1, P.Error, P.DecodeState>}
  tag_result(n, k, j, d, s, a, vn, Tag.split(n, k, Tag.valid_fits(n, vn), vk))
