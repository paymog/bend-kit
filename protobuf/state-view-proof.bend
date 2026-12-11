import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ../lemmas/array.bend as Tree
import ./protobuf.bend as P
import ./cursor-proof.bend as C

type FieldView is Data:
  FVarint{number: U32, word: P.Word64}
  FFixed32{number: U32, word: U32}
  FFixed64{number: U32, word: P.Word64}
  FBlob{number: U32, length: U32, tree: Tree.Tree<U32>}
  FGroup{number: U32, children: List<&2, FieldView>}

def reify(fs: List<&2, FieldView>) -> List<&1, P.Field>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{FVarint{n, v}, t}:
      Con{P.Field{n, P.Varint{v}}, reify(t)}
    case Con{FFixed32{n, v}, t}:
      Con{P.Field{n, P.Fixed32{v}}, reify(t)}
    case Con{FFixed64{n, v}, t}:
      Con{P.Field{n, P.Fixed64{v}}, reify(t)}
    case Con{FBlob{n, len, buf}, t}:
      Con{P.Field{n, P.Blob{B.Bytes{len, Tree.reify(U32, buf)}}}, reify(t)}
    case Con{FGroup{n, inner}, t}:
      Con{P.Field{n, P.Group{reify(inner)}}, reify(t)}

def Fields(-fs: List<&1, P.Field>) -> Type:
  &v: List<&2, FieldView> -> {reify(v) == fs : List<&1, P.Field>}

def prefix(+head: FieldView, -f: P.Field, -tail: List<&1, P.Field>,
    shape: @-v: List<&2, FieldView> -> {reify(Con{head, v}) == Con{f, reify(v)} : List<&1, P.Field>}, ts: Fields(tail)) -> Fields(Con{f, tail}):
  (+t, e) = ts
  (Con{head, t}, (%e : {reify(Con{head, t}) == Con{f, _} : List<&1, P.Field>}; shape(t)))

def blob(+n: U32, +len: U32, -buf: Array<U32>, -tail: List<&1, P.Field>,
    data: Tree.Snapshot(U32, buf), ts: Fields(tail)) -> Fields(Con{P.Field{n, P.Blob{B.Bytes{len, buf}}}, tail}):
  match data:
    case Tuple{+tr, Tuple{+eq, original}}:
      prefix(FBlob{n, len, tr}, P.Field{n, P.Blob{B.Bytes{len, buf}}}, tail,
        t => Equal.cong(Array<U32>, List<&1, P.Field>, a => Con{P.Field{n, P.Blob{B.Bytes{len, a}}}, reify(t)}, Tree.reify(U32, tr), buf, eq), ts)

def group(+n: U32, -inner: List<&1, P.Field>, -tail: List<&1, P.Field>, gs: Fields(inner), ts: Fields(tail)) -> Fields(Con{P.Field{n, P.Group{inner}}, tail}):
  (+g, eq) = gs
  prefix(FGroup{n, g}, P.Field{n, P.Group{inner}}, tail,
    t => Equal.cong(List<&1, P.Field>, List<&1, P.Field>, a => Con{P.Field{n, P.Group{a}}, reify(t)}, reify(g), inner, eq), ts)

def fields(fs: List<&1, P.Field>) -> Fields(fs):
  match fs:
    case Nil{}:
      (Nil{}, {==})
    case Con{P.Field{+n, P.Varint{+w}}, t}:
      prefix(FVarint{n, w}, P.Field{n, P.Varint{w}}, t, v => {==}, fields(t))
    case Con{P.Field{+n, P.Fixed32{+w}}, t}:
      prefix(FFixed32{n, w}, P.Field{n, P.Fixed32{w}}, t, v => {==}, fields(t))
    case Con{P.Field{+n, P.Fixed64{+w}}, t}:
      prefix(FFixed64{n, w}, P.Field{n, P.Fixed64{w}}, t, v => {==}, fields(t))
    case Con{P.Field{+n, P.Blob{B.Bytes{+len, buf}}}, t}:
      blob(n, len, buf, t, Tree.snapshot(U32, buf), fields(t))
    case Con{P.Field{+n, P.Group{g}}, t}:
      group(n, g, t, fields(g), fields(t))

type FrameView is Data:
  FFrame{number: U32, outer: List<&2, FieldView>, depth: Nat}

def frames(v: List<&2, FrameView>) -> List<&1, P.Frame>:
  match v:
    case Nil{}:
      Nil{}
    case Con{FFrame{n, out, dep}, tail}:
      Con{P.Frame{n, reify(out), dep}, frames(tail)}

def Frames(-v: List<&1, P.Frame>) -> Type:
  &s: List<&2, FrameView> -> {frames(s) == v : List<&1, P.Frame>}

def frame_head(+n: U32, +dep: Nat, -out: List<&1, P.Field>, -tail: List<&1, P.Frame>,
    a: Fields(out), b: Frames(tail)) -> Frames(Con{P.Frame{n, out, dep}, tail}):
  (+x, ex) = a
  (+y, ey) = b
  +v : List<&2, FrameView> = Con{FFrame{n, x, dep}, y}
  p : {frames(v) == Con{P.Frame{n, out, dep}, tail} : List<&1, P.Frame>} =
    %ex : {frames(v) == Con{P.Frame{n, _, dep}, tail} : List<&1, P.Frame>}
    %ey : {frames(v) == Con{P.Frame{n, reify(x), dep}, _} : List<&1, P.Frame>}
    {==}
  (v, p)

def frame_list(v: List<&1, P.Frame>) -> Frames(v):
  match v:
    case Nil{}:
      (Nil{}, {==})
    case Con{P.Frame{+n, out, +dep}, tail}:
      frame_head(n, dep, out, tail, fields(out), frame_list(tail))

type StateView is Data:
  FState{end: Bool, window: C.PbWindow, depth: Nat, stack: List<&2, FrameView>, acc: List<&2, FieldView>}

def state(v: StateView) -> P.DecodeState:
  FState{e, w, d, s, a} = v
  P.DecodeState{e, C.cursor(w), d, frames(s), reify(a)}

def State(-s: P.DecodeState) -> Type:
  &v: StateView -> {state(v) == s : P.DecodeState}

def window_state(+e: Bool, +d: Nat, +n: U32, -buf: Array<U32>, +p: U32, +start: U32, +end: U32,
    -s: List<&1, P.Frame>, -a: List<&1, P.Field>, data: Tree.Snapshot(U32, buf), sf: Frames(s), af: Fields(a)) ->
    State(P.DecodeState{e, B.Cursor{B.Bytes{n, buf}, p, start, end}, d, s, a}):
  match data sf af:
    case Tuple{+t, Tuple{+et, unused}} Tuple{+sl, es} Tuple{+al, ea}:
      +v : StateView = FState{e, C.PbWindow{n, t, p, start, end}, d, sl, al}
      proof : {state(v) == P.DecodeState{e, B.Cursor{B.Bytes{n, buf}, p, start, end}, d, s, a} : P.DecodeState} =
        %et : {state(v) == P.DecodeState{e, B.Cursor{B.Bytes{n, _}, p, start, end}, d, s, a} : P.DecodeState}
        %es : {state(v) == P.DecodeState{e, C.cursor(C.PbWindow{n, t, p, start, end}), d, _, a} : P.DecodeState}
        %ea : {state(v) == P.DecodeState{e, C.cursor(C.PbWindow{n, t, p, start, end}), d, frames(sl), _} : P.DecodeState}
        {==}
      (v, proof)

def snapshot(s: P.DecodeState) -> State(s):
  P.DecodeState{+e, B.Cursor{B.Bytes{+n, buf}, +p, +start, +end}, +d, stk, acc} = s
  window_state(e, d, n, buf, p, start, end, stk, acc, Tree.snapshot(U32, buf), frame_list(stk), fields(acc))
