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
import ./varint-encode-proof.bend as V
import ./varint-wire-write-proof.bend as W
import ./varint-wire-capacity-proof.bend as Cap
import ./varint-roundtrip-proof.bend as Varint
import ./write-leaf-proof.bend as Leaf

def Out(+d: Nat, +fs: List<&2, S.FieldView>, +i: U32, +t: Tree.Tree<U32>, +cap: U32) -> Type:
  Cap.Encoded(P.encode.go(d, S.reify(fs), V.bytes(i, t), cap), W.observe(i, t) ++ Field.bytes(fs))

def Write(+wire: String, +cap: U32, +bound: Nat, -run: B.Bytes -> Result<&2, &1, P.Error, B.Bytes>) -> Type:
  @+i: U32 -> @+t: Tree.Tree<U32> -> W.canon(i, t) -> Leaf.Fit(i, wire, cap) -> Leaf.Room(i, wire, bound) ->
    Cap.Encoded(run(V.bytes(i, t)), W.observe(i, t) ++ wire)

def concat_at(+a: String, +b: String, +cap: U32, +bound: Nat,
    -first: B.Bytes -> Result<&2, &1, P.Error, B.Bytes>, -next: B.Bytes -> Result<&2, &1, P.Error, B.Bytes>,
    +i: U32, +t: Tree.Tree<U32>, canon: W.canon(i, t), +fit: Leaf.Fit(i, a ++ b, cap), +room: Leaf.Room(i, a ++ b, bound),
    left: Write(a, cap, bound, first), right: Write(b, cap, bound, next)) ->
    Cap.Encoded(Result.bind(&2, &1, P.Error, B.Bytes, B.Bytes, first(V.bytes(i, t)), next), W.observe(i, t) ++ (a ++ b)):
  Cap.join_write(i, t, a, b, cap, bound, first(V.bytes(i, t)), next, fit, room,
    left(i, t, canon, Cap.left_fit(i, a, b, cap, fit), Cap.left_room(i, a, b, bound, room)), right)

def concat(+a: String, +b: String, +cap: U32, +bound: Nat,
    -first: B.Bytes -> Result<&2, &1, P.Error, B.Bytes>, -next: B.Bytes -> Result<&2, &1, P.Error, B.Bytes>,
    left: Write(a, cap, bound, first), right: Write(b, cap, bound, next)) ->
    Write(a ++ b, cap, bound, in => Result.bind(&2, &1, P.Error, B.Bytes, B.Bytes, first(in), next)):
  +i => +t => canon => fit => room => concat_at(a, b, cap, bound, first, next, i, t, canon, fit, room, left, right)

def BaseWrite(+i: U32, +t: Tree.Tree<U32>) -> Type:
  Cap.Encoded(Done{V.bytes(i, t)}, W.observe(i, t) ++ SNil{})

def empty(+i: U32, +t: Tree.Tree<U32>, clean: W.canon(i, t)) -> BaseWrite(i, t):
  %Equal.sym(String, W.observe(i, t) ++ SNil{}, W.observe(i, t), Packed.append_nil(W.observe(i, t))) : Cap.Encoded(Done{V.bytes(i, t)}, _)
  (i, (t, ({==}, ({==}, clean))))

def plain(+d: Nat, +n: U32, -v: P.Value, +tail: List<&2, S.FieldView>, +i: U32, +t: Tree.Tree<U32>, +cap: U32, +bound: Nat, +wire: String,
    shape: {P.encode.go(d, Con{P.Field{n, v}, S.reify(tail)}, V.bytes(i, t), cap) ==
      Result.bind(&2, &1, P.Error, B.Bytes, B.Bytes, P.write_field(n, v, V.bytes(i, t), cap), b => P.encode.go(d, S.reify(tail), b, cap)) : Result<&2, &1, P.Error, B.Bytes>},
    clean: W.canon(i, t), fit: Leaf.Fit(i, wire ++ Field.bytes(tail), cap), room: Leaf.Room(i, wire ++ Field.bytes(tail), bound),
    head: Write(wire, cap, bound, b => P.write_field(n, v, b, cap)),
    rest: Write(Field.bytes(tail), cap, bound, b => P.encode.go(d, S.reify(tail), b, cap))) ->
    Cap.Encoded(P.encode.go(d, Con{P.Field{n, v}, S.reify(tail)}, V.bytes(i, t), cap), W.observe(i, t) ++ (wire ++ Field.bytes(tail))):
  %Equal.sym(Result<&2, &1, P.Error, B.Bytes>, P.encode.go(d, Con{P.Field{n, v}, S.reify(tail)}, V.bytes(i, t), cap),
      Result.bind(&2, &1, P.Error, B.Bytes, B.Bytes, P.write_field(n, v, V.bytes(i, t), cap), b => P.encode.go(d, S.reify(tail), b, cap)), shape) :
    Cap.Encoded(_, W.observe(i, t) ++ (wire ++ Field.bytes(tail)))
  concat_at(wire, Field.bytes(tail), cap, bound, b => P.write_field(n, v, b, cap), b => P.encode.go(d, S.reify(tail), b, cap), i, t, clean, fit, room, head, rest)

def NonGroup(v: P.Value) -> Type:
  match v:
    case P.Group{g}: Empty
    case _: Unit

def plain_step(d: Nat, +n: U32, v: P.Value, +tail: List<&2, S.FieldView>, +i: U32, +t: Tree.Tree<U32>, +cap: U32, ok: NonGroup(v)) ->
    {P.encode.go(d, Con{P.Field{n, v}, S.reify(tail)}, V.bytes(i, t), cap) ==
      Result.bind(&2, &1, P.Error, B.Bytes, B.Bytes, P.write_field(n, v, V.bytes(i, t), cap), b => P.encode.go(d, S.reify(tail), b, cap)) : Result<&2, &1, P.Error, B.Bytes>}:
  match d v:
    case +p P.Group{g}:
      Empty.absurd({P.encode.go(p, Con{P.Field{n, P.Group{g}}, S.reify(tail)}, V.bytes(i, t), cap) ==
        Result.bind(&2, &1, P.Error, B.Bytes, B.Bytes, P.write_field(n, P.Group{g}, V.bytes(i, t), cap), b => P.encode.go(p, S.reify(tail), b, cap)) : Result<&2, &1, P.Error, B.Bytes>}, ok)
    case 0n P.Varint{w}: {==}
    case 0n P.Fixed32{w}: {==}
    case 0n P.Fixed64{w}: {==}
    case 0n P.Blob{b}: {==}
    case 1n+p P.Varint{w}: {==}
    case 1n+p P.Fixed32{w}: {==}
    case 1n+p P.Fixed64{w}: {==}
    case 1n+p P.Blob{b}: {==}

def empty_at(d: Nat, +i: U32, +t: Tree.Tree<U32>, +cap: U32, clean: W.canon(i, t)) -> Out(d, Nil{}, i, t, cap):
  match d:
    case 0n: empty(i, t, clean)
    case 1n+p: empty(i, t, clean)

def group(+d: Nat, +n: U32, +inner: List<&2, S.FieldView>, +tail: List<&2, S.FieldView>, +i: U32, +t: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    +vn: Field.valid(n), clean: W.canon(i, t),
    fit: Leaf.Fit(i, Field.bytes(Con{S.FGroup{n, inner}, tail}), cap), room: Leaf.Room(i, Field.bytes(Con{S.FGroup{n, inner}, tail}), bound), +wide: N.le(bound, L.pow2(32n)),
    body: Write(Field.bytes(inner), cap, bound, b => P.encode.go(d, S.reify(inner), b, cap)),
    rest: Write(Field.bytes(tail), cap, bound, b => P.encode.go(1n+d, S.reify(tail), b, cap))) ->
    Out(1n+d, Con{S.FGroup{n, inner}, tail}, i, t, cap):
  +op = Field.tag(n, 3)
  +cl = Field.tag(n, 4)
  +children = Field.bytes(inner)
  +siblings = Field.bytes(tail)
  -start : B.Bytes -> Result<&2, &1, P.Error, B.Bytes> = b => P.write_tag(n, 3, b, cap)
  -close : B.Bytes -> Result<&2, &1, P.Error, B.Bytes> = b => P.write_tag(n, 4, b, cap)
  -nested : B.Bytes -> Result<&2, &1, P.Error, B.Bytes> = b => P.encode.go(d, S.reify(inner), b, cap)
  -next : B.Bytes -> Result<&2, &1, P.Error, B.Bytes> = b => P.encode.go(1n+d, S.reify(tail), b, cap)
  -closed : B.Bytes -> Result<&2, &1, P.Error, B.Bytes> = b => Result.bind(&2, &1, P.Error, B.Bytes, B.Bytes, close(b), next)
  -continue : B.Bytes -> Result<&2, &1, P.Error, B.Bytes> = b => Result.bind(&2, &1, P.Error, B.Bytes, B.Bytes, nested(b), closed)
  concat_at(op, children ++ (cl ++ siblings), cap, bound, start, continue, i, t, clean, fit, room,
    +j => +a => canon => fits => margin => Field.write_tag(n, 3, j, a, cap, bound, vn, canon, fits, margin, wide),
    concat(children, cl ++ siblings, cap, bound, nested, closed, body,
      concat(cl, siblings, cap, bound, close, next,
        +j => +a => canon => fits => margin => Field.write_tag(n, 4, j, a, cap, bound, vn, canon, fits, margin, wide), rest)))

def tree(fs: List<&2, S.FieldView>, +d: Nat, +i: U32, +t: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    valid: Field.Valid(fs, d), clean: W.canon(i, t), fits: Leaf.Fit(i, Field.bytes(fs), cap), room: Leaf.Room(i, Field.bytes(fs), bound), +wide: N.le(bound, L.pow2(32n))) ->
    Out(d, fs, i, t, cap):
  match fs d:
    case Nil{} _:
      empty_at(d, i, t, cap, clean)
    case Con{S.FVarint{+n, +w}, +tail} _:
      (vn, rest) = valid
      +wire = Field.tag(n, 0) ++ Varint.wire(w)
      plain(d, n, P.Varint{w}, tail, i, t, cap, bound, wire, plain_step(d, n, P.Varint{w}, tail, i, t, cap, Unit{}), clean, fits, room,
        +j => +a => canon => fit => margin => Leaf.varint(n, w, j, a, cap, bound, vn, canon, fit, margin, wide),
        +j => +a => canon => fit => margin => tree(tail, d, j, a, cap, bound, rest, canon, fit, margin, wide))
    case Con{S.FFixed32{+n, +w}, +tail} _:
      (vn, rest) = valid
      +wire = Field.tag(n, 5) ++ Lane.lanes(4n, w)
      plain(d, n, P.Fixed32{w}, tail, i, t, cap, bound, wire, plain_step(d, n, P.Fixed32{w}, tail, i, t, cap, Unit{}), clean, fits, room,
        +j => +a => canon => fit => margin => Leaf.fixed32(n, w, j, a, cap, bound, vn, canon, fit, margin, wide),
        +j => +a => canon => fit => margin => tree(tail, d, j, a, cap, bound, rest, canon, fit, margin, wide))
    case Con{S.FFixed64{+n, P.Word64{+h, +l}}, +tail} _:
      (vn, rest) = valid
      +wire = Field.tag(n, 1) ++ (Lane.lanes(4n, l) ++ Lane.lanes(4n, h))
      plain(d, n, P.Fixed64{P.Word64{h, l}}, tail, i, t, cap, bound, wire,
        plain_step(d, n, P.Fixed64{P.Word64{h, l}}, tail, i, t, cap, Unit{}), clean, fits, room,
        +j => +a => canon => fit => margin => Leaf.fixed64(n, h, l, j, a, cap, bound, vn, canon, fit, margin, wide),
        +j => +a => canon => fit => margin => tree(tail, d, j, a, cap, bound, rest, canon, fit, margin, wide))
    case Con{S.FBlob{+n, +m, +b}, +tail} _:
      (vn, (part, rest)) = valid
      +wire = Field.tag(n, 2) ++ (Varint.wire(P.Word64{0, m}) ++ W.observe(m, b))
      plain(d, n, P.Blob{V.bytes(m, b)}, tail, i, t, cap, bound, wire,
        plain_step(d, n, P.Blob{V.bytes(m, b)}, tail, i, t, cap, Unit{}), clean, fits, room,
        +j => +a => canon => fit => margin => Leaf.blob(n, m, b, j, a, cap, bound, vn, canon, part, fit, margin, wide),
        +j => +a => canon => fit => margin => tree(tail, d, j, a, cap, bound, rest, canon, fit, margin, wide))
    case Con{S.FGroup{n, inner}, tail} 0n:
      Empty.absurd(Out(0n, Con{S.FGroup{n, inner}, tail}, i, t, cap), valid)
    case Con{S.FGroup{+n, +inner}, +tail} 1n+ +p:
      (vn, (child, rest)) = valid
      group(p, n, inner, tail, i, t, cap, bound, vn, clean, fits, room, wide,
        +j => +a => canon => fit => margin => tree(inner, p, j, a, cap, bound, child, canon, fit, margin, wide),
        +j => +a => canon => fit => margin => tree(tail, 1n+p, j, a, cap, bound, rest, canon, fit, margin, wide))

def encode(+fs: List<&2, S.FieldView>, +d: Nat, +cap: U32, +bound: Nat,
    valid: Field.Valid(fs, d), fits: Leaf.Fit(0, Field.bytes(fs), cap), room: Leaf.Room(0, Field.bytes(fs), bound),
    wide: N.le(bound, L.pow2(32n))) ->
    Cap.Encoded(P.encode(S.reify(fs), cap, d), Field.bytes(fs)):
  tree(fs, d, 0, Tree.Leaf{0}, cap, bound, valid, {==}, fits, room, wide)
