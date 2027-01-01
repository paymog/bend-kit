import Base
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-cursors-proof.bend as C
import ./huff-assign-proof.bend as Assign
import ./huff-reserve-proof.bend as Res

def clone(t: A.Tree) -> {Array.clone(U32, A.build(t)) == (A.build(t), A.build(t)) : Array<U32> & Array<U32>}:
  match t:
    case A.Leaf{v}:
      {==}
    case A.Node{+x, +y}:
      %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, A.build(x)), (A.build(x), A.build(x)), clone(x)) :
        {Array.clone.node(U32, _, Array.clone(U32, A.build(y))) == (A.build(A.Node{x, y}), A.build(A.Node{x, y})) : Array<U32> & Array<U32>}
      %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, A.build(y)), (A.build(y), A.build(y)), clone(y)) :
        {Array.clone.node(U32, (A.build(x), A.build(x)), _) == (A.build(A.Node{x, y}), A.build(A.Node{x, y})) : Array<U32> & Array<U32>}
      {==}

def reserved(+msb: Bool, +max: U32, +root: U32, +xs: List<&2, B.Code>, +n: A.Tree, r: Res.Layout) -> Assign.Tables:
  Res.Reserved{t, used} = r
  Assign.run(xs, msb, root, max, Assign.Assignment{n, t, A.zeros(B.depth(16n, used, 0n))})

def large(+msb: Bool, +max: U32, +xs: List<&2, B.Code>, +n: A.Tree) -> Assign.Tables:
  +root = U32.min(max, 9)
  reserved(msb, max, root, xs, n, Res.run(xs, msb, root, max, n, Res.Reserved{A.zeros(U32.to_nat(root)), 0}))

def tables(small: Bool, +msb: Bool, +max: U32, +xs: List<&2, B.Code>, +n: A.Tree) -> Assign.Tables:
  match small:
    case True{}:
      Assign.run(xs, msb, max, max, Assign.Assignment{n, A.zeros(U32.to_nat(max)), A.zeros(0n)})
    case False{}:
      large(msb, max, xs, n)

def allocate_sub(+msb: Bool, +max: U32, +root: U32, +xs: List<&2, B.Code>, +n: A.Tree, +t: A.Tree, +d: Nat) ->
    {B.build.done(msb, max, B.assign.two(xs, msb, root, max, (A.build(n), A.build(t), Array.new(U32, d, 0)))) ==
      B.build.done(msb, max, Assign.reify(Assign.run(xs, msb, root, max, Assign.Assignment{n, t, A.zeros(d)}))) : B.Huff}:
  +a : Assign.Assignment = Assign.Assignment{n, t, A.zeros(d)}
  %A.zeros_bridge(d) :
    {B.build.done(msb, max, B.assign.two(xs, msb, root, max, (A.build(n), A.build(t), _))) ==
      B.build.done(msb, max, Assign.reify(Assign.run(xs, msb, root, max, a))) : B.Huff}
  Equal.cong(Array<U32> & Array<U32>, B.Huff, r => B.build.done(msb, max, r),
    B.assign.two(xs, msb, root, max, Assign.state(a)), Assign.reify(Assign.run(xs, msb, root, max, a)),
    Assign.bridge(xs, msb, root, max, a))

def reserved_bridge(+msb: Bool, +max: U32, +root: U32, +xs: List<&2, B.Code>, +n: A.Tree, +r: Res.Layout) ->
    {B.build.reserved(msb, max, root, xs, A.build(n), Res.pair(r)) == B.build.done(msb, max, Assign.reify(reserved(msb, max, root, xs, n, r))) : B.Huff}:
  match r:
    case Res.Reserved{+t, +used}:
      allocate_sub(msb, max, root, xs, n, t, B.depth(16n, used, 0n))

def large_bridge(+msb: Bool, +max: U32, +xs: List<&2, B.Code>, +n: A.Tree) ->
    {B.build.two(msb, max, xs, A.build(n)) == B.build.done(msb, max, Assign.reify(large(msb, max, xs, n))) : B.Huff}:
  +root = U32.min(max, 9)
  +z = A.zeros(U32.to_nat(root))
  %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, A.build(n)), (A.build(n), A.build(n)), clone(n)) :
    {B.build.cloned(msb, max, root, xs, _) == B.build.done(msb, max, Assign.reify(large(msb, max, xs, n))) : B.Huff}
  %A.zeros_bridge(U32.to_nat(root)) :
    {B.build.reserved(msb, max, root, xs, A.build(n), B.reserve(xs, msb, root, max, (A.build(n), _, 0))) ==
      B.build.done(msb, max, Assign.reify(large(msb, max, xs, n))) : B.Huff}
  +r = Res.run(xs, msb, root, max, n, Res.Reserved{z, 0})
  %Equal.sym(Array<U32> & U32, B.reserve(xs, msb, root, max, (A.build(n), A.build(z), 0)), Res.pair(r),
    Res.bridge(xs, msb, root, max, n, Res.Reserved{z, 0})) :
    {B.build.reserved(msb, max, root, xs, A.build(n), _) == B.build.done(msb, max, Assign.reify(large(msb, max, xs, n))) : B.Huff}
  reserved_bridge(msb, max, root, xs, n, r)

def choose(small: Bool, +msb: Bool, +max: U32, +xs: List<&2, B.Code>, +n: A.Tree) ->
    {B.build.choose(small, msb, max, xs, A.build(n)) == B.build.done(msb, max, Assign.reify(tables(small, msb, max, xs, n))) : B.Huff}:
  match small:
    case False{}:
      large_bridge(msb, max, xs, n)
    case True{}:
      +a : Assign.Assignment = Assign.Assignment{n, A.zeros(U32.to_nat(max)), A.zeros(0n)}
      %A.zeros_bridge(U32.to_nat(max)) :
        {B.build.done(msb, max, B.assign.two(xs, msb, max, max, (A.build(n), _, ALeaf{0}))) ==
          B.build.done(msb, max, Assign.reify(Assign.run(xs, msb, max, max, a))) : B.Huff}
      Equal.cong(Array<U32> & Array<U32>, B.Huff, r => B.build.done(msb, max, r), B.assign.two(xs, msb, max, max, Assign.state(a)),
        Assign.reify(Assign.run(xs, msb, max, max, a)), Assign.bridge(xs, msb, max, max, a))

def model_huff(+msb: Bool, +max: U32, +xs: List<&2, B.Code>, cursor: C.Cursors) -> Maybe<&1, B.Huff>:
  match cursor:
    case C.CursorTable{n, False{}}:
      None{}
    case C.CursorTable{n, True{}}:
      Some{B.build.done(msb, max, Assign.reify(tables(U32.is_le(max, 9), msb, max, xs, n)))}

def model_encoder(+xs: List<&2, B.Code>, cursor: C.Cursors) -> Maybe<&2, List<&2, B.Encoding>>:
  match cursor:
    case C.CursorTable{n, False{}}:
      None{}
    case C.CursorTable{n, True{}}:
      Some{C.ordered(xs, n)}

def decoder_next(+msb: Bool, +max: U32, +xs: List<&2, B.Code>, +cursor: C.Cursors) ->
    {B.build.next(msb, max, xs, C.reify(cursor)) == model_huff(msb, max, xs, cursor) : Maybe<&1, B.Huff>}:
  match cursor:
    case C.CursorTable{n, False{}}:
      {==}
    case C.CursorTable{+n, True{}}:
      Equal.cong(B.Huff, Maybe<&1, B.Huff>, h => Some{h}, B.build.choose(U32.is_le(max, 9), msb, max, xs, A.build(n)),
        B.build.done(msb, max, Assign.reify(tables(U32.is_le(max, 9), msb, max, xs, n))), choose(U32.is_le(max, 9), msb, max, xs, n))

def encoder_next(+xs: List<&2, B.Code>, +cursor: C.Cursors) ->
    {B.encode.next(xs, C.reify(cursor)) == model_encoder(xs, cursor) : Maybe<&2, List<&2, B.Encoding>>}:
  match cursor:
    case C.CursorTable{n, False{}}:
      {==}
    case C.CursorTable{+n, True{}}:
      %C.order(xs, n, Nil{}) : {Some{B.encode.go(xs, (A.build(n), Nil{}))} == Some{_} : Maybe<&2, List<&2, B.Encoding>>}
      Equal.cong(List<&2, B.Encoding>, Maybe<&2, List<&2, B.Encoding>>, es => Some{es},
        B.encode.go(xs, (A.build(n), Nil{})), C.plan(xs, n, Nil{}), C.encode(xs, n, Nil{}))

def model_short(b: Bool, +msb: Bool, +max: U32, +xs: List<&2, B.Code>) -> Maybe<&1, B.Huff>:
  match b:
    case False{}:
      None{}
    case True{}:
      model_huff(msb, max, xs, C.build(xs))

def model_encode_short(b: Bool, +xs: List<&2, B.Code>) -> Maybe<&2, List<&2, B.Encoding>>:
  match b:
    case False{}:
      None{}
    case True{}:
      model_encoder(xs, C.build(xs))

def decoder_short(b: Bool, +msb: Bool, +max: U32, +xs: List<&2, B.Code>) ->
    {B.build.short(b, msb, max, xs) == model_short(b, msb, max, xs) : Maybe<&1, B.Huff>}:
  match b:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Array<U32> & Bool, B.next.go(17n, 1, 0, 1, True{}, Array.new(U32, 5n, 0), Array.get(U32, B.count(xs, Array.new(U32, 5n, 0)), 0)), C.reify(C.build(xs)), C.build_bridge(xs)) :
        {B.build.next(msb, max, xs, _) == model_short(True{}, msb, max, xs) : Maybe<&1, B.Huff>}
      decoder_next(msb, max, xs, C.build(xs))

def encoder_short(b: Bool, +xs: List<&2, B.Code>) ->
    {B.encode.short(b, xs) == model_encode_short(b, xs) : Maybe<&2, List<&2, B.Encoding>>}:
  match b:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Array<U32> & Bool, B.next.go(17n, 1, 0, 1, True{}, Array.new(U32, 5n, 0), Array.get(U32, B.count(xs, Array.new(U32, 5n, 0)), 0)), C.reify(C.build(xs)), C.build_bridge(xs)) :
        {B.encode.next(xs, _) == model_encode_short(True{}, xs) : Maybe<&2, List<&2, B.Encoding>>}
      encoder_next(xs, C.build(xs))

def decoder(+msb: Bool, +xs: List<&2, B.Code>) ->
    {B.Huff.from_codes(msb, xs) == model_short(U32.is_le(B.lens.max(xs, 0), 16), msb, B.lens.max(xs, 0), xs) : Maybe<&1, B.Huff>}:
  +max = B.lens.max(xs, 0)
  decoder_short(U32.is_le(max, 16), msb, max, xs)

def encoder(+xs: List<&2, B.Code>) ->
    {B.Huff.encode_codes(xs) == model_encode_short(U32.is_le(B.lens.max(xs, 0), 16), xs) : Maybe<&2, List<&2, B.Encoding>>}:
  encoder_short(U32.is_le(B.lens.max(xs, 0), 16), xs)
