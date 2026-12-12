import Base
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-count-proof.bend as Count

type Cursors is Data:
  CursorTable{tree: A.Tree, ok: Bool}

def reify(c: Cursors) -> Array<U32> & Bool:
  CursorTable{n, ok} = c
  (A.build(n), ok)

def next(f: Nat, +l: U32, +q: U32, +code: U32, +slots: U32, +ok: Bool, n: A.Tree, +hist: A.Tree) -> Cursors:
  match f:
    case 0n:
      CursorTable{n, ok}
    case 1n+p:
      +v = A.get(hist, q)
      +nx = U32.shln(U32.add(code, v), 1n)
      next(p, U32.add(l, 1), l, nx, U32.mul(U32.sub(slots, v), 2), Bool.and(ok, U32.is_le(v, slots)), A.set(n, l, nx), hist)

def bridge(f: Nat, +l: U32, +q: U32, +code: U32, +slots: U32, +ok: Bool, +n: A.Tree, +hist: A.Tree) ->
    {B.next.go(f, l, code, slots, ok, A.build(n), Array.get(U32, A.build(hist), q)) == reify(next(f, l, q, code, slots, ok, n, hist)) : Array<U32> & Bool}:
  match f:
    case 0n:
      %Equal.sym(Array<U32> & U32, Array.get(U32, A.build(hist), q), (A.build(hist), A.get(hist, q)), A.get_bridge(hist, q)) :
        {B.next.go(0n, l, code, slots, ok, A.build(n), _) == (A.build(n), ok) : Array<U32> & Bool}
      {==}
    case 1n+ +p:
      +v = A.get(hist, q)
      +nx = U32.shln(U32.add(code, v), 1n)
      +left = U32.mul(U32.sub(slots, v), 2)
      +valid = Bool.and(ok, U32.is_le(v, slots))
      %Equal.sym(Array<U32> & U32, Array.get(U32, A.build(hist), q), (A.build(hist), v), A.get_bridge(hist, q)) :
        {B.next.go(1n+p, l, code, slots, ok, A.build(n), _) == reify(next(1n+p, l, q, code, slots, ok, n, hist)) : Array<U32> & Bool}
      %Equal.sym(Array<U32>, Array.set(U32, A.build(n), l, nx), A.build(A.set(n, l, nx)), A.set_bridge(n, l, nx)) :
        {B.next.go(p, U32.add(l, 1), nx, left, valid, _, Array.get(U32, A.build(hist), l)) == reify(next(1n+p, l, q, code, slots, ok, n, hist)) : Array<U32> & Bool}
      bridge(p, U32.add(l, 1), l, nx, left, valid, A.set(n, l, nx), hist)

def build(xs: List<&2, B.Code>) -> Cursors:
  next(17n, 1, 0, 0, 1, True{}, A.zeros(5n), Count.table(xs, A.zeros(5n)))

def build_bridge(+xs: List<&2, B.Code>) ->
    {B.next.go(17n, 1, 0, 1, True{}, Array.new(U32, 5n, 0), Array.get(U32, B.count(xs, Array.new(U32, 5n, 0)), 0)) == reify(build(xs)) : Array<U32> & Bool}:
  %Equal.sym(Array<U32>, A.build(A.zeros(5n)), Array.new(U32, 5n, 0), A.zeros_bridge(5n)) :
    {B.next.go(17n, 1, 0, 1, True{}, _, Array.get(U32, B.count(xs, _), 0)) == reify(build(xs)) : Array<U32> & Bool}
  %Equal.sym(Array<U32>, B.count(xs, A.build(A.zeros(5n))), A.build(Count.table(xs, A.zeros(5n))), Count.bridge(xs, A.zeros(5n))) :
    {B.next.go(17n, 1, 0, 1, True{}, A.build(A.zeros(5n)), Array.get(U32, _, 0)) == reify(build(xs)) : Array<U32> & Bool}
  bridge(17n, 1, 0, 0, 1, True{}, A.zeros(5n), Count.table(xs, A.zeros(5n)))

def bump(+n: A.Tree, +len: U32) -> A.Tree:
  A.set(n, len, U32.add(A.get(n, len), 1))

def stamp(+n: A.Tree, sym: U32, +len: U32) -> B.Encoding:
  B.Encoding{sym, len, A.get(n, len)}

def pick(-T: Type, b: Bool, yes: Unit -> T, no: Unit -> T) -> T:
  match b:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

def plan(xs: List<&2, B.Code>, +n: A.Tree, +es: List<&2, B.Encoding>) -> List<&2, B.Encoding>:
  match xs:
    case Nil{}:
      List.reverse(&2, B.Encoding, es)
    case Con{B.Code{+s, +l}, +t}:
      pick(List<&2, B.Encoding>, U32.is_eq(l, 0), u => plan(t, n, es), u => plan(t, bump(n, l), Con{stamp(n, s, l), es}))

def emit(z: Bool, +n: A.Tree, +sym: U32, +len: U32, +es: List<&2, B.Encoding>) -> Array<U32> & List<&2, B.Encoding>:
  match z:
    case True{}:
      (A.build(n), es)
    case False{}:
      (A.build(bump(n, len)), Con{stamp(n, sym, len), es})

def emit_bridge(z: Bool, +n: A.Tree, +sym: U32, +len: U32, +es: List<&2, B.Encoding>) ->
    {B.encode.one(z, sym, len, (A.build(n), es)) == emit(z, n, sym, len, es) : Array<U32> & List<&2, B.Encoding>}:
  match z:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Array<U32> & U32, Array.get(U32, A.build(n), len), (A.build(n), A.get(n, len)), A.get_bridge(n, len)) :
        {B.encode.put(sym, len, es, _) == emit(False{}, n, sym, len, es) : Array<U32> & List<&2, B.Encoding>}
      Equal.cong(Array<U32>, Array<U32> & List<&2, B.Encoding>, a => (a, Con{stamp(n, sym, len), es}),
        Array.set(U32, A.build(n), len, U32.add(A.get(n, len), 1)), A.build(bump(n, len)), A.set_bridge(n, len, U32.add(A.get(n, len), 1)))

def emit_proof(z: Bool, +n: A.Tree, +sym: U32, +len: U32, +es: List<&2, B.Encoding>, +tail: List<&2, B.Code>,
    rec: @a: A.Tree -> @ys: List<&2, B.Encoding> -> {B.encode.go(tail, (A.build(a), ys)) == plan(tail, a, ys) : List<&2, B.Encoding>}) ->
    {B.encode.go(tail, emit(z, n, sym, len, es)) == pick(List<&2, B.Encoding>, z,
      u => plan(tail, n, es), u => plan(tail, bump(n, len), Con{stamp(n, sym, len), es})) : List<&2, B.Encoding>}:
  match z:
    case True{}:
      rec(n, es)
    case False{}:
      rec(bump(n, len), Con{stamp(n, sym, len), es})

def encode(xs: List<&2, B.Code>, +n: A.Tree, +es: List<&2, B.Encoding>) ->
    {B.encode.go(xs, (A.build(n), es)) == plan(xs, n, es) : List<&2, B.Encoding>}:
  match xs:
    case Nil{}:
      {==}
    case Con{B.Code{+sym, +len}, +t}:
      +z = U32.is_eq(len, 0)
      %Equal.sym(Array<U32> & List<&2, B.Encoding>, B.encode.one(z, sym, len, (A.build(n), es)), emit(z, n, sym, len, es), emit_bridge(z, n, sym, len, es)) :
        {B.encode.go(t, _) == plan(Con{B.Code{sym, len}, t}, n, es) : List<&2, B.Encoding>}
      emit_proof(z, n, sym, len, es, t, a => ys => encode(t, a, ys))

def ordered(xs: List<&2, B.Code>, +n: A.Tree) -> List<&2, B.Encoding>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{B.Code{+s, +l}, +t}:
      pick(List<&2, B.Encoding>, U32.is_eq(l, 0), u => ordered(t, n), u => Con{stamp(n, s, l), ordered(t, bump(n, l))})

def order_step(z: Bool, +n: A.Tree, +s: U32, +l: U32, +t: List<&2, B.Code>, +es: List<&2, B.Encoding>,
    tail: @a: A.Tree -> @acc: List<&2, B.Encoding> -> {plan(t, a, acc) == List.reverse.go(&2, B.Encoding, acc, ordered(t, a)) : List<&2, B.Encoding>}) ->
    {pick(List<&2, B.Encoding>, z, u => plan(t, n, es), u => plan(t, bump(n, l), Con{stamp(n, s, l), es})) ==
      List.reverse.go(&2, B.Encoding, es, pick(List<&2, B.Encoding>, z, u => ordered(t, n), u => Con{stamp(n, s, l), ordered(t, bump(n, l))})) : List<&2, B.Encoding>}:
  match z:
    case True{}:
      tail(n, es)
    case False{}:
      tail(bump(n, l), Con{stamp(n, s, l), es})

def order(xs: List<&2, B.Code>, +n: A.Tree, +es: List<&2, B.Encoding>) ->
    {plan(xs, n, es) == List.reverse.go(&2, B.Encoding, es, ordered(xs, n)) : List<&2, B.Encoding>}:
  match xs:
    case Nil{}:
      {==}
    case Con{B.Code{+s, +l}, +t}:
      order_step(U32.is_eq(l, 0), n, s, l, t, es, a => acc => order(t, a, acc))
