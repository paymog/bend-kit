import Base
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-fill-proof.bend as F
import ./huff-cursors-proof.bend as C

type Tables is Data:
  Tables{root: A.Tree, sub: A.Tree}

def pack(sym: U32, len: U32) -> U32:
  U32.or(U32.shln(sym, 5n), len)

def reify(ts: Tables) -> Array<U32> & Array<U32>:
  Tables{t, sub} = ts
  (A.build(t), A.build(sub))

def step_size(msb: Bool, len: U32) -> U32:
  Bool.pick(U32, msb, 1, U32.shln(1, U32.to_nat(len)))

def repetitions(max: U32, len: U32) -> Nat:
  U32.to_nat(U32.shln(1, U32.to_nat(U32.sub(max, len))))

def short_position(+msb: Bool, +root: U32, +len: U32, +code: U32) -> U32:
  Bool.pick(U32, msb, U32.shln(code, U32.to_nat(U32.sub(root, len))), B.rev(U32.to_nat(len), code, 0))

def sub_position(+msb: Bool, +root: U32, +max: U32, +len: U32, +code: U32, e: U32) -> U32:
  +tail = U32.sub(len, root)
  +lo = U32.sub(max, len)
  +start = Bool.pick(U32, msb, U32.shln(U32.and(code, U32.sub(U32.shln(1, U32.to_nat(tail)), 1)), U32.to_nat(lo)), U32.shrn(B.rev(U32.to_nat(len), code, 0), U32.to_nat(root)))
  U32.add(U32.shrn(e, 5n), start)

def short_write(+msb: Bool, +root: U32, +sym: U32, +len: U32, +code: U32, t: A.Tree) -> A.Tree:
  F.fill(repetitions(root, len), t, short_position(msb, root, len, code), step_size(msb, len), pack(sym, len))

def long_write(+msb: Bool, +root: U32, +max: U32, +sym: U32, +len: U32, +code: U32, e: U32, sub: A.Tree) -> A.Tree:
  F.fill(repetitions(max, len), sub, sub_position(msb, root, max, len, code, e), step_size(msb, U32.sub(len, root)), pack(sym, len))

def assign_put(+msb: Bool, +root: U32, +sym: U32, +len: U32, +n: A.Tree, +t: A.Tree) ->
    {B.assign.put(msb, root, sym, len, (A.build(n), A.get(n, len)), A.build(t)) ==
      (A.build(C.bump(n, len)), A.build(short_write(msb, root, sym, len, A.get(n, len), t))) : Array<U32> & Array<U32>}:
  +code = A.get(n, len)
  %Equal.sym(Array<U32>, Array.set(U32, A.build(n), len, U32.add(code, 1)), A.build(C.bump(n, len)), A.set_bridge(n, len, U32.add(code, 1))) :
    {(_, B.fill(repetitions(root, len), A.build(t), short_position(msb, root, len, code), step_size(msb, len), pack(sym, len))) ==
      (A.build(C.bump(n, len)), A.build(short_write(msb, root, sym, len, code, t))) : Array<U32> & Array<U32>}
  Equal.cong(Array<U32>, Array<U32> & Array<U32>, a => (A.build(C.bump(n, len)), a),
    B.fill(repetitions(root, len), A.build(t), short_position(msb, root, len, code), step_size(msb, len), pack(sym, len)),
    A.build(short_write(msb, root, sym, len, code, t)),
    F.bridge(repetitions(root, len), t, short_position(msb, root, len, code), step_size(msb, len), pack(sym, len)))

def assign_tail(+msb: Bool, +root: U32, +max: U32, +sym: U32, +len: U32, +n: A.Tree, +t: A.Tree, +sub: A.Tree) ->
    {B.assign.tail(msb, root, max, sym, len, A.get(n, len), A.build(n), A.build(sub), (A.build(t), A.get(t, B.prefix(msb, root, len, A.get(n, len))))) ==
      (A.build(C.bump(n, len)), A.build(t), A.build(long_write(msb, root, max, sym, len, A.get(n, len), A.get(t, B.prefix(msb, root, len, A.get(n, len))), sub))) : Array<U32> & Array<U32> & Array<U32>}:
  +code = A.get(n, len)
  +e = A.get(t, B.prefix(msb, root, len, code))
  +pos = sub_position(msb, root, max, len, code, e)
  +step = step_size(msb, U32.sub(len, root))
  +f = repetitions(max, len)
  +v = pack(sym, len)
  %Equal.sym(Array<U32>, Array.set(U32, A.build(n), len, U32.add(code, 1)), A.build(C.bump(n, len)), A.set_bridge(n, len, U32.add(code, 1))) :
    {(_, A.build(t), B.fill(f, A.build(sub), pos, step, v)) ==
      (A.build(C.bump(n, len)), A.build(t), A.build(long_write(msb, root, max, sym, len, code, e, sub))) : Array<U32> & Array<U32> & Array<U32>}
  Equal.cong(Array<U32>, Array<U32> & Array<U32> & Array<U32>, a => (A.build(C.bump(n, len)), A.build(t), a),
    B.fill(f, A.build(sub), pos, step, v), A.build(long_write(msb, root, max, sym, len, code, e, sub)), F.bridge(f, sub, pos, step, v))

def assign_long(+msb: Bool, +root: U32, +max: U32, +sym: U32, +len: U32, +n: A.Tree, +t: A.Tree, +sub: A.Tree) ->
    {B.assign.long(msb, root, max, sym, len, A.build(t), A.build(sub), Array.get(U32, A.build(n), len)) ==
      (A.build(C.bump(n, len)), A.build(t), A.build(long_write(msb, root, max, sym, len, A.get(n, len), A.get(t, B.prefix(msb, root, len, A.get(n, len))), sub))) : Array<U32> & Array<U32> & Array<U32>}:
  +code = A.get(n, len)
  +i = B.prefix(msb, root, len, code)
  +e = A.get(t, i)
  %Equal.sym(Array<U32> & U32, Array.get(U32, A.build(n), len), (A.build(n), code), A.get_bridge(n, len)) :
    {B.assign.long(msb, root, max, sym, len, A.build(t), A.build(sub), _) ==
      (A.build(C.bump(n, len)), A.build(t), A.build(long_write(msb, root, max, sym, len, code, e, sub))) : Array<U32> & Array<U32> & Array<U32>}
  %Equal.sym(Array<U32> & U32, Array.get(U32, A.build(t), i), (A.build(t), e), A.get_bridge(t, i)) :
    {B.assign.tail(msb, root, max, sym, len, code, A.build(n), A.build(sub), _) ==
      (A.build(C.bump(n, len)), A.build(t), A.build(long_write(msb, root, max, sym, len, code, e, sub))) : Array<U32> & Array<U32> & Array<U32>}
  assign_tail(msb, root, max, sym, len, n, t, sub)

type Assignment is Data:
  Assignment{n: A.Tree, t: A.Tree, sub: A.Tree}

def state(a: Assignment) -> Array<U32> & Array<U32> & Array<U32>:
  Assignment{n, t, sub} = a
  (A.build(n), A.build(t), A.build(sub))

def short_update(zero: Bool, +msb: Bool, +root: U32, +sym: U32, +len: U32, +n: A.Tree, +t: A.Tree, +sub: A.Tree) -> Assignment:
  match zero:
    case True{}:
      Assignment{n, t, sub}
    case False{}:
      Assignment{C.bump(n, len), short_write(msb, root, sym, len, A.get(n, len), t), sub}

def update(long: Bool, +msb: Bool, +root: U32, +max: U32, +sym: U32, +len: U32, +n: A.Tree, +t: A.Tree, +sub: A.Tree) -> Assignment:
  match long:
    case False{}:
      short_update(U32.is_eq(len, 0), msb, root, sym, len, n, t, sub)
    case True{}:
      +code = A.get(n, len)
      Assignment{C.bump(n, len), t, long_write(msb, root, max, sym, len, code, A.get(t, B.prefix(msb, root, len, code)), sub)}

def short_bridge(zero: Bool, +msb: Bool, +root: U32, +sym: U32, +len: U32, +n: A.Tree, +t: A.Tree, +sub: A.Tree) ->
    {B.assign.short(A.build(sub), B.assign.one(zero, msb, root, sym, len, (A.build(n), A.build(t)))) == state(short_update(zero, msb, root, sym, len, n, t, sub)) : Array<U32> & Array<U32> & Array<U32>}:
  match zero:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Array<U32> & U32, Array.get(U32, A.build(n), len), (A.build(n), A.get(n, len)), A.get_bridge(n, len)) :
        {B.assign.short(A.build(sub), B.assign.put(msb, root, sym, len, _, A.build(t))) == state(short_update(False{}, msb, root, sym, len, n, t, sub)) : Array<U32> & Array<U32> & Array<U32>}
      Equal.cong(Array<U32> & Array<U32>, Array<U32> & Array<U32> & Array<U32>, a => B.assign.short(A.build(sub), a),
        B.assign.put(msb, root, sym, len, (A.build(n), A.get(n, len)), A.build(t)),
        (A.build(C.bump(n, len)), A.build(short_write(msb, root, sym, len, A.get(n, len), t))),
        assign_put(msb, root, sym, len, n, t))

def step(long: Bool, +msb: Bool, +root: U32, +max: U32, +sym: U32, +len: U32, +n: A.Tree, +t: A.Tree, +sub: A.Tree) ->
    {B.assign.split(long, msb, root, max, sym, len, A.build(n), A.build(t), A.build(sub)) == state(update(long, msb, root, max, sym, len, n, t, sub)) : Array<U32> & Array<U32> & Array<U32>}:
  match long:
    case False{}:
      short_bridge(U32.is_eq(len, 0), msb, root, sym, len, n, t, sub)
    case True{}:
      assign_long(msb, root, max, sym, len, n, t, sub)

def done(a: Assignment) -> Tables:
  Assignment{n, t, sub} = a
  Tables{t, sub}

def consume(+msb: Bool, +root: U32, +max: U32, +sym: U32, +len: U32, a: Assignment) -> Assignment:
  Assignment{n, t, sub} = a
  update(U32.is_gt(len, root), msb, root, max, sym, len, n, t, sub)

def run(xs: List<&2, B.Code>, +msb: Bool, +root: U32, +max: U32, a: Assignment) -> Tables:
  match xs:
    case Nil{}:
      done(a)
    case Con{B.Code{s, l}, t}:
      run(t, msb, root, max, consume(msb, root, max, s, l, a))

def bridge(xs: List<&2, B.Code>, +msb: Bool, +root: U32, +max: U32, +a: Assignment) ->
    {B.assign.two(xs, msb, root, max, state(a)) == reify(run(xs, msb, root, max, a)) : Array<U32> & Array<U32>}:
  match xs a:
    case Nil{} Assignment{n, t, sub}:
      {==}
    case Con{B.Code{+s, +l}, +rest} Assignment{+n, +t, +sub}:
      +b = update(U32.is_gt(l, root), msb, root, max, s, l, n, t, sub)
      %Equal.sym(Array<U32> & Array<U32> & Array<U32>, B.assign.split(U32.is_gt(l, root), msb, root, max, s, l, A.build(n), A.build(t), A.build(sub)), state(b), step(U32.is_gt(l, root), msb, root, max, s, l, n, t, sub)) :
        {B.assign.two(rest, msb, root, max, _) == reify(run(rest, msb, root, max, b)) : Array<U32> & Array<U32>}
      bridge(rest, msb, root, max, b)
