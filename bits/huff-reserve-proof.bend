import Base
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-cursors-proof.bend as C

type Layout is Data:
  Reserved{t: A.Tree, used: U32}

def pair(r: Layout) -> Array<U32> & U32:
  Reserved{t, used} = r
  (A.build(t), used)

def pointer(used: U32) -> U32:
  U32.or(U32.shln(used, 5n), 31)

def size(root: U32, max: U32) -> U32:
  U32.shln(1, U32.to_nat(U32.sub(max, root)))

def claim(empty: Bool, +i: U32, +width: U32, +used: U32, +t: A.Tree) -> Layout:
  match empty:
    case True{}:
      Reserved{A.set(t, i, pointer(used)), U32.add(used, width)}
    case False{}:
      Reserved{t, used}

def enter(+i: U32, +width: U32, +used: U32, +t: A.Tree) -> Layout:
  claim(U32.is_eq(A.get(t, i), 0), i, width, used, t)

def claim_bridge(empty: Bool, +i: U32, +width: U32, +used: U32, +t: A.Tree) ->
    {B.reserve.hit(empty, i, width, used, A.build(t)) == pair(claim(empty, i, width, used, t)) : Array<U32> & U32}:
  match empty:
    case True{}:
      Equal.cong(Array<U32>, Array<U32> & U32, a => (a, U32.add(used, width)),
        Array.set(U32, A.build(t), i, pointer(used)), A.build(A.set(t, i, pointer(used))), A.set_bridge(t, i, pointer(used)))
    case False{}:
      {==}

def reserve(long: Bool, +msb: Bool, +root: U32, +max: U32, +len: U32, +code: U32, +t: A.Tree, +used: U32) -> Layout:
  match long:
    case False{}:
      Reserved{t, used}
    case True{}:
      enter(B.prefix(msb, root, len, code), size(root, max), used, t)

def reserve_bridge(long: Bool, +msb: Bool, +root: U32, +max: U32, +len: U32, +code: U32, +t: A.Tree, +used: U32) ->
    {B.reserve.long(long, msb, root, max, len, code, A.build(t), used) == pair(reserve(long, msb, root, max, len, code, t, used)) : Array<U32> & U32}:
  match long:
    case False{}:
      {==}
    case True{}:
      +i = B.prefix(msb, root, len, code)
      +width = size(root, max)
      %Equal.sym(Array<U32> & U32, Array.get(U32, A.build(t), i), (A.build(t), A.get(t, i)), A.get_bridge(t, i)) :
        {B.reserve.entry(i, width, used, _) == pair(enter(i, width, used, t)) : Array<U32> & U32}
      claim_bridge(U32.is_eq(A.get(t, i), 0), i, width, used, t)

def join(+n: A.Tree, r: Layout) -> Array<U32> & Array<U32> & U32:
  Reserved{t, used} = r
  (A.build(n), A.build(t), used)

def join_pair(n: A.Tree, r: Layout) -> {B.reserve.state(A.build(n), pair(r)) == join(n, r) : Array<U32> & Array<U32> & U32}:
  match r:
    case Reserved{t, used}:
      {==}

def next(+msb: Bool, +root: U32, +max: U32, +len: U32, +n: A.Tree, +t: A.Tree, +used: U32) -> Layout:
  reserve(U32.is_gt(len, root), msb, root, max, len, A.get(n, len), t, used)

def next_bridge(+msb: Bool, +root: U32, +max: U32, +len: U32, +n: A.Tree, +t: A.Tree, +used: U32) ->
    {B.reserve.one(msb, root, max, len, A.build(t), used, Array.get(U32, A.build(n), len)) == join(C.bump(n, len), next(msb, root, max, len, n, t, used)) : Array<U32> & Array<U32> & U32}:
  +code = A.get(n, len)
  +b = U32.is_gt(len, root)
  %Equal.sym(Array<U32> & U32, Array.get(U32, A.build(n), len), (A.build(n), code), A.get_bridge(n, len)) :
    {B.reserve.one(msb, root, max, len, A.build(t), used, _) == join(C.bump(n, len), next(msb, root, max, len, n, t, used)) : Array<U32> & Array<U32> & U32}
  %Equal.sym(Array<U32>, Array.set(U32, A.build(n), len, U32.add(code, 1)), A.build(C.bump(n, len)), A.set_bridge(n, len, U32.add(code, 1))) :
    {B.reserve.state(_, B.reserve.long(b, msb, root, max, len, code, A.build(t), used)) == join(C.bump(n, len), next(msb, root, max, len, n, t, used)) : Array<U32> & Array<U32> & U32}
  %join_pair(C.bump(n, len), next(msb, root, max, len, n, t, used)) :
    {B.reserve.state(A.build(C.bump(n, len)), B.reserve.long(b, msb, root, max, len, code, A.build(t), used)) == _ : Array<U32> & Array<U32> & U32}
  Equal.cong(Array<U32> & U32, Array<U32> & Array<U32> & U32, r => B.reserve.state(A.build(C.bump(n, len)), r),
    B.reserve.long(b, msb, root, max, len, code, A.build(t), used), pair(next(msb, root, max, len, n, t, used)),
    reserve_bridge(b, msb, root, max, len, code, t, used))

def run(xs: List<&2, B.Code>, +msb: Bool, +root: U32, +max: U32, +n: A.Tree, r: Layout) -> Layout:
  match xs r:
    case Nil{} Reserved{t, used}:
      Reserved{t, used}
    case Con{B.Code{s, +len}, tail} Reserved{t, used}:
      run(tail, msb, root, max, C.bump(n, len), next(msb, root, max, len, n, t, used))

def bridge(xs: List<&2, B.Code>, +msb: Bool, +root: U32, +max: U32, +n: A.Tree, +r: Layout) ->
    {B.reserve(xs, msb, root, max, join(n, r)) == pair(run(xs, msb, root, max, n, r)) : Array<U32> & U32}:
  match xs r:
    case Nil{} Reserved{t, used}:
      {==}
    case Con{B.Code{s, +len}, +tail} Reserved{+t, +used}:
      +r2 = next(msb, root, max, len, n, t, used)
      %Equal.sym(Array<U32> & Array<U32> & U32, B.reserve.one(msb, root, max, len, A.build(t), used, Array.get(U32, A.build(n), len)),
        join(C.bump(n, len), r2), next_bridge(msb, root, max, len, n, t, used)) :
        {B.reserve(tail, msb, root, max, _) == pair(run(tail, msb, root, max, C.bump(n, len), r2)) : Array<U32> & U32}
      bridge(tail, msb, root, max, C.bump(n, len), r2)
