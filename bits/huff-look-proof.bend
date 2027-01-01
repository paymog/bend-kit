import Base
import ./bits.bend as B
import ./array-proof.bend as A

def tag(e: U32) -> U32:
  U32.and(e, 31)

def target(+msb: Bool, +max: U32, w: U32, e: U32) -> U32:
  +width = U32.sub(max, 9)
  +all = B.field(msb, max, w)
  +i = Bool.pick(U32, msb, U32.and(all, U32.sub(U32.shln(1, U32.to_nat(width)), 1)), U32.shrn(all, 9n))
  U32.add(U32.shrn(e, 5n), i)

def select(long: Bool, +msb: Bool, +max: U32, +w: U32, +e: U32, sub: A.Tree) -> U32:
  match long:
    case False{}:
      e
    case True{}:
      A.get(sub, target(msb, max, w, e))

def root(+msb: Bool, +max: U32, w: U32, t: A.Tree) -> U32:
  A.get(t, B.field(msb, U32.min(max, 9), w))

def entry(+msb: Bool, +max: U32, +w: U32, t: A.Tree, sub: A.Tree) -> U32:
  +e = root(msb, max, w, t)
  select(U32.is_eq(tag(e), 31), msb, max, w, e, sub)

def sub_read(long: Bool, +msb: Bool, +max: U32, +w: U32, +e: U32, +sub: A.Tree) ->
    {B.decode.sub(long, msb, max, w, e, A.build(sub)) == (A.build(sub), select(long, msb, max, w, e, sub)) : Array<U32> & U32}:
  match long:
    case False{}:
      {==}
    case True{}:
      A.get_bridge(sub, target(msb, max, w, e))

def look(+msb: Bool, +max: U32, +total: Nat, +left: Nat, +original: Nat, +last: Maybe<&2, Bool>, +w: U32, -buf: Array<U32>, +t: A.Tree, +sub: A.Tree) ->
    {B.decode.look(msb, max, total, left, original, last, A.build(t), A.build(sub), (buf, w)) ==
      B.decode.hit(msb, max, total, left, original, last, buf, A.build(sub), (A.build(t), entry(msb, max, w, t, sub))) : B.Huff & B.Reader & Maybe<&2, U32>}:
  +i = B.field(msb, U32.min(max, 9), w)
  +e = root(msb, max, w, t)
  +long = U32.is_eq(tag(e), 31)
  %Equal.sym(Array<U32> & U32, Array.get(U32, A.build(t), i), (A.build(t), e), A.get_bridge(t, i)) :
    {B.decode.root(msb, max, total, left, original, last, w, buf, A.build(sub), _) ==
      B.decode.hit(msb, max, total, left, original, last, buf, A.build(sub), (A.build(t), entry(msb, max, w, t, sub))) : B.Huff & B.Reader & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, B.decode.sub(long, msb, max, w, e, A.build(sub)), (A.build(sub), select(long, msb, max, w, e, sub)), sub_read(long, msb, max, w, e, sub)) :
    {B.decode.found(msb, max, total, left, original, last, buf, A.build(t), _) ==
      B.decode.hit(msb, max, total, left, original, last, buf, A.build(sub), (A.build(t), entry(msb, max, w, t, sub))) : B.Huff & B.Reader & Maybe<&2, U32>}
  {==}
