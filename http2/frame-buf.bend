# The nine header bytes as a word tree. Same writes as the bytes model, so a proof can name this tree.
import Base
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def set.go(t: Tree.Tree<U32>, +n: U32, +i: U32, +v: U32, z: Bool) -> Tree.Tree<U32>:
  match t z:
    case Tree.Leaf{x} _:
      Tree.Leaf{v}
    case Tree.Node{xs, ys} True{}:
      Tree.Node{set.go(xs, U32.shr(n), i, v, U32.is_lt(i, U32.shr(U32.shr(n)))), ys}
    case Tree.Node{xs, ys} False{}:
      Tree.Node{xs, set.go(ys, U32.shr(n), U32.sub(i, U32.shr(n)), v, U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))))}

def set(+t: Tree.Tree<U32>, +i: U32, +v: U32) -> Tree.Tree<U32>:
  set.go(t, Tree.size(U32, t), Tree.J(i, Tree.size(U32, t)), v, Tree.Z(i, Tree.size(U32, t)))

def poke(+t: Tree.Tree<U32>, +i: U32, +v: U32) -> Tree.Tree<U32>:
  +w = Tree.read(U32, t, U32.shrn(i, 2n))
  +sh = Bytes.shift(i)
  set(t, U32.shrn(i, 2n), U32.or(U32.and(w, U32.xor(U32.shln(255, sh), 4294967295)), U32.shln(Bytes.b8(v), sh)))

def fresh(d: Nat) -> Tree.Tree<U32>:
  match d:
    case 0n:
      Tree.Leaf{0}
    case 1n++p:
      Tree.Node{fresh(p), fresh(p)}

def alloc(+n: U32) -> Tree.Tree<U32>:
  fresh(Bytes.depth(Bytes.words(n)))

def t0(+n: U32) -> Tree.Tree<U32>:
  alloc(n)

def t1(+n: U32, +len: U32) -> Tree.Tree<U32>:
  poke(t0(n), 2, len)

def t2(+n: U32, +len: U32) -> Tree.Tree<U32>:
  poke(t1(n, len), 1, U32.shrn(len, 8n))

def t3(+n: U32, +len: U32) -> Tree.Tree<U32>:
  poke(t2(n, len), 0, U32.shrn(len, 16n))

def t4(+n: U32, +len: U32, +kind: U32) -> Tree.Tree<U32>:
  poke(t3(n, len), 3, kind)

def t5(+n: U32, +len: U32, +kind: U32, +flags: U32) -> Tree.Tree<U32>:
  poke(t4(n, len, kind), 4, flags)

def t6(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32) -> Tree.Tree<U32>:
  poke(t5(n, len, kind, flags), 8, id)

def t7(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32) -> Tree.Tree<U32>:
  poke(t6(n, len, kind, flags, id), 7, U32.shrn(id, 8n))

def t8(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32) -> Tree.Tree<U32>:
  poke(t7(n, len, kind, flags, id), 6, U32.shrn(id, 16n))

def t9(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32) -> Tree.Tree<U32>:
  poke(t8(n, len, kind, flags, id), 5, U32.shrn(id, 24n))

def header(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32) -> Bytes.Bytes:
  Bytes.Bytes{n, Tree.reify(U32, t9(n, len, kind, flags, id))}
