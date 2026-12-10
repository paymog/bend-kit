import Base
import ./tar.bend as Tar
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# Read the same words that the checksum loop sees, without mutating the tree.
def sum(f: Nat, +t: Tree.Tree<U32>, +k: U32, +a: U32) -> U32:
  match f:
    case 0n:
      a
    case 1n+p:
      sum(p, t, U32.add(k, 1), U32.add(a, Tar.wsum(Tree.read(U32, t, k))))

def sum.go(f: Nat, +t: Tree.Tree<U32>, +k: U32, +a: U32) ->
  {Tar.bsum.go(f, Array.get(U32, Tree.reify(U32, t), k), k, a) == (Tree.reify(U32, t), sum(f, t, k, a)) : Array<U32> & U32}:
  match f:
    case 0n:
      %Tree.tree_get(U32, t, k) : {Tar.bsum.go(0n, _, k, a) == (Tree.reify(U32, t), a) : Array<U32> & U32}
      {==}
    case 1n+p:
      %Tree.tree_get(U32, t, k) : {Tar.bsum.go(1n+p, _, k, a) == (Tree.reify(U32, t), sum(1n+p, t, k, a)) : Array<U32> & U32}
      sum.go(p, t, U32.add(k, 1), U32.add(a, Tar.wsum(Tree.read(U32, t, k))))

type Oct is Data:
  Oct{phase: U32, value: U32, ok: Bool}

def oct.step(s: Oct, +c: U32) -> Oct:
  Oct{+ph, +a, ok} = s
  +live = U32.is_ne(ph, 2)
  +dig = live && Bytes.in(48, c, 55)
  +bad = live && Bool.not(Bytes.in(48, c, 55) || (U32.is_eq(c, 32) || U32.is_eq(c, 0)))
  +over = dig && U32.is_lt(536870911, a)
  Oct{Bool.pick(U32, live, Bool.pick(U32, dig, 1, Bool.pick(U32, U32.is_eq(ph, 0) && U32.is_eq(c, 32), 0, 2)), 2),
    Bool.pick(U32, dig, ((a << 3n) .|. (c - 48) : U32), a), ok && Bool.not(bad || over)}

def oct.read(f: Nat, +t: Tree.Tree<U32>, +j: U32, s: Oct) -> Oct:
  match f:
    case 0n:
      s
    case 1n+p:
      oct.read(p, t, U32.add(j, 1), oct.step(s, Packed.peek(t, j)))

def oct.last(+t: Tree.Tree<U32>, s: Oct) -> Array<U32> & U32 & Bool:
  Oct{p, a, ok} = s
  (Tree.reify(U32, t), a, ok)

def oct.actual(+f: Nat, +t: Tree.Tree<U32>, +j: U32, s: Oct) -> Array<U32> & U32 & Bool:
  Oct{ph, a, ok} = s
  Tar.oct.go(f, Bytes.peek(Tree.reify(U32, t), j), j, ph, a, ok)

def oct.bridge(f: Nat, +t: Tree.Tree<U32>, +j: U32, +s: Oct) ->
  {oct.actual(f, t, j, s) == oct.last(t, oct.read(f, t, j, s)) : Array<U32> & U32 & Bool}:
  match f s:
    case 0n Oct{+ph, +a, +ok}:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), Hub.peek(t, j)) :
        {Tar.oct.go(0n, _, j, ph, a, ok) == (Tree.reify(U32, t), a, ok) : Array<U32> & U32 & Bool}
      {==}
    case 1n+p Oct{+ph, +a, +ok}:
      +s1 = {Oct{ph, a, ok} : Oct}
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), Hub.peek(t, j)) :
        {Tar.oct.go(1n+p, _, j, ph, a, ok) == oct.last(t, oct.read(1n+p, t, j, s1)) : Array<U32> & U32 & Bool}
      oct.bridge(p, t, U32.add(j, 1), oct.step(s1, Packed.peek(t, j)))
