# Bits.Writer on the tree model: an LSB-first write appends the field's bits to the stream.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- the code, word for word, on the tree model

def m.or(some: Bool, +t: Tree.Tree<U32>, +k: U32, +x: U32) -> Tree.Tree<U32>:
  match some:
    case True{}:
      Packed.set(t, k, U32.or(Tree.read(U32, t, k), x))
    case False{}:
      t

def m.put(+t: Tree.Tree<U32>, +k: U32, +x0: U32, +x1: U32) -> Tree.Tree<U32>:
  m.or(U32.is_ne(x1, 0), m.or(U32.is_ne(x0, 0), t, k, x0), (k + 1 : U32), x1)

def m.room(full: Bool, +t: Tree.Tree<U32>, +dep: U32) -> Tree.Tree<U32>:
  match full:
    case True{}:
      Tree.Node{t, Packed.fresh(U32.to_nat(dep))}
    case False{}:
      t

def m.rdep(full: Bool, +dep: U32) -> U32:
  match full:
    case True{}:
      (dep + 1 : U32)
    case False{}:
      dep

def full(+dep: U32, +pos: Nat, +n: U32) -> Bool:
  U32.is_lt(U32.shln(1, U32.to_nat(dep)), Bits.pos.words(Nat.add(pos, U32.to_nat(n))))

def mval(+n: U32, +v: U32) -> U32:
  U32.and(v, Bits.mask(n))

def x0(+pos: Nat, +n: U32, +v: U32) -> U32:
  U32.shln(mval(n, v), U32.to_nat(Bits.pos.offset(pos)))

def x1(+pos: Nat, +n: U32, +v: U32) -> U32:
  U32.shrn(mval(n, v), U32.to_nat((32 - Bits.pos.offset(pos) : U32)))

def wtree(+t: Tree.Tree<U32>, +dep: U32, +pos: Nat, +n: U32, +v: U32) -> Tree.Tree<U32>:
  m.put(m.room(full(dep, pos, n), t, dep), Bits.pos.index(pos), x0(pos, n, v), x1(pos, n, v))

def wdep(+dep: U32, +pos: Nat, +n: U32) -> U32:
  m.rdep(full(dep, pos, n), dep)

def or_bridge(some: Bool, +t: Tree.Tree<U32>, +k: U32, +x: U32) -> {Bits.or.if(some, Tree.reify(U32, t), k, x) == Tree.reify(U32, m.or(some, t, k, x)) : Array<U32>}:
  match some:
    case True{}:
      %Tree.tree_get(U32, t, k) : {Bits.or.of(k, x, _) == Tree.reify(U32, Packed.set(t, k, U32.or(Tree.read(U32, t, k), x))) : Array<U32>}
      %Packed.set_bridge(t, k, U32.or(Tree.read(U32, t, k), x)) : {_ == Tree.reify(U32, Packed.set(t, k, U32.or(Tree.read(U32, t, k), x))) : Array<U32>}
      {==}
    case False{}:
      {==}

def put_bridge(+t: Tree.Tree<U32>, +k: U32, +a: U32, +b: U32) -> {Bits.write.put(k, (a, b), Tree.reify(U32, t)) == Tree.reify(U32, m.put(t, k, a, b)) : Array<U32>}:
  +inner = m.or(U32.is_ne(a, 0), t, k, a)
  %Equal.sym(Array<U32>, Bits.or.if(U32.is_ne(a, 0), Tree.reify(U32, t), k, a), Tree.reify(U32, inner), or_bridge(U32.is_ne(a, 0), t, k, a)) : {Bits.or.if(U32.is_ne(b, 0), _, (k + 1 : U32), b) == Tree.reify(U32, m.put(t, k, a, b)) : Array<U32>}
  or_bridge(U32.is_ne(b, 0), inner, (k + 1 : U32), b)

def room_bridge(f: Bool, +t: Tree.Tree<U32>, +dep: U32, +pos: Nat) -> {Bits.room(f, Bits.Writer{Tree.reify(U32, t), dep, pos, False{}}) == Bits.Writer{Tree.reify(U32, m.room(f, t, dep)), m.rdep(f, dep), pos, False{}} : Bits.Writer}:
  match f:
    case True{}:
      %Packed.fresh_bridge(U32.to_nat(dep)) : {Bits.Writer{ANode{Tree.reify(U32, t), _}, (dep + 1 : U32), pos, False{}} == Bits.Writer{ANode{Tree.reify(U32, t), Tree.reify(U32, Packed.fresh(U32.to_nat(dep)))}, (dep + 1 : U32), pos, False{}} : Bits.Writer}
      {==}
    case False{}:
      {==}

def min_32.go(c: Bool, +n: U32, +ec: {U32.is_lt(n, 32) == c : Bool}, +h: MNat.le(U32.to_nat(n), 32n)) -> {Bool.pick(U32, c, n, 32) == n : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      +ge : MNat.le(32n, U32.to_nat(n)) = MNat.le_of_not_lt(U32.to_nat(n), 32n, (%Lemmas.u32_is_lt_nat(n, 32) : {_ == False{} : Bool}; ec))
      Equal.sym(U32, n, 32, Lemmas.u32_to_nat_inj(n, 32, MNat.le_antisymm(U32.to_nat(n), 32n, h, ge)))

def min_32(+n: U32, +h: MNat.le(U32.to_nat(n), 32n)) -> {U32.min(n, 32) == n : U32}:
  match n:
    case U32{+x}:
      min_32.go(U32.is_lt(U32{x}, 32), U32{x}, {==}, h)

# Writer.lsb on a writer in LSB order, as the tree model.
def lsb_bridge(+t: Tree.Tree<U32>, +dep: U32, +pos: Nat, +n: U32, +v: U32, +hn: MNat.le(U32.to_nat(n), 32n)) -> {Bits.Writer.lsb(Bits.Writer{Tree.reify(U32, t), dep, pos, False{}}, n, v) == Bits.Writer{Tree.reify(U32, wtree(t, dep, pos, n, v)), wdep(dep, pos, n), Nat.add(pos, U32.to_nat(n)), False{}} : Bits.Writer}:
  +f = full(dep, pos, n)
  +t1 = m.room(f, t, dep)
  +d1 = m.rdep(f, dep)
  +k = Bits.pos.index(pos)
  -rhs : Bits.Writer = Bits.Writer{Tree.reify(U32, wtree(t, dep, pos, n, v)), wdep(dep, pos, n), Nat.add(pos, U32.to_nat(n)), False{}}
  %Equal.sym(U32, U32.min(n, 32), n, min_32(n, hn)) : {Bits.write.at(False{}, Bits.room(U32.is_lt(U32.shln(1, U32.to_nat(dep)), Bits.pos.words(Nat.add(pos, U32.to_nat(_)))), Bits.Writer{Tree.reify(U32, t), dep, pos, False{}}), _, v) == rhs : Bits.Writer}
  %Equal.sym(Bits.Writer, Bits.room(f, Bits.Writer{Tree.reify(U32, t), dep, pos, False{}}), Bits.Writer{Tree.reify(U32, t1), d1, pos, False{}}, room_bridge(f, t, dep, pos)) : {Bits.write.at(False{}, _, n, v) == rhs : Bits.Writer}
  %Equal.sym(Array<U32>, Bits.write.put(k, (x0(pos, n, v), x1(pos, n, v)), Tree.reify(U32, t1)), Tree.reify(U32, m.put(t1, k, x0(pos, n, v), x1(pos, n, v))), put_bridge(t1, k, x0(pos, n, v), x1(pos, n, v))) : {Bits.Writer{_, d1, Nat.add(pos, U32.to_nat(n)), False{}} == rhs : Bits.Writer}
  {==}
