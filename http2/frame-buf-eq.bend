# The shared header tree is the bytes model's header tree.
import Base
import ./frame-buf.bend as Buf
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bytes/bytes.bend as Local

def depth_go_eq(f: Nat, more: Bool, +w: U32, +d: Nat, +cap: U32) ->
    {Bytes.depth.go(f, more, w, d, cap) == Local.depth.go(f, more, w, d, cap) : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      match more:
        case False{}:
          {==}
        case True{}:
          depth_go_eq(p, U32.is_lt((cap * 2 : U32), w), w, 1n+d, (cap * 2 : U32))

def depth_eq(+w: U32) -> {Bytes.depth(w) == Local.depth(w) : Nat}:
  depth_go_eq(32n, U32.is_lt(1, w), w, 0n, 1)

def words_eq(+n: U32) -> {Bytes.words(n) == Local.words(n) : U32}:
  {==}


def fresh_eq(d: Nat) -> {Buf.fresh(d) == Packed.fresh(d) : Tree.Tree<U32>}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      %fresh_eq(p) : {Tree.Node{Buf.fresh(p), Buf.fresh(p)} == Tree.Node{_, Packed.fresh(p)} : Tree.Tree<U32>}
      %fresh_eq(p) : {Tree.Node{Buf.fresh(p), Buf.fresh(p)} == Tree.Node{Buf.fresh(p), _} : Tree.Tree<U32>}
      {==}

def alloc_eq(+n: U32) -> {Buf.alloc(n) == Packed.alloc(n) : Tree.Tree<U32>}:
  %Equal.sym(Nat, Bytes.depth(Bytes.words(n)), Local.depth(Bytes.words(n)), depth_eq(Bytes.words(n))) :
    {Buf.fresh(_) == Packed.fresh(Local.depth(Local.words(n))) : Tree.Tree<U32>}
  %Equal.sym(U32, Bytes.words(n), Local.words(n), words_eq(n)) :
    {Buf.fresh(Local.depth(_)) == Packed.fresh(Local.depth(Local.words(n))) : Tree.Tree<U32>}
  %Equal.sym(Tree.Tree<U32>, Buf.fresh(Local.depth(Local.words(n))), Packed.fresh(Local.depth(Local.words(n))),
      fresh_eq(Local.depth(Local.words(n)))) :
    {_ == Packed.fresh(Local.depth(Local.words(n))) : Tree.Tree<U32>}
  {==}

def set_go_eq(t: Tree.Tree<U32>, +n: U32, +i: U32, +v: U32, z: Bool) ->
    {Buf.set.go(t, n, i, v, z) == Packed.set.go(t, n, i, v, z) : Tree.Tree<U32>}:
  match t z:
    case Tree.Leaf{x} _:
      {==}
    case Tree.Node{xs, ys} True{}:
      %set_go_eq(xs, U32.shr(n), i, v, U32.is_lt(i, U32.shr(U32.shr(n)))) :
        {Tree.Node{Buf.set.go(xs, U32.shr(n), i, v, U32.is_lt(i, U32.shr(U32.shr(n)))), ys} == Tree.Node{_, ys} : Tree.Tree<U32>}
      {==}
    case Tree.Node{xs, ys} False{}:
      %set_go_eq(ys, U32.shr(n), U32.sub(i, U32.shr(n)), v, U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n)))) :
        {Tree.Node{xs, Buf.set.go(ys, U32.shr(n), U32.sub(i, U32.shr(n)), v, U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))))} == Tree.Node{xs, _} : Tree.Tree<U32>}
      {==}

def set_eq(+t: Tree.Tree<U32>, +i: U32, +v: U32) -> {Buf.set(t, i, v) == Packed.set(t, i, v) : Tree.Tree<U32>}:
  set_go_eq(t, Tree.size(U32, t), Tree.J(i, Tree.size(U32, t)), v, Tree.Z(i, Tree.size(U32, t)))

def poke_eq(+t: Tree.Tree<U32>, +i: U32, +v: U32) -> {Buf.poke(t, i, v) == Packed.poke(t, i, v) : Tree.Tree<U32>}:
  +w = Tree.read(U32, t, U32.shrn(i, 2n))
  +sh = Bytes.shift(i)
  set_eq(t, U32.shrn(i, 2n), U32.or(U32.and(w, U32.xor(U32.shln(255, sh), 4294967295)), U32.shln(Bytes.b8(v), sh)))

def after(+t: Tree.Tree<U32>, +u: Tree.Tree<U32>, +i: U32, +v: U32, eq: {t == u : Tree.Tree<U32>}) ->
    {Buf.poke(t, i, v) == Packed.poke(u, i, v) : Tree.Tree<U32>}:
  Equal.trans(Tree.Tree<U32>, Buf.poke(t, i, v), Buf.poke(u, i, v), Packed.poke(u, i, v),
    Equal.cong(Tree.Tree<U32>, Tree.Tree<U32>, x => Buf.poke(x, i, v), t, u, eq), poke_eq(u, i, v))

def t9_eq(+n: U32, +len: U32, +kind: U32, +flags: U32, +id: U32) ->
    {Buf.t9(n, len, kind, flags, id) ==
      Packed.poke(Packed.poke(Packed.poke(Packed.poke(Packed.poke(Packed.poke(Packed.poke(Packed.poke(Packed.poke(Packed.alloc(n), 2, len), 1, U32.shrn(len, 8n)), 0, U32.shrn(len, 16n)), 3, kind), 4, flags), 8, id), 7, U32.shrn(id, 8n)), 6, U32.shrn(id, 16n)), 5, U32.shrn(id, 24n)) : Tree.Tree<U32>}:
  +a0 = Packed.alloc(n)
  +a1 = Packed.poke(a0, 2, len)
  +a2 = Packed.poke(a1, 1, U32.shrn(len, 8n))
  +a3 = Packed.poke(a2, 0, U32.shrn(len, 16n))
  +a4 = Packed.poke(a3, 3, kind)
  +a5 = Packed.poke(a4, 4, flags)
  +a6 = Packed.poke(a5, 8, id)
  +a7 = Packed.poke(a6, 7, U32.shrn(id, 8n))
  +a8 = Packed.poke(a7, 6, U32.shrn(id, 16n))
  +e1 = after(Buf.t0(n), a0, 2, len, alloc_eq(n))
  +e2 = after(Buf.t1(n, len), a1, 1, U32.shrn(len, 8n), e1)
  +e3 = after(Buf.t2(n, len), a2, 0, U32.shrn(len, 16n), e2)
  +e4 = after(Buf.t3(n, len), a3, 3, kind, e3)
  +e5 = after(Buf.t4(n, len, kind), a4, 4, flags, e4)
  +e6 = after(Buf.t5(n, len, kind, flags), a5, 8, id, e5)
  +e7 = after(Buf.t6(n, len, kind, flags, id), a6, 7, U32.shrn(id, 8n), e6)
  +e8 = after(Buf.t7(n, len, kind, flags, id), a7, 6, U32.shrn(id, 16n), e7)
  after(Buf.t8(n, len, kind, flags, id), a8, 5, U32.shrn(id, 24n), e8)
