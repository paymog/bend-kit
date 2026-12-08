import Base
import ./cbor.bend as Cbor
import ./cursor-proof.bend as Cur
import ./writer-proof.bend as Writer
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# The UTF-8 check reads its buffer and hands the same buffer back.
def st.i(r: Array<U32> & U32 & Bool) -> U32:
  (a, i, ok) = r
  i

def st.ok(r: Array<U32> & U32 & Bool) -> Bool:
  (a, i, ok) = r
  ok

def res(r: Array<U32> & Bool) -> Bool:
  (a, ok) = r
  ok
def pk.pair(in_bounds: Bool, +t: Tree.Tree<U32>, +j: U32) -> {(Tree.reify(U32, t), Bool.pick(U32, in_bounds, Packed.peek(t, j), 256)) == Cbor.pk.if(in_bounds, Tree.reify(U32, t), j) : Array<U32> & U32}:
  match in_bounds:
    case False{}:
      {==}
    case True{}:
      Writer.peek.pair(t, j)

def pk.any(+t: Tree.Tree<U32>, +end: U32, +j: U32) -> {(Tree.reify(U32, t), Bool.pick(U32, U32.is_lt(j, end), Packed.peek(t, j), 256)) == Cbor.pk(Tree.reify(U32, t), end, j) : Array<U32> & U32}:
  pk.pair(U32.is_lt(j, end), t, j)

def cp.arr(+i: U32, -a: Array<U32>, cp: Cbor.Cp) -> {Cbor.utf8.cp(i, (a, cp)) == (a, st.i(Cbor.utf8.cp(i, (a, cp))), st.ok(Cbor.utf8.cp(i, (a, cp)))) : Array<U32> & U32 & Bool}:
  match cp:
    case Cbor.Cp{c, w}:
      {==}

def byte.arr(ascii: Bool, +t: Tree.Tree<U32>, +end: U32, +i: U32, +b: U32) -> {Cbor.utf8.byte(ascii, Tree.reify(U32, t), end, i, b) == (Tree.reify(U32, t), st.i(Cbor.utf8.byte(ascii, Tree.reify(U32, t), end, i, b)), st.ok(Cbor.utf8.byte(ascii, Tree.reify(U32, t), end, i, b))) : Array<U32> & U32 & Bool}:
  match ascii:
    case True{}:
      {==}
    case False{}:
      -a = Tree.reify(U32, t)
      +b1 = Bool.pick(U32, U32.is_lt(U32.add(i, 1), end), Packed.peek(t, U32.add(i, 1)), 256)
      +b2 = Bool.pick(U32, U32.is_lt(U32.add(i, 2), end), Packed.peek(t, U32.add(i, 2)), 256)
      +b3 = Bool.pick(U32, U32.is_lt(U32.add(i, 3), end), Packed.peek(t, U32.add(i, 3)), 256)
      %pk.any(t, end, U32.add(i, 1)) : {Cbor.utf8.cp(i, Cbor.utf8.b1(end, i, b, _)) == (a, st.i(Cbor.utf8.cp(i, Cbor.utf8.b1(end, i, b, _))), st.ok(Cbor.utf8.cp(i, Cbor.utf8.b1(end, i, b, _)))) : Array<U32> & U32 & Bool}
      %pk.any(t, end, U32.add(i, 2)) : {Cbor.utf8.cp(i, Cbor.utf8.b2(end, i, b, b1, _)) == (a, st.i(Cbor.utf8.cp(i, Cbor.utf8.b2(end, i, b, b1, _))), st.ok(Cbor.utf8.cp(i, Cbor.utf8.b2(end, i, b, b1, _)))) : Array<U32> & U32 & Bool}
      %pk.any(t, end, U32.add(i, 3)) : {Cbor.utf8.cp(i, Cbor.utf8.b3(b, b1, b2, _)) == (a, st.i(Cbor.utf8.cp(i, Cbor.utf8.b3(b, b1, b2, _))), st.ok(Cbor.utf8.cp(i, Cbor.utf8.b3(b, b1, b2, _)))) : Array<U32> & U32 & Bool}
      cp.arr(i, a, Cbor.utf8.n(b, b1, b2, b3))

def more.arr(go: Bool, +t: Tree.Tree<U32>, +end: U32, +i: U32) -> {Cbor.utf8.more(go, Tree.reify(U32, t), end, i) == (Tree.reify(U32, t), st.i(Cbor.utf8.more(go, Tree.reify(U32, t), end, i)), st.ok(Cbor.utf8.more(go, Tree.reify(U32, t), end, i))) : Array<U32> & U32 & Bool}:
  match go:
    case False{}:
      {==}
    case True{}:
      -a = Tree.reify(U32, t)
      %Writer.peek.pair(t, i) : {Cbor.utf8.lead(end, i, _) == (a, st.i(Cbor.utf8.lead(end, i, _)), st.ok(Cbor.utf8.lead(end, i, _))) : Array<U32> & U32 & Bool}
      byte.arr(U32.is_lt(Packed.peek(t, i), 128), t, end, i, Packed.peek(t, i))

def step.arr(ok: Bool, +t: Tree.Tree<U32>, +end: U32, +i: U32) -> {Cbor.utf8.step(ok, Tree.reify(U32, t), end, i) == (Tree.reify(U32, t), st.i(Cbor.utf8.step(ok, Tree.reify(U32, t), end, i)), st.ok(Cbor.utf8.step(ok, Tree.reify(U32, t), end, i))) : Array<U32> & U32 & Bool}:
  match ok:
    case False{}:
      {==}
    case True{}:
      more.arr(U32.is_lt(i, end), t, end, i)

def go.arr(n: Nat, +t: Tree.Tree<U32>, +i: U32, +ok: Bool, +end: U32) -> {Cbor.utf8.go(n, (Tree.reify(U32, t), i, ok), end) == (Tree.reify(U32, t), res(Cbor.utf8.go(n, (Tree.reify(U32, t), i, ok), end))) : Array<U32> & Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      -a = Tree.reify(U32, t)
      -r = Cbor.utf8.step(ok, a, end, i)
      %Equal.sym(Array<U32> & U32 & Bool, r, (a, st.i(r), st.ok(r)), step.arr(ok, t, end, i)) : {Cbor.utf8.go(p, _, end) == (a, res(Cbor.utf8.go(p, _, end))) : Array<U32> & Bool}
      go.arr(p, t, st.i(Cbor.utf8.step(ok, Tree.reify(U32, t), end, i)), st.ok(Cbor.utf8.step(ok, Tree.reify(U32, t), end, i)), end)

# text.check answers its own input with the checker's verdict.
def check.arr(+cnt: U32, +t: Tree.Tree<U32>) -> {Cbor.text.check(Bytes.Bytes{cnt, Tree.reify(U32, t)}) == (Bytes.Bytes{cnt, Tree.reify(U32, t)}, res(Cbor.utf8.check(Tree.reify(U32, t), 0, cnt))) : Bytes.Bytes & Bool}:
  -a = Tree.reify(U32, t)
  -g = Cbor.utf8.go(U32.to_nat(U32.sub(cnt, 0)), (a, 0, True{}), cnt)
  %Equal.sym(Array<U32> & Bool, g, (a, res(g)), go.arr(U32.to_nat(U32.sub(cnt, 0)), t, 0, True{}, cnt)) : {Cbor.text.fin(cnt, _) == (Bytes.Bytes{cnt, a}, res(g)) : Bytes.Bytes & Bool}
  {==}
