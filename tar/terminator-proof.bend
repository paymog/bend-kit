import Base
import ./tar.bend as Tar
import ./header-proof.bend as H
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def ZeroWords(f: Nat, +t: Tree.Tree<U32>, +i: U32) -> Type:
  match f:
    case 0n:
      Unit
    case 1n+p:
      {Tree.read(U32, t, i) == 0 : U32} & ZeroWords(p, t, U32.add(i, 1))

def zero.sum(f: Nat, +t: Tree.Tree<U32>, +i: U32, h: ZeroWords(f, t, i)) -> {H.sum(f, t, i, 0) == 0 : U32}:
  match f:
    case 0n:
      {==}
    case 1n+ +p:
      (head, rest) = h
      %Equal.sym(U32, Tree.read(U32, t, i), 0, head) : {H.sum(p, t, U32.add(i, 1), U32.add(0, Tar.wsum(_))) == 0 : U32}
      zero.sum(p, t, U32.add(i, 1), rest)

def zero.bridge(+f: Nat, +t: Tree.Tree<U32>, +i: U32, e: {H.sum(f, t, i, 0) == 0 : U32}) ->
  {Tar.bsum.go(f, Array.get(U32, Tree.reify(U32, t), i), i, 0) == (Tree.reify(U32, t), 0) : Array<U32> & U32}:
  %Equal.sym(Array<U32> & U32, Tar.bsum.go(f, Array.get(U32, Tree.reify(U32, t), i), i, 0), (Tree.reify(U32, t), H.sum(f, t, i, 0)), H.sum.go(f, t, i, 0)) :
    {_ == (Tree.reify(U32, t), 0) : Array<U32> & U32}
  Equal.cong(U32, Array<U32> & U32, v => (Tree.reify(U32, t), v), H.sum(f, t, i, 0), 0, e)

def zero.header(+n: U32, +t: Tree.Tree<U32>, +p: U32, e: {Tar.bsum(Tree.reify(U32, t), U32.shrn(p, 2n)) == (Tree.reify(U32, t), 0) : Array<U32> & U32}) ->
  {Tar.hdr.read(Bytes.Bytes{n, Tree.reify(U32, t)}, p) == (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{Tar.Hdr{0, False{}, 0, True{}, 0}}) : Bytes.Bytes & Maybe<&2, Tar.Hdr>}:
  %Equal.sym(Array<U32> & U32, Tar.bsum(Tree.reify(U32, t), U32.shrn(p, 2n)), (Tree.reify(U32, t), 0), e) :
    {Tar.hdr.sum(n, p, _) == (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{Tar.Hdr{0, False{}, 0, True{}, 0}}) : Bytes.Bytes & Maybe<&2, Tar.Hdr>}
  {==}

def zero.next(+n: U32, +t: Tree.Tree<U32>, +p: U32, e: {Tar.bsum(Tree.reify(U32, t), U32.shrn(p, 2n)) == (Tree.reify(U32, t), 0) : Array<U32> & U32}) ->
  {Tar.zero.read(Bytes.Bytes{n, Tree.reify(U32, t)}, p) == (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{0}) : Bytes.Bytes & Maybe<&2, U32>}:
  %Equal.sym(Array<U32> & U32, Tar.bsum(Tree.reify(U32, t), U32.shrn(p, 2n)), (Tree.reify(U32, t), 0), e) :
    {Tar.zero.sum(n, _) == (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{0}) : Bytes.Bytes & Maybe<&2, U32>}
  {==}

def cursor(+n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32) -> Bytes.Cursor:
  Bytes.Cursor{Bytes.Bytes{n, Tree.reify(U32, t)}, p, s, n}

def end.read(+n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, -acc: List<&1, Tar.Entry>,
  fit: {Bytes.Cursor.fits(n, p, s, n, 512) == True{} : Bool},
  zero: {Tar.zero.read(Bytes.Bytes{n, Tree.reify(U32, t)}, p) == (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{0}) : Bytes.Bytes & Maybe<&2, U32>}) ->
  {Tar.end.sum(Tar.Pax{None{}, None{}}, acc, Bytes.Cursor.read(~U32, ~Tar.zero.read, cursor(n, t, p, s), 512)) ==
    (cursor(n, t, U32.add(p, 512), s), Tar.SOk{List.reverse(&1, Tar.Entry, acc)}) : Bytes.Cursor & Tar.St}:
  %Equal.sym(Bool, Bytes.Cursor.fits(n, p, s, n, 512), True{}, fit) :
    {Tar.end.sum(Tar.Pax{None{}, None{}}, acc, Bytes.Cursor.read.if(~U32, ~Tar.zero.read, _, cursor(n, t, p, s), 512)) ==
      (cursor(n, t, U32.add(p, 512), s), Tar.SOk{List.reverse(&1, Tar.Entry, acc)}) : Bytes.Cursor & Tar.St}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Tar.zero.read(Bytes.Bytes{n, Tree.reify(U32, t)}, p), (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{0}), zero) :
    {Tar.end.sum(Tar.Pax{None{}, None{}}, acc, Bytes.Cursor.read.done(~U32, p, s, n, 512, _)) ==
      (cursor(n, t, U32.add(p, 512), s), Tar.SOk{List.reverse(&1, Tar.Entry, acc)}) : Bytes.Cursor & Tar.St}
  {==}

def header.step(+n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, -acc: List<&1, Tar.Entry>,
  first: {Bytes.Cursor.fits(n, p, s, n, 512) == True{} : Bool},
  hdr: {Tar.hdr.read(Bytes.Bytes{n, Tree.reify(U32, t)}, p) == (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{Tar.Hdr{0, False{}, 0, True{}, 0}}) : Bytes.Bytes & Maybe<&2, Tar.Hdr>},
  second: {Tar.end.sum(Tar.Pax{None{}, None{}}, acc, Bytes.Cursor.read(~U32, ~Tar.zero.read, cursor(n, t, U32.add(p, 512), s), 512)) ==
    (cursor(n, t, U32.add(U32.add(p, 512), 512), s), Tar.SOk{List.reverse(&1, Tar.Entry, acc)}) : Bytes.Cursor & Tar.St}) ->
  {Tar.step(cursor(n, t, p, s), Tar.Pax{None{}, None{}}, acc) ==
    (cursor(n, t, U32.add(U32.add(p, 512), 512), s), Tar.SOk{List.reverse(&1, Tar.Entry, acc)}) : Bytes.Cursor & Tar.St}:
  +p1 = U32.add(p, 512)
  +p2 = U32.add(p1, 512)
  %Equal.sym(Bool, Bytes.Cursor.fits(n, p, s, n, 512), True{}, first) :
    {Tar.step.read(Tar.Pax{None{}, None{}}, acc, Bytes.Cursor.read.if(~Tar.Hdr, ~Tar.hdr.read, _, cursor(n, t, p, s), 512)) ==
     (cursor(n, t, p2, s), Tar.SOk{List.reverse(&1, Tar.Entry, acc)}) : Bytes.Cursor & Tar.St}
  %Equal.sym(Bytes.Bytes & Maybe<&2, Tar.Hdr>, Tar.hdr.read(Bytes.Bytes{n, Tree.reify(U32, t)}, p), (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{Tar.Hdr{0, False{}, 0, True{}, 0}}), hdr) :
    {Tar.step.read(Tar.Pax{None{}, None{}}, acc, Bytes.Cursor.read.done(~Tar.Hdr, p, s, n, 512, _)) ==
     (cursor(n, t, p2, s), Tar.SOk{List.reverse(&1, Tar.Entry, acc)}) : Bytes.Cursor & Tar.St}
  second

def finish(+fuel: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, -acc: List<&1, Tar.Entry>,
  at_end: {Tar.step(cursor(n, t, p, s), Tar.Pax{None{}, None{}}, acc) ==
    (cursor(n, t, U32.add(U32.add(p, 512), 512), s), Tar.SOk{List.reverse(&1, Tar.Entry, acc)}) : Bytes.Cursor & Tar.St}) ->
  {Tar.run(2n+fuel, (cursor(n, t, p, s), Tar.SHead{Tar.Pax{None{}, None{}}, acc})) == Some{List.reverse(&1, Tar.Entry, acc)} : Maybe<&1, List<&1, Tar.Entry>>}:
  %Equal.sym(Bytes.Cursor & Tar.St, Tar.step(cursor(n, t, p, s), Tar.Pax{None{}, None{}}, acc),
    (cursor(n, t, U32.add(U32.add(p, 512), 512), s), Tar.SOk{List.reverse(&1, Tar.Entry, acc)}), at_end) :
    {Tar.run(1n+fuel, _) == Some{List.reverse(&1, Tar.Entry, acc)} : Maybe<&1, List<&1, Tar.Entry>>}
  {==}
