import Base
import ./tar.bend as Tar
import ./header-proof.bend as Header
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def Read(-T: Data, +n: U32, +t: Tree.Tree<U32>, -r: Bytes.Bytes & Maybe<&2, T>) -> Type:
  &m: Maybe<&2, T> -> {r == (Bytes.Bytes{n, Tree.reify(U32, t)}, m) : Bytes.Bytes & Maybe<&2, T>}

def kind(+n: U32, +i: U32, +t: Tree.Tree<U32>, +s: U32, +v: U32, +ok: Bool) ->
  Read(Tar.Hdr, n, t, Tar.hdr.kind(n, s, True{}, v, ok, Bytes.peek(Tree.reify(U32, t), U32.add(i, 156)))):
  +j = U32.add(i, 156)
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), Hub.peek(t, j)) :
    Read(Tar.Hdr, n, t, Tar.hdr.kind(n, s, True{}, v, ok, _))
  (Some{Tar.Hdr{s, True{}, v, ok, Packed.peek(t, j)}}, {==})

def size(+n: U32, +i: U32, +t: Tree.Tree<U32>, +s: U32, r: Header.Oct) ->
  Read(Tar.Hdr, n, t, Tar.hdr.size(n, i, s, True{}, Header.oct.last(t, r))):
  Header.Oct{p, v, ok} = r
  kind(n, i, t, s, v, ok)

def valid(ok: Bool, +n: U32, +i: U32, +t: Tree.Tree<U32>, +s: U32) ->
  Read(Tar.Hdr, n, t, Tar.hdr.valid(ok, n, i, s, Tree.reify(U32, t))):
  match ok:
    case False{}:
      (Some{Tar.Hdr{s, False{}, 0, False{}, 0}}, {==})
    case True{}:
      +j = U32.add(i, 124)
      +state = {Header.Oct{0, 0, True{}} : Header.Oct}
      +r = Header.oct.read(12n, t, j, state)
      %Equal.sym(Array<U32> & U32 & Bool, Header.oct.actual(12n, t, j, state), Header.oct.last(t, r), Header.oct.bridge(12n, t, j, state)) :
        Read(Tar.Hdr, n, t, Tar.hdr.size(n, i, s, True{}, _))
      size(n, i, t, s, r)

def ck3(+n: U32, +i: U32, +t: Tree.Tree<U32>, +s: U32, +ck: U32, +ok: Bool, +x: U32) ->
  Read(Tar.Hdr, n, t, Tar.hdr.ck3(n, i, s, ck, ok, x, Array.get(U32, Tree.reify(U32, t), U32.add(U32.shrn(i, 2n), 38)))):
  +j = U32.add(U32.shrn(i, 2n), 38)
  %Tree.tree_get(U32, t, j) : Read(Tar.Hdr, n, t, Tar.hdr.ck3(n, i, s, ck, ok, x, _))
  +value = U32.add(U32.sub(U32.sub(s, x), Tar.wsum(Tree.read(U32, t, j))), 256)
  valid(Bool.and(ok, U32.is_eq(ck, value)), n, i, t, s)

def ck2(+n: U32, +i: U32, +t: Tree.Tree<U32>, +s: U32, r: Header.Oct) ->
  Read(Tar.Hdr, n, t, Tar.hdr.check(n, i, s, Header.oct.last(t, r))):
  Header.Oct{p, +ck, +ok} = r
  +j = U32.add(U32.shrn(i, 2n), 37)
  %Tree.tree_get(U32, t, j) : Read(Tar.Hdr, n, t, Tar.hdr.ck2(n, i, s, ck, ok, _))
  ck3(n, i, t, s, ck, ok, Tar.wsum(Tree.read(U32, t, j)))

def zero(z: Bool, +n: U32, +i: U32, +t: Tree.Tree<U32>, +s: U32) ->
  Read(Tar.Hdr, n, t, Tar.hdr.zero(z, n, i, s, Tree.reify(U32, t))):
  match z:
    case True{}:
      (Some{Tar.Hdr{0, False{}, 0, True{}, 0}}, {==})
    case False{}:
      +j = U32.add(i, 148)
      +state = {Header.Oct{0, 0, True{}} : Header.Oct}
      +r = Header.oct.read(8n, t, j, state)
      %Equal.sym(Array<U32> & U32 & Bool, Header.oct.actual(8n, t, j, state), Header.oct.last(t, r), Header.oct.bridge(8n, t, j, state)) :
        Read(Tar.Hdr, n, t, Tar.hdr.check(n, i, s, _))
      ck2(n, i, t, s, r)

def header(+n: U32, +t: Tree.Tree<U32>, +i: U32) ->
  Read(Tar.Hdr, n, t, Tar.hdr.read(Bytes.Bytes{n, Tree.reify(U32, t)}, i)):
  +j = U32.shrn(i, 2n)
  %Equal.sym(Array<U32> & U32, Tar.bsum(Tree.reify(U32, t), j), (Tree.reify(U32, t), Header.sum(128n, t, j, 0)), Header.sum.go(128n, t, j, 0)) :
    Read(Tar.Hdr, n, t, Tar.hdr.sum(n, i, _))
  +s = Header.sum(128n, t, j, 0)
  zero(U32.is_eq(s, 0), n, i, t, s)

def str.len(f: Nat, done: Bool, +t: Tree.Tree<U32>, +j: U32, +n: U32) -> U32:
  match f done:
    case 0n _:
      n
    case 1n+p True{}:
      n
    case 1n+p False{}:
      +stop = U32.is_eq(Packed.peek(t, j), 0)
      str.len(p, stop, t, U32.add(j, 1), Bool.pick(U32, stop, n, U32.add(n, 1)))

def cstr.model(f: Nat, done: Bool, +t: Tree.Tree<U32>, +j: U32, +n: U32) ->
  {Tar.cstr.go(f, (Tree.reify(U32, t), Packed.peek(t, j)), j, n, done) == (Tree.reify(U32, t), str.len(f, done, t, j, n)) : Array<U32> & U32}:
  match f done:
    case 0n _:
      {==}
    case 1n+p True{}:
      {==}
    case 1n+p False{}:
      +stop = U32.is_eq(Packed.peek(t, j), 0)
      +i = U32.add(j, 1)
      +k = Bool.pick(U32, stop, n, U32.add(n, 1))
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), Packed.peek(t, i)), Hub.peek(t, i)) :
        {Tar.cstr.go(p, _, i, k, stop) == (Tree.reify(U32, t), str.len(p, stop, t, i, k)) : Array<U32> & U32}
      cstr.model(p, stop, t, i, k)

def cstr(f: Nat, +done: Bool, +t: Tree.Tree<U32>, +j: U32, +n: U32) ->
  {Tar.cstr.go(f, Bytes.peek(Tree.reify(U32, t), j), j, n, done) == (Tree.reify(U32, t), str.len(f, done, t, j, n)) : Array<U32> & U32}:
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), Hub.peek(t, j)) :
    {Tar.cstr.go(f, _, j, n, done) == (Tree.reify(U32, t), str.len(f, done, t, j, n)) : Array<U32> & U32}
  cstr.model(f, done, t, j, n)

def optional.poke(on: Bool, +t: Tree.Tree<U32>, +i: U32, +v: U32) -> Tree.Tree<U32>:
  match on:
    case False{}:
      t
    case True{}:
      Packed.poke(t, i, v)

def optional.poke.bridge(on: Bool, +t: Tree.Tree<U32>, +i: U32, +v: U32) ->
  {Tree.reify(U32, optional.poke(on, t, i, v)) == Bytes.poke.when(on, Tree.reify(U32, t), i, v) : Array<U32>}:
  match on:
    case False{}:
      {==}
    case True{}:
      Hub.poke(t, i, v)

def Name(+t: Tree.Tree<U32>, -r: Array<U32> & Bytes.Bytes) -> Type:
  &v: Bytes.Bytes -> {r == (Tree.reify(U32, t), v) : Array<U32> & Bytes.Bytes}

def name.join(+i: U32, +n: U32, +pl: U32, +t: Tree.Tree<U32>, +o: Tree.Tree<U32>) ->
  Name(t, Tar.name.join(i, n, pl, (Tree.reify(U32, t), Tree.reify(U32, o)))):
  +on = U32.is_ne(pl, 0)
  +off = Bool.pick(U32, on, U32.add(pl, 1), 0)
  +p = optional.poke(on, o, pl, 47)
  %optional.poke.bridge(on, o, pl, 47) :
    Name(t, Tar.name.fin(U32.add(off, n), Bytes.copy(n, Tree.reify(U32, t), _, i, off)))
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(n, Tree.reify(U32, t), Tree.reify(U32, p), i, off),
    (Tree.reify(U32, t), Tree.reify(U32, Packed.copy(n, t, p, i, off))), Hub.copy_bridge(n, t, p, i, off)) :
    Name(t, Tar.name.fin(U32.add(off, n), _))
  (Bytes.Bytes{U32.add(off, n), Tree.reify(U32, Packed.copy(n, t, p, i, off))}, {==})

def name.pre(+i: U32, +n: U32, +t: Tree.Tree<U32>, +pl: U32) ->
  Name(t, Tar.name.pre(i, n, (Tree.reify(U32, t), pl))):
  +cap = U32.add(Bool.pick(U32, U32.is_ne(pl, 0), U32.add(pl, 1), 0), n)
  +p = Packed.alloc(cap)
  +j = U32.add(i, 345)
  %Hub.alloc.model(cap) : Name(t, Tar.name.join(i, n, pl, Bytes.copy(pl, Tree.reify(U32, t), _, j, 0)))
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(pl, Tree.reify(U32, t), Tree.reify(U32, p), j, 0),
    (Tree.reify(U32, t), Tree.reify(U32, Packed.copy(pl, t, p, j, 0))), Hub.copy_bridge(pl, t, p, j, 0)) :
    Name(t, Tar.name.join(i, n, pl, _))
  name.join(i, n, pl, t, Packed.copy(pl, t, p, j, 0))

def name.magic(magic: Bool, +i: U32, +n: U32, +t: Tree.Tree<U32>) ->
  Name(t, Tar.name.magic(i, n, (Tree.reify(U32, t), magic))):
  match magic:
    case False{}:
      name.pre(i, n, t, 0)
    case True{}:
      +j = U32.add(i, 345)
      %Equal.sym(Array<U32> & U32, Tar.cstr(Tree.reify(U32, t), j, 155), (Tree.reify(U32, t), str.len(155n, False{}, t, j, 0)),
        cstr(155n, False{}, t, j, 0)) : Name(t, Tar.name.pre(i, n, _))
      name.pre(i, n, t, str.len(155n, False{}, t, j, 0))

def name.len(+i: U32, +n: U32, +t: Tree.Tree<U32>) ->
  Name(t, Tar.name.len(i, (Tree.reify(U32, t), n))):
  +j = U32.add(i, 257)
  +needle : String = "ustar\u{0}"
  %Equal.sym(Array<U32> & Bool, Bytes.at(Tree.reify(U32, t), needle, j), (Tree.reify(U32, t), Hub.find_match(needle, t, j)),
    Hub.find_match_bridge(needle, t, j)) : Name(t, Tar.name.magic(i, n, _))
  name.magic(Hub.find_match(needle, t, j), i, n, t)

def name(+i: U32, +t: Tree.Tree<U32>, path: Maybe<&1, Bytes.Bytes>) -> Name(t, Tar.name.of(path, Tree.reify(U32, t), i)):
  match path:
    case Some{b}:
      (b, {==})
    case None{}:
      %Equal.sym(Array<U32> & U32, Tar.cstr(Tree.reify(U32, t), i, 100), (Tree.reify(U32, t), str.len(100n, False{}, t, i, 0)),
        cstr(100n, False{}, t, i, 0)) : Name(t, Tar.name.len(i, _))
      name.len(i, str.len(100n, False{}, t, i, 0), t)
