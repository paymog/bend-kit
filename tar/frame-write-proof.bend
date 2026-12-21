import Base
import ./tar.bend as Tar
import ./checksum-patch-proof.bend as Patch
import ./header-write-proof.bend as W
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def packed(+len: U32, +t: Tree.Tree<U32>) -> Bytes.Bytes:
  Bytes.Bytes{len, Tree.reify(U32, t)}

def named(+n: U32, +src: Tree.Tree<U32>) -> Tree.Tree<U32>:
  Packed.copy(n, src, Packed.alloc(512), 0, 0)

# Keep the checksum loop and PAX name copy closed while the size is symbolic.
def defer(-T: Type, empty: Bool, value: T) -> T:
  match empty:
    case True{}: value
    case False{}: value

def deferred(-T: Type, empty: Bool, -value: T) -> {defer(T, empty, value) == value : T}:
  match empty:
    case True{}: {==}
    case False{}: {==}

def header_words(size: U32) -> Nat:
  defer(Nat, U32.is_eq(size, 0), 128n)

def header_model(+n: U32, +src: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32) -> Tree.Tree<U32>:
  Patch.patched(header_words(size), W.fields(named(n, src), mode, size, kind))

def header(+n: U32, +src: Tree.Tree<U32>, +mode: U32, +size: U32, +kind: U32) ->
    {Tar.hdr(Tree.reify(U32, src), n, mode, size, kind) == (Tree.reify(U32, src), packed(512, header_model(n, src, mode, size, kind))) : Array<U32> & Bytes.Bytes}:
  %Hub.alloc.model(512) :
    {Tar.hdr.of(mode, size, kind, Bytes.copy(n, Tree.reify(U32, src), _, 0, 0)) ==
      (Tree.reify(U32, src), packed(512, header_model(n, src, mode, size, kind))) : Array<U32> & Bytes.Bytes}
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(n, Tree.reify(U32, src), Tree.reify(U32, Packed.alloc(512)), 0, 0),
    (Tree.reify(U32, src), Tree.reify(U32, named(n, src))), Hub.copy_bridge(n, src, Packed.alloc(512), 0, 0)) :
    {Tar.hdr.of(mode, size, kind, _) == (Tree.reify(U32, src), packed(512, header_model(n, src, mode, size, kind))) : Array<U32> & Bytes.Bytes}
  %Equal.sym(Nat, header_words(size), 128n, deferred(Nat, U32.is_eq(size, 0), 128n)) :
    {Tar.hdr.of(mode, size, kind, (Tree.reify(U32, src), Tree.reify(U32, named(n, src)))) ==
      (Tree.reify(U32, src), packed(512, Patch.patched(_, W.fields(named(n, src), mode, size, kind)))) : Array<U32> & Bytes.Bytes}
  W.header.built(Tree.reify(U32, src), named(n, src), mode, size, kind)

def payload_tree(+n: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +size: U32, +data: Tree.Tree<U32>) -> Tree.Tree<U32>:
  +p = U32.add(n, 512)
  Packed.append(p, Packed.append(n, a, 512, h), size, data)

def frame_tree(+n: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +size: U32, +data: Tree.Tree<U32>) -> Tree.Tree<U32>:
  +end = U32.add(U32.add(n, 512), size)
  Packed.grow(end, payload_tree(n, a, h, size, data), Tar.pad(end))

def blk(+n: U32, +t: Tree.Tree<U32>) ->
    {Tar.blk(packed(n, t)) == packed(Tar.pad(n), Packed.grow(n, t, Tar.pad(n))) : Bytes.Bytes}:
  %Equal.sym(Array<U32>, Bytes.grow(n, Tree.reify(U32, t), Tar.pad(n)), Tree.reify(U32, Packed.grow(n, t, Tar.pad(n))), Hub.grow_bridge(n, t, Tar.pad(n))) :
    {Bytes.Bytes{Tar.pad(n), _} == packed(Tar.pad(n), Packed.grow(n, t, Tar.pad(n))) : Bytes.Bytes}
  {==}

def frame(+n: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +size: U32, +data: Tree.Tree<U32>) ->
    {Tar.blk(Bytes.append(Bytes.append(packed(n, a), packed(512, h)), packed(size, data))) ==
      packed(Tar.pad(U32.add(U32.add(n, 512), size)), frame_tree(n, a, h, size, data)) : Bytes.Bytes}:
  +p = U32.add(n, 512)
  +end = U32.add(p, size)
  +head = Packed.append(n, a, 512, h)
  %Equal.sym(Bytes.Bytes, Bytes.append(packed(n, a), packed(512, h)), packed(p, head), Hub.append_bridge(n, a, 512, h)) :
    {Tar.blk(Bytes.append(_, packed(size, data))) == packed(Tar.pad(end), frame_tree(n, a, h, size, data)) : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.append(packed(p, head), packed(size, data)), packed(end, payload_tree(n, a, h, size, data)), Hub.append_bridge(p, head, size, data)) :
    {Tar.blk(_) == packed(Tar.pad(end), frame_tree(n, a, h, size, data)) : Bytes.Bytes}
  blk(end, payload_tree(n, a, h, size, data))

def terminator(+n: U32, +t: Tree.Tree<U32>) ->
    {Tar.zeros(packed(n, t), 1024) == packed(U32.add(n, 1024), Packed.grow(n, t, U32.add(n, 1024))) : Bytes.Bytes}:
  +end = U32.add(n, 1024)
  %Equal.sym(Array<U32>, Bytes.grow(n, Tree.reify(U32, t), end), Tree.reify(U32, Packed.grow(n, t, end)), Hub.grow_bridge(n, t, end)) :
    {Bytes.Bytes{end, _} == packed(end, Packed.grow(n, t, end)) : Bytes.Bytes}
  {==}
