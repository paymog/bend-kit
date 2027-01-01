import Base
import ./archive-entries-proof.bend as Model
import ./encoder-success-proof.bend as Success
import ./frame-write-proof.bend as F
import ./tar.bend as Tar
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/find-proof.bend as Block
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes

def found(+nl: U32, +nt: Tree.Tree<U32>) -> Maybe<&2, U32>:
  Hub.find_from_tree(nl, nt, "\u{0}", 0)

def good(+ol: U32, +dl: U32, +nl: U32, +nt: Tree.Tree<U32>) -> Bool:
  Bool.and(U32.is_ne(nl, 0), Bool.and(Maybe.is_none(&2, U32, found(nl, nt)), Tar.enc.room(ol, dl, nl, U32.is_lt(100, nl))))

def yield_write(ok: Bool, b: Bytes.Bytes) -> Maybe<&1, Bytes.Bytes>:
  match ok:
    case True{}: Some{b}
    case False{}: None{}

def choose(ok: Bool, +ol: U32, +dl: U32, +nl: U32, +ob: Tree.Tree<U32>, +nb: Tree.Tree<U32>, +db: Tree.Tree<U32>, +tag: U32, +mode: U32) ->
    {Tar.enc.ok(ok, Tree.reify(U32, nb), nl, F.packed(ol, ob), tag, mode, dl, Tree.reify(U32, db)) ==
      yield_write(ok, Success.wanted(ol, dl, nl, ob, nb, db, tag, mode)) : Maybe<&1, Bytes.Bytes>}:
  match ok:
    case True{}:
      Equal.cong(Bytes.Bytes, Maybe<&1, Bytes.Bytes>, b => Some{b}, Tar.enc.long(U32.is_lt(100, nl), Tree.reify(U32, nb), nl, F.packed(ol, ob), tag, mode, dl, Tree.reify(U32, db)),
        Success.wanted(ol, dl, nl, ob, nb, db, tag, mode), Success.wrote(U32.is_lt(100, nl), ol, dl, nl, ob, nb, db, tag, mode))
    case False{}: {==}

def write(+ol: U32, +dl: U32, +nl: U32, +ob: Tree.Tree<U32>, +nb: Tree.Tree<U32>, +db: Tree.Tree<U32>, +tag: U32, +mode: U32) ->
    {Tar.enc.check(tag, mode, dl, Tree.reify(U32, db), F.packed(ol, ob), Bytes.find(F.packed(nl, nb), "\u{0}")) ==
      yield_write(good(ol, dl, nl, nb), Success.wanted(ol, dl, nl, ob, nb, db, tag, mode)) : Maybe<&1, Bytes.Bytes>}:
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find(F.packed(nl, nb), "\u{0}"), (F.packed(nl, nb), found(nl, nb)), Block.find_bridge(nl, nb, "\u{0}")) :
    {Tar.enc.check(tag, mode, dl, Tree.reify(U32, db), F.packed(ol, ob), _) == yield_write(good(ol, dl, nl, nb), Success.wanted(ol, dl, nl, ob, nb, db, tag, mode)) : Maybe<&1, Bytes.Bytes>}
  choose(good(ol, dl, nl, nb), ol, dl, nl, ob, nb, db, tag, mode)

def step(+ol: U32, +ob: Tree.Tree<U32>, e: Model.Entry) -> Maybe<&1, Bytes.Bytes>:
  match e:
    case Model.File{+nl, +nt, +dl, +dt}: yield_write(good(ol, dl, nl, nt), Success.wanted(ol, dl, nl, ob, nt, dt, 48, 420))
    case Model.Dir{+nl, +nt}: yield_write(good(ol, 0, nl, nt), Success.wanted(ol, 0, nl, ob, nt, Packed.alloc(0), 53, 493))

def bridge(+ol: U32, +ob: Tree.Tree<U32>, e: Model.Entry) ->
    {Tar.enc(Model.entry(e), F.packed(ol, ob)) == step(ol, ob, e) : Maybe<&1, Bytes.Bytes>}:
  match e:
    case Model.File{+nl, +nt, +dl, +dt}:
      write(ol, dl, nl, ob, nt, dt, 48, 420)
    case Model.Dir{+nl, +nt}:
      %Equal.sym(Array<U32>, Bytes.alloc(0), Tree.reify(U32, Packed.alloc(0)), Hub.alloc.model(0)) :
        {Tar.enc.check(53, 493, 0, _, F.packed(ol, ob), Bytes.find(F.packed(nl, nt), "\u{0}")) == step(ol, ob, Model.Dir{nl, nt}) : Maybe<&1, Bytes.Bytes>}
      write(ol, 0, nl, ob, nt, Packed.alloc(0), 53, 493)
