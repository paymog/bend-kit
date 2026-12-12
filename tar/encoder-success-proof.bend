import Base
import ./encoder-frame-proof.bend as Frame
import ./frame-write-proof.bend as F
import ./tar.bend as Tar
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def result(+long: Bool, +ol: U32, +dl: U32, +nl: U32, +ob: Tree.Tree<U32>, +nb: Tree.Tree<U32>, +db: Tree.Tree<U32>, +tag: U32, +mode: U32) -> Bytes.Bytes:
  match long:
    case False{}:
      F.packed(Frame.next(ol, dl), Frame.main_tree(ol, ob, nl, nb, tag, mode, dl, db))
    case True{}:
      +lo = Frame.next(ol, Tar.rec.len(nl))
      +a = Frame.pax_tree(ol, ob, nl, nb)
      F.packed(Frame.next(lo, dl), Frame.main_tree(lo, a, nl, nb, tag, mode, dl, db))

def wrote(long: Bool, +ol: U32, +dl: U32, +nl: U32, +ob: Tree.Tree<U32>, +nb: Tree.Tree<U32>, +db: Tree.Tree<U32>, +tag: U32, +mode: U32) ->
    {Tar.enc.long(long, Tree.reify(U32, nb), nl, F.packed(ol, ob), tag, mode, dl, Tree.reify(U32, db)) == result(long, ol, dl, nl, ob, nb, db, tag, mode) : Bytes.Bytes}:
  match long:
    case False{}: Frame.main(ol, ob, nl, nb, tag, mode, dl, db)
    case True{}:
      +lo = Frame.next(ol, Tar.rec.len(nl))
      +ta = Frame.pax_tree(ol, ob, nl, nb)
      %Equal.sym(Array<U32> & Bytes.Bytes, Tar.enc.pax(F.packed(ol, ob), Tar.pr.record(Tree.reify(U32, nb), nl)),
        (Tree.reify(U32, nb), F.packed(lo, ta)), Frame.pax(ol, ob, nl, nb)) :
        {Tar.enc.main(nl, tag, mode, dl, Tree.reify(U32, db), _) == result(True{}, ol, dl, nl, ob, nb, db, tag, mode) : Bytes.Bytes}
      Frame.main(lo, ta, nl, nb, tag, mode, dl, db)

def wanted(+ol: U32, +dl: U32, +nl: U32, +ob: Tree.Tree<U32>, +nb: Tree.Tree<U32>, +db: Tree.Tree<U32>, +tag: U32, +mode: U32) -> Bytes.Bytes:
  result(U32.is_lt(100, nl), ol, dl, nl, ob, nb, db, tag, mode)

def success(+ol: U32, +dl: U32, +nl: U32, +ob: Tree.Tree<U32>, +nb: Tree.Tree<U32>, +db: Tree.Tree<U32>, +tag: U32, +mode: U32, +m: Maybe<&2, U32>,
    ok: {Bool.and(U32.is_ne(nl, 0), Bool.and(Maybe.is_none(&2, U32, m), Tar.enc.room(ol, dl, nl, U32.is_lt(100, nl)))) == True{} : Bool}) ->
    {Tar.enc.check(tag, mode, dl, Tree.reify(U32, db), F.packed(ol, ob), (F.packed(nl, nb), m)) == Some{wanted(ol, dl, nl, ob, nb, db, tag, mode)} : Maybe<&1, Bytes.Bytes>}:
  +cond = Bool.and(U32.is_ne(nl, 0), Bool.and(Maybe.is_none(&2, U32, m), Tar.enc.room(ol, dl, nl, U32.is_lt(100, nl))))
  %Equal.sym(Bool, cond, True{}, ok) : {Tar.enc.ok(_, Tree.reify(U32, nb), nl, F.packed(ol, ob), tag, mode, dl, Tree.reify(U32, db)) ==
    Some{wanted(ol, dl, nl, ob, nb, db, tag, mode)} : Maybe<&1, Bytes.Bytes>}
  Equal.cong(Bytes.Bytes, Maybe<&1, Bytes.Bytes>, b => Some{b}, Tar.enc.long(U32.is_lt(100, nl), Tree.reify(U32, nb), nl, F.packed(ol, ob), tag, mode, dl, Tree.reify(U32, db)),
    wanted(ol, dl, nl, ob, nb, db, tag, mode), wrote(U32.is_lt(100, nl), ol, dl, nl, ob, nb, db, tag, mode))
