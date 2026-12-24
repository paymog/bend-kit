import Base
import ./tar.bend as Tar
import ./frame-write-proof.bend as F
import ./pax-record-write-proof.bend as P
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes

def next(+n: U32, +m: U32) -> U32:
  Tar.pad(U32.add(U32.add(n, 512), m))

def main_tree(+n: U32, +a: Tree.Tree<U32>, +nl: U32, +nb: Tree.Tree<U32>, +tag: U32, +mode: U32, +dl: U32, +db: Tree.Tree<U32>) -> Tree.Tree<U32>:
  F.frame_tree(n, a, F.header_model(U32.min(nl, 100), nb, mode, dl, tag), dl, db)

def main_tree_model(+o: U32, +a: Tree.Tree<U32>, +nl: U32, +nb: Tree.Tree<U32>, +tag: U32, +mode: U32, +dl: U32, +db: Tree.Tree<U32>) ->
    {F.frame_tree(o, a, F.header_model(U32.min(nl, 100), nb, mode, dl, tag), dl, db) == main_tree(o, a, nl, nb, tag, mode, dl, db) : Tree.Tree<U32>}:
  {==}

def main(+n: U32, +a: Tree.Tree<U32>, +nl: U32, +nb: Tree.Tree<U32>, +tag: U32, +mode: U32, +dl: U32, +db: Tree.Tree<U32>) ->
    {Tar.enc.main(nl, tag, mode, dl, Tree.reify(U32, db), (Tree.reify(U32, nb), F.packed(n, a))) ==
      F.packed(next(n, dl), main_tree(n, a, nl, nb, tag, mode, dl, db)) : Bytes.Bytes}:
  +k = U32.min(nl, 100)
  +hdr = F.header_model(k, nb, mode, dl, tag)
  %Equal.sym(Array<U32> & Bytes.Bytes, Tar.hdr(Tree.reify(U32, nb), k, mode, dl, tag), (Tree.reify(U32, nb), F.packed(512, hdr)), F.header(k, nb, mode, dl, tag)) :
    {Tar.enc.hdr(dl, Tree.reify(U32, db), F.packed(n, a), _) == F.packed(next(n, dl), main_tree(n, a, nl, nb, tag, mode, dl, db)) : Bytes.Bytes}
  F.frame(n, a, hdr, dl, db)

def pname() -> String:
  "././@PaxHeader"

def header_source() -> Tree.Tree<U32>:
  Packed.from.go(pname(), Packed.alloc(14), 0, 0)

def build_pax(rl: U32) -> Tree.Tree<U32>:
  F.header_model(14, header_source(), 420, rl, 120)

def pax_header(+rl: U32) -> Tree.Tree<U32>:
  F.defer(U32 -> Tree.Tree<U32>, U32.is_eq(rl, 0), build_pax)(rl)

def pax_header_model(+rl: U32) ->
    {F.header_model(14, header_source(), 420, rl, 120) == pax_header(rl) : Tree.Tree<U32>}:
  %F.deferred(U32 -> Tree.Tree<U32>, U32.is_eq(rl, 0), build_pax) :
    {_(rl) == pax_header(rl) : Tree.Tree<U32>}
  {==}

def record(+nl: U32, +nb: Tree.Tree<U32>) -> Tree.Tree<U32>:
  +rl = Tar.rec.len(nl)
  P.tree(nl, rl, Tar.digits(rl), nb)

def pax_tree(+n: U32, +a: Tree.Tree<U32>, +nl: U32, +nb: Tree.Tree<U32>) -> Tree.Tree<U32>:
  +rl = Tar.rec.len(nl)
  F.frame_tree(n, a, pax_header(rl), rl, record(nl, nb))

def pax_tree_model(+n: U32, +a: Tree.Tree<U32>, +nl: U32, +nb: Tree.Tree<U32>) ->
    {F.frame_tree(n, a, pax_header(Tar.rec.len(nl)), Tar.rec.len(nl), record(nl, nb)) == pax_tree(n, a, nl, nb) : Tree.Tree<U32>}:
  {==}

def xhdr_from(+rl: U32, +src: Tree.Tree<U32>, +h: Tree.Tree<U32>,
    eq: {F.header_model(14, src, 420, rl, 120) == h : Tree.Tree<U32>}) ->
    {Tar.xhdr.of(rl, F.packed(14, src)) == F.packed(512, h) : Bytes.Bytes}:
  %eq : {Tar.xhdr.of(rl, F.packed(14, src)) == F.packed(512, _) : Bytes.Bytes}
  Equal.cong(Array<U32> & Bytes.Bytes, Bytes.Bytes, Tar.hdr.snd, Tar.hdr(Tree.reify(U32, src), 14, 420, rl, 120),
    (Tree.reify(U32, src), F.packed(512, F.header_model(14, src, 420, rl, 120))), F.header(14, src, 420, rl, 120))

def xhdr(+rl: U32) -> {Tar.xhdr.of(rl, Bytes.from_string(pname())) == F.packed(512, pax_header(rl)) : Bytes.Bytes}:
  %Equal.sym(Bytes.Bytes, Bytes.from_string(pname()), F.packed(14, header_source()), Hub.from_string.tree(pname())) :
    {Tar.xhdr.of(rl, _) == F.packed(512, pax_header(rl)) : Bytes.Bytes}
  xhdr_from(rl, header_source(), pax_header(rl), pax_header_model(rl))

def pax(+n: U32, +a: Tree.Tree<U32>, +nl: U32, +nb: Tree.Tree<U32>) ->
    {Tar.enc.pax(F.packed(n, a), Tar.pr.record(Tree.reify(U32, nb), nl)) ==
      (Tree.reify(U32, nb), F.packed(next(n, Tar.rec.len(nl)), pax_tree(n, a, nl, nb))) : Array<U32> & Bytes.Bytes}:
  +rl = Tar.rec.len(nl)
  +r = record(nl, nb)
  +h = pax_header(rl)
  %Equal.sym(Array<U32> & Bytes.Bytes, Tar.pr.record(Tree.reify(U32, nb), nl), (Tree.reify(U32, nb), F.packed(rl, r)), P.record(nl, nb)) :
    {Tar.enc.pax(F.packed(n, a), _) == (Tree.reify(U32, nb), F.packed(next(n, rl), pax_tree(n, a, nl, nb))) : Array<U32> & Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Tar.xhdr.of(rl, Bytes.from_string(pname())), F.packed(512, h), xhdr(rl)) :
    {(Tree.reify(U32, nb), Tar.blk(Bytes.append(Bytes.append(F.packed(n, a), _), F.packed(rl, r)))) ==
      (Tree.reify(U32, nb), F.packed(next(n, rl), pax_tree(n, a, nl, nb))) : Array<U32> & Bytes.Bytes}
  Equal.cong(Bytes.Bytes, Array<U32> & Bytes.Bytes, b => (Tree.reify(U32, nb), b),
    Tar.blk(Bytes.append(Bytes.append(F.packed(n, a), F.packed(512, h)), F.packed(rl, r))), F.packed(next(n, rl), pax_tree(n, a, nl, nb)), F.frame(n, a, h, rl, r))
