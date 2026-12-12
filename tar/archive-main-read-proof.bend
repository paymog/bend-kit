import Base
import ./archive-copy-proof.bend as A
import ./archive-entries-proof.bend as Entry
import ./archive-frame-link-proof.bend as Link
import ./archive-grow-proof.bend as G
import ./archive-replay-link-proof.bend as Replay
import ./archive-run-replay-proof.bend as Run
import ./archive-writer-proof.bend as Writer
import ./encoder-frame-proof.bend as Enc
import ./frame-built-proof.bend as Fit
import ./header-emitted-proof.bend as E
import ./main-frame-read-proof.bend as Read
import ./tar.bend as Tar
import ./window-proof.bend as W
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def nlen(e: Entry.Entry) -> U32:
  match e:
    case Entry.File{n, _, _, _}: n
    case Entry.Dir{n, _}: n

def name(e: Entry.Entry) -> Tree.Tree<U32>:
  match e:
    case Entry.File{_, s, _, _}: s
    case Entry.Dir{_, s}: s

def dlen(e: Entry.Entry) -> U32:
  match e:
    case Entry.File{_, _, d, _}: d
    case Entry.Dir{_, _}: 0

def data(e: Entry.Entry) -> Tree.Tree<U32>:
  match e:
    case Entry.File{_, _, _, b}: b
    case Entry.Dir{_, _}: Packed.alloc(0)

def kind(e: Entry.Entry) -> U32:
  match e:
    case Entry.File{_, _, _, _}: 48
    case Entry.Dir{_, _}: 53

def mode(e: Entry.Entry) -> U32:
  match e:
    case Entry.File{_, _, _, _}: 420
    case Entry.Dir{_, _}: 493

def byte(e: Entry.Entry) -> {Bytes.b8(kind(e)) == kind(e) : U32}:
  match e:
    case Entry.File{_, _, _, _}: {==}
    case Entry.Dir{_, _}: {==}

def Name(+e: Entry.Entry, +h: Tree.Tree<U32>, +p: U32, +fin: Writer.Buffer, -path: Maybe<&1, Bytes.Bytes>) -> Type:
  +len = Run.len(fin)
  +t = Run.tree(fin)
  @+ch: {G.Canon(512, h) == True{} : Bool} ->
    @+head: N.le(Nat.add(U32.to_nat(p), 512n), U32.to_nat(len)) ->
    @+wire: {W.window(U32.to_nat(p), 512n, A.content(len, t)) == A.content(512, h) : String} ->
    Read.name_at(len, t, p, U32.add(U32.add(p, 512), dlen(e)), nlen(e), name(e), path)

def observed(+e: Entry.Entry, +h: Tree.Tree<U32>, +ck: U32, +p: U32, +a: Tree.Tree<U32>, +fin: Writer.Buffer, +acc: List<&2, Entry.Entry>, +lim: Nat, path: Maybe<&1, Bytes.Bytes>,
    +ct: {G.Canon(Run.len(fin), Run.tree(fin)) == True{} : Bool}, +cd: {G.Canon(dlen(e), data(e)) == True{} : Bool},
    +rt: Run.Room(fin, lim), rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim), hu: N.le(lim, L.pow2(32n)),
    align: {U32.to_nat(p) == Nat.mul(U32.to_nat(U32.shrn(p, 2n)), 4n) : Nat},
    +sz: {U32.is_le(dlen(e), Tar.pad(dlen(e))) == True{} : Bool},
    finish: {Enc.next(p, dlen(e)) == U32.add(U32.add(p, 512), Tar.pad(dlen(e))) : U32},
    hdr: {G.Canon(512, h) == True{} : Bool} & E.Evidence(128n, h, ck, dlen(e), kind(e)),
    windows: Link.Windows(p, dlen(e), h, data(e), Run.len(fin), Run.tree(fin)), named: Name(e, h, p, fin, path)) ->
    Replay.ExactStep(Writer.Buf{p, a}, Link.after(p, a, h, dlen(e), data(e)), fin, e, acc, Tar.Pax{path, None{}}):
  match e hdr windows:
    case Entry.File{+nl, +s, +d, +b} Tuple{+ch, ev} Tuple{Tuple{+head, Tuple{+body, pad}}, Tuple{+wh, wb}}:
      +len = Run.len(fin)
      +t = Run.tree(fin)
      +rd = Fit.grow_lt(U32.to_nat(d), U32.to_nat(len), lim,
        N.le_trans(U32.to_nat(d), Nat.add(U32.to_nat(U32.add(p, 512)), U32.to_nat(d)), U32.to_nat(len),
          N.le_add_left(U32.to_nat(d), U32.to_nat(U32.add(p, 512))), body), rt)
      +entry : Entry.Entry = Entry.File{nl, s, d, b}
      +size_eq : {dlen(entry) == d : U32} = {==}
      +kind_eq : {kind(entry) == 48 : U32} = {==}
      certificate : E.Evidence(128n, h, ck, d, 48) =
        (%size_eq : E.Evidence(128n, h, ck, _, 48);
         %kind_eq : E.Evidence(128n, h, ck, dlen(entry), _); ev)
      Read.file(len, t, p, Enc.next(p, d), h, ck, nl, s,
        d, b, lim, acc, path, ct, ch, cd, rt, rh, rd, hu, head, body, pad, sz, align, finish, wh, wb, certificate, named(ch, head, wh))
    case Entry.Dir{+nl, +s} Tuple{+ch, ev} Tuple{Tuple{+head, Tuple{_, pad}}, Tuple{+wh, _}}:
      +entry : Entry.Entry = Entry.Dir{nl, s}
      +size_eq : {dlen(entry) == 0 : U32} = {==}
      +kind_eq : {kind(entry) == 53 : U32} = {==}
      certificate : E.Evidence(128n, h, ck, 0, 53) =
        (%size_eq : E.Evidence(128n, h, ck, _, 53);
         %kind_eq : E.Evidence(128n, h, ck, dlen(entry), _); ev)
      Read.dir(Run.len(fin), Run.tree(fin), p, Enc.next(p, 0), h, ck, nl, s,
        lim, acc, path, ct, ch, rt, rh, hu, head, pad, align, finish, wh, certificate, named(ch, head, wh))
