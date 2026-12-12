import Base
import ./archive-copy-proof.bend as A
import ./archive-entries-proof.bend as Entry
import ./archive-frame-prefix-proof.bend as Prefix
import ./archive-grow-proof.bend as G
import ./archive-replay-link-proof.bend as Link
import ./archive-replay-steps-proof.bend as Steps
import ./archive-run-replay-proof.bend as Run
import ./archive-writer-proof.bend as Writer
import ./encoder-frame-proof.bend as Enc
import ./frame-archive-proof.bend as Frame
import ./frame-built-proof.bend as Built
import ./frame-ready-proof.bend as Ready
import ./frame-write-proof.bend as PackedFrame
import ./tar.bend as Tar
import ./window-proof.bend as W
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def after(+o: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>) -> Writer.Buffer:
  Writer.Buf{Enc.next(o, d), PackedFrame.frame_tree(o, a, h, d, b)}

def from_room(+fin: Writer.Buffer, +lim: Nat, eq: {lim == L.pow2(32n) : Nat}, room: Run.Room(fin, L.pow2(32n))) -> Run.Room(fin, lim):
  %Equal.sym(Nat, lim, L.pow2(32n), eq) : Run.Room(fin, _)
  room

def Windows(+o: U32, +d: U32, +h: Tree.Tree<U32>, +b: Tree.Tree<U32>, +len: U32, +t: Tree.Tree<U32>) -> Type:
  +p = U32.add(o, 512)
  (N.le(Nat.add(U32.to_nat(o), 512n), U32.to_nat(len)) &
    N.le(Nat.add(U32.to_nat(p), U32.to_nat(d)), U32.to_nat(len)) &
    N.le(Nat.add(U32.to_nat(p), U32.to_nat(Tar.pad(d))), U32.to_nat(len))) &
  {W.window(U32.to_nat(o), 512n, A.content(len, t)) == A.content(512, h) : String} &
  {W.window(U32.to_nat(p), U32.to_nat(d), A.content(len, t)) == A.content(d, b) : String}

def observe(+o: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +fin: Writer.Buffer, +lim: Nat,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)),
    +head: {U32.to_nat(U32.add(o, 512)) == Nat.add(U32.to_nat(o), 512n) : Nat},
    +end: {U32.to_nat(Enc.next(o, d)) == Nat.add(U32.to_nat(U32.add(o, 512)), U32.to_nat(Tar.pad(d))) : Nat},
    data: N.le(Nat.add(U32.to_nat(U32.add(o, 512)), U32.to_nat(d)), U32.to_nat(Enc.next(o, d))),
    +cm: {G.Canon(Enc.next(o, d), PackedFrame.frame_tree(o, a, h, d, b)) == True{} : Bool},
    +rm: N.lt(Nat.add(U32.to_nat(Enc.next(o, d)), 3n), lim),
    +wh: {W.window(U32.to_nat(o), 512n, A.content(Enc.next(o, d), PackedFrame.frame_tree(o, a, h, d, b))) == A.content(512, h) : String},
    +wb: {W.window(U32.to_nat(U32.add(o, 512)), U32.to_nat(d), A.content(Enc.next(o, d), PackedFrame.frame_tree(o, a, h, d, b))) == A.content(d, b) : String},
    +cf: {G.Canon(Run.len(fin), Run.tree(fin)) == True{} : Bool}, rf: Run.Room(fin, L.pow2(32n)),
    end_prefix: Prefix.Prefix(Run.content(after(o, a, h, d, b)), Run.content(fin))) -> Windows(o, d, h, b, Run.len(fin), Run.tree(fin)):
  Frame.retained(o, d, Enc.next(o, d), PackedFrame.frame_tree(o, a, h, d, b), Run.len(fin), Run.tree(fin), h, b, lim,
    cm, cf, rm, from_room(fin, lim, full, rf), hu, head, end, data, wh, wb, end_prefix)

def good_frame(+o: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +q: Nat, +cap: U32,
    c: {G.Canon(Enc.next(o, d), PackedFrame.frame_tree(o, a, h, d, b)) == True{} : Bool},
    aligned: {U32.to_nat(Enc.next(o, d)) == Nat.mul(q, 512n) : Nat},
    reserve: N.le(Nat.add(U32.to_nat(Enc.next(o, d)), 1024n), U32.to_nat(cap))) -> Run.Good(after(o, a, h, d, b), cap):
  (c, (q, aligned, reserve))

def short(+e: Entry.Entry, +o: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +lim: Nat,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)),
    ready: Ready.Ready(o, d, a, h, b, 1024n, 4294967295, lim, 511n),
    read: (@+fin: Writer.Buffer -> @+acc: List<&2, Entry.Entry> ->
      @+cf: {G.Canon(Run.len(fin), Run.tree(fin)) == True{} : Bool} -> @+room: Run.Room(fin, lim) ->
      {Enc.next(o, d) == U32.add(U32.add(o, 512), Tar.pad(d)) : U32} -> Windows(o, d, h, b, Run.len(fin), Run.tree(fin)) ->
      Link.ExactStep(Writer.Buf{o, a}, after(o, a, h, d, b), fin, e, acc, Steps.blank()))) ->
    Run.Next(e, Writer.Buf{o, a}, after(o, a, h, d, b)):
  (+head, +finish, +end, +data, reserve, +rm, alignment, layout) = ready
  (+q, align, advance) = alignment
  (+cm, pre, wh, wb) = layout
  (good_frame(o, a, h, d, b, q, 4294967295, cm, align, reserve), tail => acc => fin => next =>
    Link.single(Writer.Buf{o, a}, after(o, a, h, d, b), fin, e, acc, tail, advance, pre, next,
      cf => rf => suffix => read(fin, acc, cf, from_room(fin, lim, full, rf), finish,
        observe(o, a, h, d, b, fin, lim, full, hu, head, end, data, cm, rm, wh, wb, cf, rf, suffix))))
