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
import ./frame-ready-proof.bend as Ready
import ./frame-write-proof.bend as PackedFrame
import ./tar.bend as Tar
import ./window-proof.bend as W
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def after(+o: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>) -> Writer.Buffer:
  Writer.Buf{Enc.next(o, d), PackedFrame.frame_tree(o, a, h, d, b)}

def after_model(+o: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>) ->
    {after(o, a, h, d, b) == Writer.Buf{Enc.next(o, d), PackedFrame.frame_tree(o, a, h, d, b)} : Writer.Buffer}:
  {==}

def written_main(+o: U32, +a: Tree.Tree<U32>, +n: U32, +s: Tree.Tree<U32>,
    +d: U32, +b: Tree.Tree<U32>, +kind: U32, +mode: U32) ->
    {after(o, a, PackedFrame.header_model(U32.min(n, 100), s, mode, d, kind), d, b) ==
      Writer.written(False{}, o, a, n, s, d, b, kind, mode) : Writer.Buffer}:
  +h = PackedFrame.header_model(U32.min(n, 100), s, mode, d, kind)
  %Writer.written_main(o, a, n, s, d, b, kind, mode) : {after(o, a, h, d, b) == _ : Writer.Buffer}
  %Enc.main_tree_model(o, a, n, s, kind, mode, d, b) : {after(o, a, h, d, b) == Writer.Buf{Enc.next(o, d), _} : Writer.Buffer}
  after_model(o, a, h, d, b)

def written_pax(+o: U32, +a: Tree.Tree<U32>, +n: U32, +s: Tree.Tree<U32>,
    +d: U32, +b: Tree.Tree<U32>, +kind: U32, +mode: U32) ->
    {after(Enc.next(o, Tar.rec.len(n)), Enc.pax_tree(o, a, n, s), PackedFrame.header_model(U32.min(n, 100), s, mode, d, kind), d, b) ==
      Writer.written(True{}, o, a, n, s, d, b, kind, mode) : Writer.Buffer}:
  +p = Enc.next(o, Tar.rec.len(n))
  +mid = Enc.pax_tree(o, a, n, s)
  +h = PackedFrame.header_model(U32.min(n, 100), s, mode, d, kind)
  %Writer.written_pax(o, a, n, s, d, b, kind, mode) : {after(p, mid, h, d, b) == _ : Writer.Buffer}
  %Enc.main_tree_model(p, mid, n, s, kind, mode, d, b) : {after(p, mid, h, d, b) == Writer.Buf{Enc.next(p, d), _} : Writer.Buffer}
  after_model(p, mid, h, d, b)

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

def ReadShort(+e: Entry.Entry, +o: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +lim: Nat) -> Type:
  @+fin: Writer.Buffer -> @+acc: List<&2, Entry.Entry> ->
    @+cf: {G.Canon(Run.len(fin), Run.tree(fin)) == True{} : Bool} -> @+room: Run.Room(fin, lim) ->
    {Enc.next(o, d) == U32.add(U32.add(o, 512), Tar.pad(d)) : U32} -> Windows(o, d, h, b, Run.len(fin), Run.tree(fin)) ->
    Link.ExactStep(Writer.Buf{o, a}, after(o, a, h, d, b), fin, e, acc, Steps.blank())

def short_windows(+e: Entry.Entry, +o: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +lim: Nat,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)),
    +head: {U32.to_nat(U32.add(o, 512)) == Nat.add(U32.to_nat(o), 512n) : Nat},
    +finish: {Enc.next(o, d) == U32.add(U32.add(o, 512), Tar.pad(d)) : U32},
    +end: {U32.to_nat(Enc.next(o, d)) == Nat.add(U32.to_nat(U32.add(o, 512)), U32.to_nat(Tar.pad(d))) : Nat},
    +data: N.le(Nat.add(U32.to_nat(U32.add(o, 512)), U32.to_nat(d)), U32.to_nat(Enc.next(o, d))),
    +rm: N.lt(Nat.add(U32.to_nat(Enc.next(o, d)), 3n), lim),
    +cm: {G.Canon(Enc.next(o, d), PackedFrame.frame_tree(o, a, h, d, b)) == True{} : Bool},
    good: Run.Good(after(o, a, h, d, b), 4294967295),
    advance: N.le(1n+Run.blocks(Writer.Buf{o, a}), Run.blocks(after(o, a, h, d, b))),
    pre: Prefix.Prefix(Run.content(Writer.Buf{o, a}), Run.content(after(o, a, h, d, b))),
    windows: {W.window(U32.to_nat(o), 512n, Run.content(after(o, a, h, d, b))) == A.content(512, h) : String} &
      {W.window(U32.to_nat(U32.add(o, 512)), U32.to_nat(d), Run.content(after(o, a, h, d, b))) == A.content(d, b) : String},
    read: ReadShort(e, o, a, h, d, b, lim)) -> Run.Next(e, Writer.Buf{o, a}, after(o, a, h, d, b)):
  match windows:
    case Tuple{wh, wb}:
      (good, tail => acc => fin => next =>
        Link.single(Writer.Buf{o, a}, after(o, a, h, d, b), fin, e, acc, tail, advance, pre, next,
          cf => rf => suffix => read(fin, acc, cf, from_room(fin, lim, full, rf), finish,
            observe(o, a, h, d, b, fin, lim, full, hu, head, end, data, cm, rm, wh, wb, cf, rf, suffix))))

def short_at(+e: Entry.Entry, +o: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +lim: Nat, +cap: U32,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)), cap_eq: {cap == 4294967295 : U32},
    ready: Ready.Ready(o, d, a, h, b, 1024n, cap, lim, 511n),
    read: ReadShort(e, o, a, h, d, b, lim)) ->
    Run.Next(e, Writer.Buf{o, a}, after(o, a, h, d, b)):
  (+head, +finish, +end, +data, reserve, +rm, alignment, layout) = ready
  (+q, align, advance) = alignment
  (+cm, pre, windows) = layout
  +out = after(o, a, h, d, b)
  good : Run.Good(out, 4294967295) =
    (%cap_eq : Run.Good(out, _); good_frame(o, a, h, d, b, q, cap, cm, align, reserve))
  short_windows(e, o, a, h, d, b, lim, full, hu, head, finish, end, data, rm, cm, good, advance, pre, windows, read)

def short(+e: Entry.Entry, +o: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +lim: Nat,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)),
    ready: Ready.Ready(o, d, a, h, b, 1024n, 4294967295, lim, 511n),
    read: ReadShort(e, o, a, h, d, b, lim)) ->
    Run.Next(e, Writer.Buf{o, a}, after(o, a, h, d, b)):
  short_at(e, o, a, h, d, b, lim, 4294967295, full, hu, {==}, ready, read)

def PaxRead(+o: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +v: U32, +record: Tree.Tree<U32>, +nl: U32, +name: Tree.Tree<U32>, +lim: Nat) -> Type:
  @+fin: Writer.Buffer -> @+acc: List<&2, Entry.Entry> ->
    @+cf: {G.Canon(Run.len(fin), Run.tree(fin)) == True{} : Bool} -> @+room: Run.Room(fin, lim) ->
    {Enc.next(o, v) == U32.add(U32.add(o, 512), Tar.pad(v)) : U32} -> Windows(o, v, h, record, Run.len(fin), Run.tree(fin)) ->
    Link.ExactPax(Writer.Buf{o, a}, after(o, a, h, v, record), fin, nl, name, acc)

def PaxMain(+e: Entry.Entry, +p: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>,
    +nl: U32, +name: Tree.Tree<U32>, +lim: Nat) -> Type:
  @+fin: Writer.Buffer -> @+acc: List<&2, Entry.Entry> ->
    @+cf: {G.Canon(Run.len(fin), Run.tree(fin)) == True{} : Bool} -> @+room: Run.Room(fin, lim) ->
    {Enc.next(p, d) == U32.add(U32.add(p, 512), Tar.pad(d)) : U32} -> Windows(p, d, h, b, Run.len(fin), Run.tree(fin)) ->
    Link.ExactStep(Writer.Buf{p, a}, after(p, a, h, d, b), fin, e, acc, Steps.path(nl, name))

type Placement<+o: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +r: Nat, +cap: U32, +lim: Nat> is Type:
  Placed{
    head: {U32.to_nat(U32.add(o, 512)) == Nat.add(U32.to_nat(o), 512n) : Nat},
    finish: {Enc.next(o, d) == U32.add(U32.add(o, 512), Tar.pad(d)) : U32},
    end: {U32.to_nat(Enc.next(o, d)) == Nat.add(U32.to_nat(U32.add(o, 512)), U32.to_nat(Tar.pad(d))) : Nat},
    data: N.le(Nat.add(U32.to_nat(U32.add(o, 512)), U32.to_nat(d)), U32.to_nat(Enc.next(o, d))),
    room: N.lt(Nat.add(U32.to_nat(Enc.next(o, d)), 3n), lim),
    canon: {G.Canon(Enc.next(o, d), PackedFrame.frame_tree(o, a, h, d, b)) == True{} : Bool},
    alignment: &q: Nat -> {U32.to_nat(Enc.next(o, d)) == Nat.mul(q, 512n) : Nat} & N.le(Nat.add(U32.to_nat(Enc.next(o, d)), r), U32.to_nat(cap)),
    advance: N.le(1n+Run.blocks(Writer.Buf{o, a}), Run.blocks(after(o, a, h, d, b))),
    prefix: Prefix.Prefix(Run.content(Writer.Buf{o, a}), Run.content(after(o, a, h, d, b))),
    header: {W.window(U32.to_nat(o), 512n, Run.content(after(o, a, h, d, b))) == A.content(512, h) : String},
    payload: {W.window(U32.to_nat(U32.add(o, 512)), U32.to_nat(d), Run.content(after(o, a, h, d, b))) == A.content(d, b) : String} }

def placement(+o: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +r: Nat, +cap: U32, +lim: Nat,
    ready: Ready.Ready(o, d, a, h, b, r, cap, lim, 511n)) -> Placement<o, a, h, d, b, r, cap, lim>:
  (head, finish, end, data, reserve, rm, aligned, layout) = ready
  (+q, eq, advance) = aligned
  (c, prefix, windows) = layout
  match windows:
    case Tuple{wh, wb}:
      Placed{head, finish, end, data, rm, c, (q, eq, reserve), advance, prefix, wh, wb}

def long_frames(+e: Entry.Entry, +o: U32, +a: Tree.Tree<U32>, +xh: Tree.Tree<U32>, +v: U32, +record: Tree.Tree<U32>,
    +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +nl: U32, +name: Tree.Tree<U32>, +lim: Nat, +r: Nat, +cap: U32,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)), cap_eq: {cap == 4294967295 : U32},
    first: Placement<o, a, xh, v, record, r, cap, lim>,
    next: Placement<Enc.next(o, v), PackedFrame.frame_tree(o, a, xh, v, record), h, d, b, 1024n, cap, lim>,
    ext: PaxRead(o, a, xh, v, record, nl, name, lim),
    main: PaxMain(e, Enc.next(o, v), PackedFrame.frame_tree(o, a, xh, v, record), h, d, b, nl, name, lim)) ->
    Run.Next(e, Writer.Buf{o, a}, after(Enc.next(o, v), PackedFrame.frame_tree(o, a, xh, v, record), h, d, b)):
  Placed{head1, finish1, end1, data1, rm1, cm1, _, advance1, pre1, wh1, wb1} = first
  Placed{head2, finish2, end2, data2, rm2, +cm2, align2, advance2, pre2, wh2, wb2} = next
  (+q, aligned, reserve) = align2
  +p = Enc.next(o, v)
  +mid = PackedFrame.frame_tree(o, a, xh, v, record)
  +end = after(p, mid, h, d, b)
  good : Run.Good(end, 4294967295) = (%cap_eq : Run.Good(end, _); good_frame(p, mid, h, d, b, q, cap, cm2, aligned, reserve))
  (good, tail => acc => fin => suffix =>
    Link.pax(Writer.Buf{o, a}, after(o, a, xh, v, record), end, fin, e, acc, tail, nl, name, advance1, advance2, pre1, pre2, suffix,
      cf => rf => pre => ext(fin, acc, cf, from_room(fin, lim, full, rf), finish1,
        observe(o, a, xh, v, record, fin, lim, full, hu, head1, end1, data1, cm1, rm1, wh1, wb1, cf, rf, pre)),
      cf => rf => pre => main(fin, acc, cf, from_room(fin, lim, full, rf), finish2,
        observe(p, mid, h, d, b, fin, lim, full, hu, head2, end2, data2, cm2, rm2, wh2, wb2, cf, rf, pre))))
