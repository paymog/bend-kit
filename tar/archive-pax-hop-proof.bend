import Base
import ./archive-entries-proof.bend as E
import ./archive-frame-link-proof.bend as Link
import ./archive-grow-proof.bend as G
import ./archive-main-read-proof.bend as Main
import ./archive-pax-ready-proof.bend as Ready
import ./archive-replay-link-proof.bend as Replay
import ./archive-run-replay-proof.bend as Run
import ./archive-terminal-positions-proof.bend as Pos
import ./archive-write-ready-proof.bend as Write
import ./archive-writer-proof.bend as Writer
import ./encode-room-proof.bend as Room
import ./encoder-frame-proof.bend as Enc
import ./entry-readback-proof.bend as Body
import ./frame-archive-proof.bend as Frame
import ./frame-budget-order-proof.bend as Order
import ./frame-write-proof.bend as Model
import ./header-built-proof.bend as H
import ./header-name-layout-proof.bend as Layout
import ./main-frame-read-proof.bend as Read
import ./pax-archive-read-proof.bend as Pax
import ./pax-record-observed-proof.bend as Obs
import ./pax-width-proof.bend as Width
import ./tar.bend as Tar
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as B
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def ext(+o: U32, +a: Tree.Tree<U32>, +n: U32, +s: Tree.Tree<U32>, +lim: Nat, +q: Nat,
    +cs: {G.Canon(n, s) == True{} : Bool}, +rs: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    +rv: N.lt(Nat.add(U32.to_nat(Tar.rec.len(n)), 3n), lim), +rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim),
    +hu: N.le(lim, L.pow2(32n)), +aligned: {U32.to_nat(o) == Nat.mul(q, 512n) : Nat},
    +sz: {U32.is_le(Tar.rec.len(n), Tar.pad(Tar.rec.len(n))) == True{} : Bool},
    +length: {U32.to_nat(Tar.rec.len(n)) == Nat.add(Nat.add(U32.to_nat(n), 7n), U32.to_nat(Tar.digits(Tar.rec.len(n)))) : Nat},
    nz: {U32.is_ne(n, 0) == True{} : Bool}, hdr: H.For(Enc.pax_header(Tar.rec.len(n)), H.checksum(14, Enc.header_source(), 420, Tar.rec.len(n), 120), Tar.rec.len(n), 120),
    record: Obs.Observed(Tar.rec.len(n), Tar.digits(Tar.rec.len(n)), n, s),
    +fin: Writer.Buffer, +acc: List<&2, E.Entry>,
    +cf: {G.Canon(Run.len(fin), Run.tree(fin)) == True{} : Bool}, +rf: Run.Room(fin, lim),
    end: {Enc.next(o, Tar.rec.len(n)) == U32.add(U32.add(o, 512), Tar.pad(Tar.rec.len(n))) : U32},
    windows: Link.Windows(o, Tar.rec.len(n), Enc.pax_header(Tar.rec.len(n)), Enc.record(n, s), Run.len(fin), Run.tree(fin))) ->
    Replay.ExactPax(Writer.Buf{o, a}, Link.after(o, a, Enc.pax_header(Tar.rec.len(n)), Tar.rec.len(n), Enc.record(n, s)), fin, n, s, acc):
  match hdr windows:
    case Tuple{ch, ev} Tuple{Tuple{head, Tuple{+body, pad}}, Tuple{wh, wb}}:
      +v = Tar.rec.len(n)
      +p = U32.add(o, 512)
      +len = Run.len(fin)
      +t = Run.tree(fin)
      Read.extension(len, t, o, Enc.next(o, v), Enc.pax_header(v), H.checksum(14, Enc.header_source(), 420, v, 120), n, s, v, lim, acc,
        cf, ch, rf, rh, hu, head, pad, sz, Pos.word_index(o, q, 512n, 128n, aligned, {==}), end, wh, ev,
        Pax.from_writer(len, t, p, v, n, s, lim, cf, cs, rf, rs, rv, hu, body, length, nz, wb, Ready.written(n, v, length), record))

def linked(+e: E.Entry, +o: U32, +a: Tree.Tree<U32>, +xh: Tree.Tree<U32>, +v: U32, +record: Tree.Tree<U32>,
    +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +n: U32, +s: Tree.Tree<U32>, +lim: Nat, +r: Nat, +cap: U32,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)), cap_eq: {cap == 4294967295 : U32},
    proof: Link.Placement<o, a, xh, v, record, r, cap, lim> &
      Link.Placement<Enc.next(o, v), Model.frame_tree(o, a, xh, v, record), h, d, b, 1024n, cap, lim> &
      {U32.to_nat(Enc.next(o, v)) == Nat.mul(U32.to_nat(U32.shrn(Enc.next(o, v), 2n)), 4n) : Nat},
    ext_read: Link.PaxRead(o, a, xh, v, record, n, s, lim),
    main_read: {U32.to_nat(Enc.next(o, v)) == Nat.mul(U32.to_nat(U32.shrn(Enc.next(o, v), 2n)), 4n) : Nat} ->
      Link.PaxMain(e, Enc.next(o, v), Model.frame_tree(o, a, xh, v, record), h, d, b, n, s, lim)) ->
    Run.Next(e, Writer.Buf{o, a}, Link.after(Enc.next(o, v), Model.frame_tree(o, a, xh, v, record), h, d, b)):
  (first, second, aligned) = proof
  Link.long_frames(e, o, a, xh, v, record, h, d, b, n, s, lim, r, cap,
    full, hu, cap_eq, first, second, ext_read, main_read(aligned))

def assemble(+e: E.Entry, +o: U32, +a: Tree.Tree<U32>, +lim: Nat, +q: Nat, +cap: U32, +r: Nat,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)), +hc: N.lt(U32.to_nat(cap), lim), cap_eq: {cap == 4294967295 : U32},
    +rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim), +rs: N.lt(Nat.add(U32.to_nat(Main.nlen(e)), 3n), lim),
    +rv: N.lt(Nat.add(U32.to_nat(Tar.rec.len(Main.nlen(e))), 3n), lim),
    +cs: {G.Canon(Main.nlen(e), Main.name(e)) == True{} : Bool}, +cb: {G.Canon(Main.dlen(e), Main.data(e)) == True{} : Bool},
    +ca: {G.Canon(o, a) == True{} : Bool}, +aligned: {U32.to_nat(o) == Nat.mul(q, 512n) : Nat},
    +reserve: N.le(511n, r), +r_eq: {r == Nat.add(Nat.add(U32.to_nat(512), 1024n), U32.to_nat(Tar.pad(Main.dlen(e)))) : Nat},
    +sv: {U32.is_le(Tar.rec.len(Main.nlen(e)), Tar.pad(Tar.rec.len(Main.nlen(e)))) == True{} : Bool},
    +sd: {U32.is_le(Main.dlen(e), Tar.pad(Main.dlen(e))) == True{} : Bool},
    fit: N.le(Nat.add(U32.to_nat(o), Nat.add(Nat.add(U32.to_nat(512), r), U32.to_nat(Tar.pad(Tar.rec.len(Main.nlen(e)))))), U32.to_nat(cap)),
    +length: {U32.to_nat(Tar.rec.len(Main.nlen(e))) == Nat.add(Nat.add(U32.to_nat(Main.nlen(e)), 7n), U32.to_nat(Tar.digits(Tar.rec.len(Main.nlen(e))))) : Nat},
    nz: {U32.is_ne(Main.nlen(e), 0) == True{} : Bool},
    xhdr: H.For(Enc.pax_header(Tar.rec.len(Main.nlen(e))), H.checksum(14, Enc.header_source(), 420, Tar.rec.len(Main.nlen(e)), 120), Tar.rec.len(Main.nlen(e)), 120),
    hdr: H.For(Model.header_model(100, Main.name(e), Main.mode(e), Main.dlen(e), Main.kind(e)),
      H.checksum(100, Main.name(e), Main.mode(e), Main.dlen(e), Main.kind(e)), Main.dlen(e), Main.kind(e)),
    record: Obs.Observed(Tar.rec.len(Main.nlen(e)), Tar.digits(Tar.rec.len(Main.nlen(e))), Main.nlen(e), Main.name(e))) ->
    Run.Next(e, Writer.Buf{o, a}, Link.after(Enc.next(o, Tar.rec.len(Main.nlen(e))), Enc.pax_tree(o, a, Main.nlen(e), Main.name(e)),
      Model.header_model(100, Main.name(e), Main.mode(e), Main.dlen(e), Main.kind(e)), Main.dlen(e), Main.data(e))):
  match xhdr hdr record:
    case Tuple{+cx, xev} Tuple{+ch, ev} Tuple{+cv, rest}:
      +n = Main.nlen(e)
      +s = Main.name(e)
      +v = Tar.rec.len(n)
      +t = Enc.record(n, s)
      +xh = Enc.pax_header(v)
      +h = Model.header_model(100, s, Main.mode(e), Main.dlen(e), Main.kind(e))
      +d = Main.dlen(e)
      +b = Main.data(e)
      +p = Enc.next(o, v)
      +mid = Model.frame_tree(o, a, xh, v, t)
      +mid_eq = Enc.pax_tree_model(o, a, n, s)
      +above = Width.le_nat(v, Tar.pad(v), sv)
      %mid_eq : Run.Next(e, Writer.Buf{o, a}, Link.after(p, _, h, d, b))
      linked(e, o, a, xh, v, t, h, d, b, n, s, lim, r, cap, full, hu, cap_eq,
        Ready.two(o, a, xh, v, t, h, d, b, lim, cap, r, hu, hc, r_eq, Width.le_nat(d, Tar.pad(d), sd), ch, cb,
          Link.placement(o, a, xh, v, t, r, cap, lim, Frame.prepared(o, a, xh, v, t, q, r, cap, lim, ca, cx, cv, aligned, reserve, hu, hc, above, fit))),
        fin => acc => cf => rf => end => windows =>
          ext(o, a, n, s, lim, q, cs, rs, rv, rh, hu, aligned, sv, length, nz, (cx, xev), (cv, rest), fin, acc, cf, rf, end, windows),
        main_align => fin => acc => cf => rf => end => windows =>
          Main.observed(e, h, H.checksum(100, s, Main.mode(e), d, Main.kind(e)), p, mid, fin, acc, lim, Some{E.bytes(n, s)}, cf, cb, rf, rh, hu,
            main_align, sd, end, (ch, ev), windows,
            _ => _ => _ => Body.pax_name(Run.len(fin), Run.tree(fin), U32.add(p, 512), U32.add(p, 512), U32.add(U32.add(p, 512), d), E.bytes(n, s))))

def header_only(+k: U32, +s: Tree.Tree<U32>, +mode: U32, +d: U32, +kind: U32, +tree: Tree.Tree<U32>,
    eq: {Model.header_model(k, s, mode, d, kind) == tree : Tree.Tree<U32>},
    h: Layout.Copied(k, s, Packed.alloc(512)) & H.Ready(k, s, mode, d, kind)) -> H.For(tree, H.checksum(k, s, mode, d, kind), d, kind):
  (_, hdr) = h
  H.at(k, s, mode, d, kind, tree, eq, hdr)

def size(+d: U32, +room: U32, +good: {Room.data_fit(room, d) == True{} : Bool}) -> {U32.is_le(d, Tar.pad(d)) == True{} : Bool}:
  +a = U32.is_le(1536, room)
  +b = U32.is_le(d, Tar.pad(d))
  +c = U32.is_le(Tar.pad(d), U32.sub(room, 1536))
  B.and_left(b, c, B.and_right(a, Bool.and(b, c), good))

def bounded(+e: E.Entry, +o: U32, +a: Tree.Tree<U32>, +lim: Nat, +q: Nat,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)), +hc: N.lt(U32.to_nat(4294967295), lim),
    +rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim), +cs: {G.Canon(Main.nlen(e), Main.name(e)) == True{} : Bool},
    +cb: {G.Canon(Main.dlen(e), Main.data(e)) == True{} : Bool}, +ca: {G.Canon(o, a) == True{} : Bool},
    +aligned: {U32.to_nat(o) == Nat.mul(q, 512n) : Nat}, +long: {U32.is_lt(100, Main.nlen(e)) == True{} : Bool},
    nz: {U32.is_ne(Main.nlen(e), 0) == True{} : Bool}, sd: {U32.is_le(Main.dlen(e), Tar.pad(Main.dlen(e))) == True{} : Bool},
    budget: Room.PathRoom(o, Main.dlen(e), Main.nlen(e))) ->
    Run.Next(e, Writer.Buf{o, a}, Link.after(Enc.next(o, Tar.rec.len(Main.nlen(e))), Enc.pax_tree(o, a, Main.nlen(e), Main.name(e)),
      Model.header_model(100, Main.name(e), Main.mode(e), Main.dlen(e), Main.kind(e)), Main.dlen(e), Main.data(e))):
  (+hn, +sv, fit) = budget
  +n = Main.nlen(e)
  +s = Main.name(e)
  +d = Main.dlen(e)
  +v = Tar.rec.len(n)
  +cap : U32 = 4294967295
  +r = Nat.add(Nat.add(U32.to_nat(512), 1024n), U32.to_nat(Tar.pad(d)))
  +rs = Ready.name_room(n, cap, lim, hc, Ready.slack(n, 4294967040, cap, {==}, {==}, hn))
  +path : N.le(Nat.add(U32.to_nat(o), Nat.add(Nat.add(U32.to_nat(512), r), U32.to_nat(Tar.pad(v)))), U32.to_nat(cap)) =
    Order.path_budget(o, 512, d, v, 1024n, r, cap, {==},
      (%Equal.sym(Nat, Nat.add(U32.to_nat(512), 1024n), 1536n, {==}) :
        N.le(Nat.add(U32.to_nat(o), Nat.add(_, Nat.add(U32.to_nat(Tar.pad(d)), Nat.add(U32.to_nat(512), U32.to_nat(Tar.pad(v)))))), U32.to_nat(cap));
       %Equal.sym(Nat, U32.to_nat(512), 512n, {==}) :
        N.le(Nat.add(U32.to_nat(o), Nat.add(1536n, Nat.add(U32.to_nat(Tar.pad(d)), Nat.add(_, U32.to_nat(Tar.pad(v)))))), U32.to_nat(cap)); fit))
  +rv = Ready.record_room(o, v, r, cap, lim, hc, Width.le_nat(v, Tar.pad(v), sv), path)
  +length = Ready.record_length(n, hn, long)
  +small = N.le_of_lt(100n, U32.to_nat(n), Width.lt_nat(100, n, long))
  +reserve : N.le(511n, r) =
    N.le_trans(511n, Nat.add(U32.to_nat(512), 1024n), r, {==}, N.le_add_right(Nat.add(U32.to_nat(512), 1024n), U32.to_nat(Tar.pad(d))))
  assemble(e, o, a, lim, q, cap, r, full, hu, hc, {==}, rh, rs, rv, cs, cb, ca, aligned, reserve, {==}, sv, sd, path, length, nz,
    header_only(14, Enc.header_source(), 420, v, 120, Enc.pax_header(v), Enc.pax_header_model(v), Write.header(14, 14, Enc.header_source(), 420, v, 120, lim, {==},
      N.lt_of_le_of_lt(Nat.add(U32.to_nat(14), 3n), Nat.add(U32.to_nat(512), 3n), lim, {==}, rh), rh, hu, {==}, {==}, {==})),
    header_only(100, s, Main.mode(e), d, Main.kind(e), Model.header_model(100, s, Main.mode(e), d, Main.kind(e)), {==},
      Write.header(n, 100, s, Main.mode(e), d, Main.kind(e), lim, cs, rs, rh, hu, small, {==}, Main.byte(e))),
    Obs.build(v, Tar.digits(v), n, s, lim, cs, rs, rv, hu, Ready.written(n, v, length)))

def run(+e: E.Entry, +o: U32, +a: Tree.Tree<U32>, +lim: Nat, +q: Nat,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)), +hc: N.lt(U32.to_nat(4294967295), lim),
    +rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim), +cs: {G.Canon(Main.nlen(e), Main.name(e)) == True{} : Bool},
    +cb: {G.Canon(Main.dlen(e), Main.data(e)) == True{} : Bool}, +ca: {G.Canon(o, a) == True{} : Bool},
    aligned: {U32.to_nat(o) == Nat.mul(q, 512n) : Nat}, +long: {U32.is_lt(100, Main.nlen(e)) == True{} : Bool},
    nz: {U32.is_ne(Main.nlen(e), 0) == True{} : Bool},
    +room: {Tar.enc.room(o, Main.dlen(e), Main.nlen(e), True{}) == True{} : Bool}) ->
    Run.Next(e, Writer.Buf{o, a}, Writer.written(True{}, o, a, Main.nlen(e), Main.name(e), Main.dlen(e), Main.data(e), Main.kind(e), Main.mode(e))):
  +n = Main.nlen(e)
  +d = Main.dlen(e)
  +s = Main.name(e)
  +v = Tar.rec.len(n)
  +p = Enc.next(o, v)
  +m = Enc.pax_tree(o, a, n, s)
  +b = Main.data(e)
  +mode = Main.mode(e)
  +kind = Main.kind(e)
  +native = Link.written_pax(o, a, n, s, d, b, kind, mode)
  +le = N.le_of_lt(100n, U32.to_nat(n), Width.lt_nat(100, n, long))
  +left = B.min_false(n, 100,
    (%Equal.sym(Bool, U32.is_lt(n, 100), Nat.is_lt(U32.to_nat(n), 100n), L.u32_is_lt_nat(n, 100)) : {_ == False{} : Bool};
     N.not_lt_of_le(100n, U32.to_nat(n), le)))
  %native : Run.Next(e, Writer.Buf{o, a}, _)
  %Equal.sym(U32, U32.min(n, 100), 100, left) :
    Run.Next(e, Writer.Buf{o, a}, Link.after(p, m, Model.header_model(_, s, mode, d, kind), d, b))
  bounded(e, o, a, lim, q, full, hu, hc, rh, cs, cb, ca, aligned, long, nz,
    size(d, U32.sub(4294967295, o), Room.data_ok(o, d, n, True{}, room)), Room.accepted(o, d, n, room))
