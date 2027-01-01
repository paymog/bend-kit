import Base
import ./archive-copy-proof.bend as A
import ./archive-entries-proof.bend as E
import ./archive-frame-link-proof.bend as Link
import ./archive-grow-proof.bend as G
import ./archive-main-read-proof.bend as Main
import ./archive-run-replay-proof.bend as Run
import ./archive-terminal-positions-proof.bend as Pos
import ./archive-write-ready-proof.bend as Write
import ./archive-writer-proof.bend as Writer
import ./encode-room-proof.bend as Room
import ./frame-archive-proof.bend as Frame
import ./frame-built-proof.bend as Fit
import ./frame-write-proof.bend as Model
import ./header-built-proof.bend as Header
import ./header-name-layout-proof.bend as Layout
import ./name-accepted-proof.bend as Name
import ./pax-width-proof.bend as Width
import ./short-name-archive-proof.bend as Short
import ./tar.bend as Tar
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def ready(+e: E.Entry, +o: U32, +a: Tree.Tree<U32>, +lim: Nat, +q: Nat,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)), +hc: N.lt(U32.to_nat(4294967295), lim),
    +rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim), +rs: N.lt(Nat.add(U32.to_nat(Main.nlen(e)), 3n), lim),
    +cs: {G.Canon(Main.nlen(e), Main.name(e)) == True{} : Bool}, +cb: {G.Canon(Main.dlen(e), Main.data(e)) == True{} : Bool},
    +ca: {G.Canon(o, a) == True{} : Bool}, +aligned: {U32.to_nat(o) == Nat.mul(q, 512n) : Nat},
    +short: N.le(U32.to_nat(Main.nlen(e)), 100n), +sz: {U32.is_le(Main.dlen(e), Tar.pad(Main.dlen(e))) == True{} : Bool},
    fit: N.le(Nat.add(U32.to_nat(o), Nat.add(1536n, U32.to_nat(Tar.pad(Main.dlen(e))))), U32.to_nat(4294967295)),
    nz: Name.Nonzero(U32.to_nat(Main.nlen(e)), Main.name(e), 0),
    header: Layout.Copied(Main.nlen(e), Main.name(e), Packed.alloc(512)) & Header.Ready(Main.nlen(e), Main.name(e), Main.mode(e), Main.dlen(e), Main.kind(e))) ->
    Run.Next(e, Writer.Buf{o, a}, Link.after(o, a, Model.header_model(Main.nlen(e), Main.name(e), Main.mode(e), Main.dlen(e), Main.kind(e)), Main.dlen(e), Main.data(e))):
  match header:
    case Tuple{+layout, Tuple{+ch, ev}}:
      +n = Main.nlen(e)
      +s = Main.name(e)
      +d = Main.dlen(e)
      +b = Main.data(e)
      +kind = Main.kind(e)
      +mode = Main.mode(e)
      +h = Model.header_model(n, s, mode, d, kind)
      Link.short(e, o, a, h, d, b, lim, full, hu,
        Frame.prepared(o, a, h, d, b, q, 1024n, 4294967295, lim, ca, ch, cb, aligned, {==}, hu, hc, Width.le_nat(d, Tar.pad(d), sz),
          Write.short_budget(o, d, 4294967295, fit)),
        fin => acc => cf => rf => end => windows =>
          Main.observed(e, h, Header.checksum(n, s, mode, d, kind), o, a, fin, acc, lim, None{}, cf, cb, rf, rh, hu, Pos.word_index(o, q, 512n, 128n, aligned, {==}), sz,
            end, (ch, ev), windows, canon => head => wh =>
              Short.emitted(n, s, mode, d, kind, Run.len(fin), Run.tree(fin), o, U32.add(o, 512), U32.add(U32.add(o, 512), d), lim,
                cs, cf, canon, rs, rf, rh, hu, head, short, layout, nz, wh)))

def bounded(+e: E.Entry, +o: U32, +a: Tree.Tree<U32>, +lim: Nat, +q: Nat,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)), +hc: N.lt(U32.to_nat(4294967295), lim),
    +rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim), +cs: {G.Canon(Main.nlen(e), Main.name(e)) == True{} : Bool},
    +cb: {G.Canon(Main.dlen(e), Main.data(e)) == True{} : Bool}, +ca: {G.Canon(o, a) == True{} : Bool},
    aligned: {U32.to_nat(o) == Nat.mul(q, 512n) : Nat}, +short: N.le(U32.to_nat(Main.nlen(e)), 100n),
    nz: Name.Nonzero(U32.to_nat(Main.nlen(e)), Main.name(e), 0), budget: Room.DataRoom(o, Main.dlen(e))) ->
    Run.Next(e, Writer.Buf{o, a}, Link.after(o, a, Model.header_model(Main.nlen(e), Main.name(e), Main.mode(e), Main.dlen(e), Main.kind(e)), Main.dlen(e), Main.data(e))):
  (+sz, fit) = budget
  +n = Main.nlen(e)
  +rs = Fit.grow_lt(U32.to_nat(n), U32.to_nat(512), lim, N.le_trans(U32.to_nat(n), 100n, U32.to_nat(512), short, {==}), rh)
  ready(e, o, a, lim, q, full, hu, hc, rh, rs, cs, cb, ca, aligned, short, sz, fit, nz,
    Write.header(n, n, Main.name(e), Main.mode(e), Main.dlen(e), Main.kind(e), lim, cs, rs, rh, hu, N.le_refl(U32.to_nat(n)), short, Main.byte(e)))

def run(+e: E.Entry, +o: U32, +a: Tree.Tree<U32>, +lim: Nat, +q: Nat,
    +full: {lim == L.pow2(32n) : Nat}, +hu: N.le(lim, L.pow2(32n)), +hc: N.lt(U32.to_nat(4294967295), lim),
    +rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim), +cs: {G.Canon(Main.nlen(e), Main.name(e)) == True{} : Bool},
    +cb: {G.Canon(Main.dlen(e), Main.data(e)) == True{} : Bool}, +ca: {G.Canon(o, a) == True{} : Bool},
    aligned: {U32.to_nat(o) == Nat.mul(q, 512n) : Nat}, +short: N.le(U32.to_nat(Main.nlen(e)), 100n),
    nz: Name.Nonzero(U32.to_nat(Main.nlen(e)), Main.name(e), 0),
    room: {Tar.enc.room(o, Main.dlen(e), Main.nlen(e), False{}) == True{} : Bool}) ->
    Run.Next(e, Writer.Buf{o, a}, Writer.written(False{}, o, a, Main.nlen(e), Main.name(e), Main.dlen(e), Main.data(e), Main.kind(e), Main.mode(e))):
  +n = Main.nlen(e)
  +d = Main.dlen(e)
  +s = Main.name(e)
  +b = Main.data(e)
  +kind = Main.kind(e)
  +mode = Main.mode(e)
  +native = Link.written_main(o, a, n, s, d, b, kind, mode)
  %native : Run.Next(e, Writer.Buf{o, a}, _)
  %Equal.sym(U32, U32.min(n, 100), n, A.min_left(n, 100, short)) :
    Run.Next(e, Writer.Buf{o, a}, Link.after(o, a, Model.header_model(_, Main.name(e), Main.mode(e), d, Main.kind(e)), d, Main.data(e)))
  bounded(e, o, a, lim, q, full, hu, hc, rh, cs, cb, ca, aligned, short, nz,
    Room.data_room(o, d, U32.sub(4294967295, o), {==}, Room.data_ok(o, d, n, False{}, room)))
