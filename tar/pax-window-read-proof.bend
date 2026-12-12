import Base
import ./archive-copy-proof.bend as A
import ./archive-window-copy-proof.bend as Slice
import ./archive-grow-proof.bend as G
import ./archive-window-bridge-proof.bend as Bridge
import ./header-archive-read-proof.bend as Header
import ./header-proof.bend as H
import ./pax-copy-window-proof.bend as Copy
import ./read-span-relocate-proof.bend as Span
import ./window-proof.bend as W
import ./window-relocate-proof.bend as Move
import ../bits/array-proof.bend as Shape
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/canonical-model.bend as M
import ../bytes/copy-model.bend as Model
import ../bytes/reverse-proof.bend as R
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def observed(+xs: List<&2, U32>, +i: Nat, +m: U32, +b: Tree.Tree<U32>, +len: U32, +a: Tree.Tree<U32>, +p: U32, +lim: Nat,
    +cb: {G.Canon(m, b) == True{} : Bool}, +ca: {G.Canon(len, a) == True{} : Bool},
    +rb: N.lt(Nat.add(U32.to_nat(m), 3n), lim), +ra: N.lt(Nat.add(U32.to_nat(len), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +fit: N.le(Nat.add(U32.to_nat(p), U32.to_nat(m)), U32.to_nat(len)),
    local: H.ReadSpan(xs, b, Packed.advance(i, 0)), width: N.le(Nat.add(i, H.span.len(xs)), U32.to_nat(m)),
    wire: {W.window(U32.to_nat(p), U32.to_nat(m), A.content(len, a)) == A.content(m, b) : String}) ->
    H.ReadSpan(xs, a, Packed.advance(i, p)):
  +k = U32.to_nat(m)
  +q = U32.to_nat(p)
  +db = Local.depth(Local.words(m))
  +da = Local.depth(Local.words(len))
  +hb = R.depth_of(m, lim, rb, hu)
  +ha = R.depth_of(len, lim, ra, hu)
  +max_b = Nat.mul(L.pow2(db), 4n)
  +max_a = Nat.mul(L.pow2(da), 4n)
  +src = A.content(m, b)
  +dst = A.content(len, a)
  +src_raw = R.cap_of(m, lim, rb, hu)
  +dst_raw = R.cap_of(len, lim, ra, hu)
  +raw = Bridge.bridge(b, m, a, len, 0n, q, k,
    Equal.trans(String, W.window(0n, k, src), src, W.window(q, k, dst), Header.whole(m, b, lim, cb, rb, hu),
      Equal.sym(String, W.window(q, k, dst), src, wire)),
    Bridge.from_content(b, m, 0n, k, lim, G.shape(m, b, cb), rb, hu, N.le_refl(k)),
    Bridge.from_content(a, len, q, k, lim, G.shape(len, a, ca), ra, hu, fit))
  Span.relocate(xs, b, a, Packed.advance(i, 0), Packed.advance(i, p), local,
    Move.bytes_loop(H.span.len(xs), k, i, db, da, b, a, 0, p,
      Shape.shape_copy(db, Packed.as_bits(b), G.shape(m, b, cb)), Shape.shape_copy(da, Packed.as_bits(a), G.shape(len, a, ca)),
      hb, ha, Header.byte_cap(db, hb), Header.byte_cap(da, ha),
      (%Equal.sym(Nat, Nat.add(k, 0n), k, N.add_zero(k)) : N.le(_, max_b); src_raw),
      N.le_trans(Nat.add(k, q), U32.to_nat(len), max_a, (%N.add_comm(q, k) : N.le(_, U32.to_nat(len)); fit), dst_raw), width, raw))

def prefix(+xs: List<&2, U32>, +i: Nat, +k: Nat, +len: U32, +shell: Tree.Tree<U32>, +record: Tree.Tree<U32>,
    +path: String, +lim: Nat, +cs: {G.Canon(len, shell) == True{} : Bool}, +cr: {G.Canon(len, record) == True{} : Bool},
    +rl: N.lt(Nat.add(U32.to_nat(len), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +at: N.le(k, U32.to_nat(len)), width: N.le(Nat.add(i, H.span.len(xs)), k),
    local: H.ReadSpan(xs, shell, Packed.advance(i, 0)),
    write: {M.bytes_of(record) == Model.over(M.bytes_of(shell), k, path) : String}) ->
    H.ReadSpan(xs, record, Packed.advance(i, 0)):
  +d = Local.depth(Local.words(len))
  +h = R.depth_of(len, lim, rl, hu)
  +c = Nat.mul(L.pow2(d), 4n)
  +s = M.bytes_of(shell)
  +r = M.bytes_of(record)
  +room = N.le_trans(k, U32.to_nat(len), c, at, R.cap_of(len, lim, rl, hu))
  +fit : N.le(Nat.add(k, 0n), c) = (%Equal.sym(Nat, Nat.add(k, 0n), k, N.add_zero(k)) : N.le(_, c); room)
  +front : N.le(k, String.length(s)) =
    (%Equal.sym(Nat, String.length(s), c, M.len_bytes(d, shell, G.shape(len, shell, cs))) : N.le(k, _); room)
  +wire = Copy.prefix(s, r, k, path, k, front, N.le_refl(k), write)
  Span.relocate(xs, shell, record, Packed.advance(i, 0), Packed.advance(i, 0), local,
    Move.bytes_loop(H.span.len(xs), k, i, d, d, shell, record, 0, 0,
      Shape.shape_copy(d, Packed.as_bits(shell), G.shape(len, shell, cs)), Shape.shape_copy(d, Packed.as_bits(record), G.shape(len, record, cr)),
      h, h, Header.byte_cap(d, h), Header.byte_cap(d, h), fit, fit, width,
      Equal.sym(String, W.window(0n, k, r), W.window(0n, k, s), wire)))

def path_wire(+src: String, +record: String, +archive: String, +p: Nat, +k: Nat, +j: Nat, +m: Nat, +n: Nat,
    +place: {j == Nat.add(p, k) : Nat}, fit: N.le(Nat.add(k, n), m),
    whole: {W.window(p, m, archive) == W.window(0n, m, record) : String},
    path: {W.window(k, n, record) == src : String}) ->
    {W.window(j, n, archive) == src : String}:
  %Equal.sym(Nat, j, Nat.add(p, k), place) : {W.window(_, n, archive) == src : String}
  Equal.trans(String, W.window(Nat.add(p, k), n, archive), W.window(k, n, record), src,
    W.sub_equal(m, p, 0n, k, n, archive, record, fit, whole), path)

def path_slice(+nl: U32, +name: Tree.Tree<U32>, +m: U32, +record: Tree.Tree<U32>, +shell: Tree.Tree<U32>, +len: U32, +a: Tree.Tree<U32>,
    +p: U32, +i: U32, +j: U32, +lim: Nat, +place: {U32.to_nat(j) == Nat.add(U32.to_nat(p), U32.to_nat(i)) : Nat},
    +cn: {G.Canon(nl, name) == True{} : Bool}, +cr: {G.Canon(m, record) == True{} : Bool},
    +ca: {G.Canon(len, a) == True{} : Bool}, +cs: {G.Canon(m, shell) == True{} : Bool},
    +rn: N.lt(Nat.add(U32.to_nat(nl), 3n), lim), +rr: N.lt(Nat.add(U32.to_nat(m), 3n), lim),
    +ra: N.lt(Nat.add(U32.to_nat(len), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +fit: N.le(Nat.add(U32.to_nat(i), U32.to_nat(nl)), U32.to_nat(m)),
    +room: N.le(Nat.add(U32.to_nat(p), U32.to_nat(m)), U32.to_nat(len)),
    wire: {W.window(U32.to_nat(p), U32.to_nat(m), A.content(len, a)) == A.content(m, record) : String},
    written: {M.bytes_of(record) == Model.over(M.bytes_of(shell), U32.to_nat(i), A.content(nl, name)) : String}) ->
    {Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, a)}, j, nl) == (Bytes.Bytes{len, Tree.reify(U32, a)}, Bytes.Bytes{nl, Tree.reify(U32, name)}) : Bytes.Bytes & Bytes.Bytes}:
  +pn = U32.to_nat(p)
  +k = U32.to_nat(i)
  +jn = U32.to_nat(j)
  +rn_n = U32.to_nat(m)
  +n = U32.to_nat(nl)
  +dn = Local.depth(Local.words(m))
  +src = A.content(nl, name)
  +rec = A.content(m, record)
  +arc = A.content(len, a)
  +base = M.bytes_of(shell)
  +cap = Nat.mul(L.pow2(dn), 4n)
  +have : N.le(k, String.length(base)) =
    (%Equal.sym(Nat, String.length(base), cap, M.len_bytes(dn, shell, G.shape(m, shell, cs))) : N.le(k, _);
     N.le_trans(k, rn_n, cap, N.le_trans(k, Nat.add(k, n), rn_n, N.le_add_right(k, n), fit), R.cap_of(m, lim, rr, hu)))
  +cover : N.le(Nat.add(jn, n), U32.to_nat(len)) =
    (%Equal.sym(Nat, jn, Nat.add(pn, k), place) : N.le(Nat.add(_, n), U32.to_nat(len));
     %Equal.sym(Nat, Nat.add(Nat.add(pn, k), n), Nat.add(pn, Nat.add(k, n)), N.add_assoc(pn, k, n)) : N.le(_, U32.to_nat(len));
     N.le_trans(Nat.add(pn, Nat.add(k, n)), Nat.add(pn, rn_n), U32.to_nat(len), N.add_le_add_left(Nat.add(k, n), rn_n, pn, fit), room))
  Slice.slice(len, a, j, nl, name, ca, cn, lim, ra, rn, hu, cover,
    path_wire(src, rec, arc, pn, k, jn, rn_n, n, place, fit,
      Equal.trans(String, W.window(pn, rn_n, arc), rec, W.window(0n, rn_n, rec), wire,
        Equal.sym(String, W.window(0n, rn_n, rec), rec, Header.whole(m, record, lim, cr, rr, hu))),
      Equal.trans(String, W.window(k, n, rec), W.window(k, n, M.bytes_of(record)), src,
        Bridge.from_content(record, m, k, n, lim, G.shape(m, record, cr), rr, hu, fit),
        Copy.path(base, M.bytes_of(record), k, src, n, have, G.content_len(nl, name, cn, lim, rn, hu), written))))

def newline(+i: U32, +end: U32, +len: U32, +shell: Tree.Tree<U32>, +record: Tree.Tree<U32>, +path: String, +lim: Nat,
    +cs: {G.Canon(len, shell) == True{} : Bool}, +cr: {G.Canon(len, record) == True{} : Bool},
    +rl: N.lt(Nat.add(U32.to_nat(len), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +placed: {U32.to_nat(end) == Nat.add(U32.to_nat(i), String.length(path)) : Nat},
    +inside: N.lt(U32.to_nat(end), U32.to_nat(len)),
    +written: {M.bytes_of(record) == Model.over(M.bytes_of(shell), U32.to_nat(i), path) : String},
    line: {Packed.peek(shell, end) == 10 : U32}) -> {Packed.peek(record, end) == 10 : U32}:
  +d = Local.depth(Local.words(len))
  +cap = Nat.mul(L.pow2(d), 4n)
  +size = U32.to_nat(len)
  +x = U32.to_nat(i)
  +y = U32.to_nat(end)
  +b = M.bytes_of(shell)
  +r = M.bytes_of(record)
  +h = R.depth_of(len, lim, rl, hu)
  +rn = R.cap_of(len, lim, rl, hu)
  +start : N.le(x, y) = (%Equal.sym(Nat, y, Nat.add(x, String.length(path)), placed) : N.le(x, _); N.le_add_right(x, String.length(path)))
  +last = N.lt_of_lt_of_le(y, size, cap, inside, rn)
  +offset : N.le(x, String.length(b)) =
    (%Equal.sym(Nat, String.length(b), cap, M.len_bytes(d, shell, G.shape(len, shell, cs))) : N.le(x, _);
     N.le_of_lt(x, cap, N.lt_of_le_of_lt(x, y, cap, start, last)))
  Equal.trans(U32, Packed.peek(record, end), Packed.peek(shell, end), 10,
    W.byte_equal(d, d, record, shell, end, end, M.triple(d, record, G.shape(len, record, cr)), M.triple(d, shell, G.shape(len, shell, cs)),
      h, h, last, last, Copy.after_path(b, r, x, path, y, 1n, offset, placed, written)), line)
