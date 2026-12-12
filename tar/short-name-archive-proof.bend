import Base
import ./archive-copy-proof.bend as A
import ./archive-grow-proof.bend as G
import ./archive-bounds-proof.bend as B
import ./archive-window-bridge-proof.bend as Bridge
import ./archive-window-copy-proof.bend as Copy
import ./cursor-source-proof.bend as C
import ./entry-name-native-proof.bend as Entry
import ./header-archive-read-proof.bend as Header
import ./frame-write-proof.bend as F
import ./header-name-layout-proof.bend as Layout
import ./header-short-copy-proof.bend as Short
import ./header-window-bounds-proof.bend as Bound
import ./header-window-span-proof.bend as At
import ./header-window-native-proof.bend as View
import ./header-relocate-proof.bend as Rel
import ./name-accepted-proof.bend as Accepted
import ./name-native-read-proof.bend as Name
import ./tar.bend as Tar
import ./window-proof.bend as W
import ./window-relocate-proof.bend as Window
import ../bits/array-proof.bend as Shape
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/reverse-proof.bend as R
import ../lemmas/array.bend as Tree
import ../bytes/canonical-model.bend as Model
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def whole(+s: String, +n: Nat, width: {String.length(s) == n : Nat}) -> {W.window(0n, n, s) == s : String}:
  %width : {W.window(0n, _, s) == s : String}
  %Packed.append_nil(s) : {W.window(0n, String.length(s), _) == s : String}
  Model.take_append_len(s, SNil{})

def view(+n: Nat, +p: Nat, +source: String, +header: String, +archive: String,
    width: N.le(n, 512n), h: {W.window(0n, n, header) == source : String},
    a: {W.window(p, 512n, archive) == W.window(0n, 512n, header) : String}) ->
    {W.window(p, n, archive) == source : String}:
  +dst = W.window(p, n, archive)
  +src = W.window(0n, n, header)
  +same : {dst == src : String} =
    (%N.add_zero(p) : {W.window(_, n, archive) == src : String};
     W.sub_equal(512n, p, 0n, 0n, n, archive, header, width, a))
  Equal.trans(String, dst, src, source, same, h)

def bytes(+n: U32, +s: Tree.Tree<U32>, +len: U32, +t: Tree.Tree<U32>, +p: U32, +limit: Nat,
    +cs: {G.Canon(n, s) == True{} : Bool}, +ct: {G.Canon(len, t) == True{} : Bool},
    +rs: N.lt(Nat.add(U32.to_nat(n), 3n), limit), +rt: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)),
    +fit: N.le(Nat.add(U32.to_nat(p), U32.to_nat(n)), U32.to_nat(len)),
    wire: {W.window(U32.to_nat(p), U32.to_nat(n), A.content(len, t)) == A.content(n, s) : String}) -> Rel.BytesAt(U32.to_nat(n), s, t, 0, p):
  +k = U32.to_nat(n)
  +q = U32.to_nat(p)
  +ds = Local.depth(Local.words(n))
  +dt = Local.depth(Local.words(len))
  +hs = R.depth_of(n, limit, rs, hu)
  +ht = R.depth_of(len, limit, rt, hu)
  +ss = R.cap_of(n, limit, rs, hu)
  +tt = R.cap_of(len, limit, rt, hu)
  +src = A.content(n, s)
  +dst = A.content(len, t)
  +both = Bridge.bridge(s, n, t, len, 0n, q, k,
    Equal.trans(String, W.window(0n, k, src), src, W.window(q, k, dst), Header.whole(n, s, limit, cs, rs, hu),
      Equal.sym(String, W.window(q, k, dst), src, wire)),
    Bridge.from_content(s, n, 0n, k, limit, G.shape(n, s, cs), rs, hu, N.le_refl(k)),
    Bridge.from_content(t, len, q, k, limit, G.shape(len, t, ct), rt, hu, fit))
  Window.bytes_loop(k, k, 0n, ds, dt, s, t, 0, p,
    Shape.shape_copy(ds, Packed.as_bits(s), G.shape(n, s, cs)), Shape.shape_copy(dt, Packed.as_bits(t), G.shape(len, t, ct)),
    hs, ht, Header.byte_cap(ds, hs), Header.byte_cap(dt, ht),
    (%Equal.sym(Nat, Nat.add(k, 0n), k, N.add_zero(k)) : N.le(_, Nat.mul(L.pow2(ds), 4n)); ss),
    N.le_trans(Nat.add(k, q), U32.to_nat(len), Nat.mul(L.pow2(dt), 4n), (%N.add_comm(q, k) : N.le(_, U32.to_nat(len)); fit), tt),
    N.le_refl(k), both)

def zero_at(+i: U32, +h: Tree.Tree<U32>, +len: U32, +a: Tree.Tree<U32>, +p: U32, +limit: Nat,
    +ch: {G.Canon(512, h) == True{} : Bool}, +ca: {G.Canon(len, a) == True{} : Bool},
    +room: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)),
    +fit: N.le(Nat.add(U32.to_nat(p), 512n), U32.to_nat(len)),
    +inside: N.lt(U32.to_nat(i), 512n), wire: View.ByteView(512n, h, a, p),
    z: {Packed.peek(h, i) == 0 : U32}) -> {Packed.peek(a, U32.add(p, i)) == 0 : U32}:
  +d = Local.depth(Local.words(len))
  +hd = R.depth_of(len, limit, room, hu)
  +cap = Bound.byte_room(p, len, L.pow2(d), 512n, fit, R.cap_of(len, limit, room, hu))
  sh : Shape.shape(7n, Packed.as_bits(h)) =
    (%Equal.sym(Nat, Local.depth(Local.words(512)), 7n, {==}) : Shape.shape(_, Packed.as_bits(h)); G.shape(512, h, ch))
  +e = At.byte(512n, 0, p, i, 7n, d, h, a, sh, G.shape(len, a, ca),
    {==}, hd, Header.byte_cap(7n, {==}), Header.byte_cap(d, hd), {==}, cap, inside, wire)
  Equal.trans(U32, Packed.peek(a, U32.add(p, i)), Packed.peek(h, U32.add(0, i)), 0,
    Equal.sym(U32, Packed.peek(h, U32.add(0, i)), Packed.peek(a, U32.add(p, i)), e),
    (%Equal.sym(U32, U32.add(0, i), i, Packed.zero_add(i, 512n, inside, N.le_trans(512n, Nat.mul(L.pow2(7n), 4n), L.pow2(32n), {==}, Header.byte_cap(7n, {==})))) :
      {Packed.peek(h, _) == 0 : U32}; z))

def stop(f: Nat, +n: U32, +p: U32, +a: Tree.Tree<U32>, +cap: Nat,
    +width: {100n == Nat.add(U32.to_nat(n), f) : Nat}, +hu: N.le(cap, L.pow2(32n)),
    +fit: N.le(Nat.add(512n, U32.to_nat(p)), cap),
    z: (@+strict: N.lt(U32.to_nat(n), 100n) -> {Packed.peek(a, U32.add(p, n)) == 0 : U32})) ->
    Name.Stop(f, a, Packed.advance(U32.to_nat(n), p)):
  match f:
    case 0n: Unit{}
    case 1n+ +k:
      +j = U32.to_nat(n)
      +short : N.lt(j, 100n) = (%Equal.sym(Nat, 100n, Nat.add(j, 1n+k), width) : N.lt(j, _);
        %Equal.sym(Nat, Nat.add(j, 1n+k), 1n+Nat.add(j, k), N.add_succ(j, k)) : N.lt(j, _);
        N.lt_of_le_of_lt(j, Nat.add(j, k), 1n+Nat.add(j, k), N.le_add_right(j, k), N.lt_succ_self(Nat.add(j, k))))
      %Equal.sym(U32, Packed.advance(j, p), U32.add(p, n), At.position(512n, n, p, cap, hu, N.lt_trans(j, 100n, 512n, short, {==}), fit)) :
        {Packed.peek(a, _) == 0 : U32}
      z(short)

def read(+n: U32, +s: Tree.Tree<U32>, +len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +limit: Nat, +f: Nat,
    +cs: {G.Canon(n, s) == True{} : Bool}, +ct: {G.Canon(len, t) == True{} : Bool},
    +rs: N.lt(Nat.add(U32.to_nat(n), 3n), limit), +rt: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)),
    +fit: N.le(Nat.add(U32.to_nat(p), U32.to_nat(n)), U32.to_nat(len)),
    +wire: {W.window(U32.to_nat(p), U32.to_nat(n), A.content(len, t)) == A.content(n, s) : String},
    width: {100n == Nat.add(U32.to_nat(n), f) : Nat}, nz: Accepted.Nonzero(U32.to_nat(n), s, 0),
    stop: Name.Stop(f, t, Packed.advance(U32.to_nat(n), p)), prefix: {Packed.peek(t, U32.add(p, 345)) == 0 : U32},
    before: {U32.sub(U32.add(p, 512), 512) == p : U32}) ->
    {Tar.entry.name(C.cursor(len, t, U32.add(p, 512), lo, hi), None{}) ==
      (C.cursor(len, t, U32.add(p, 512), lo, hi), Bytes.Bytes{n, Tree.reify(U32, s)}) : Bytes.Cursor & Bytes.Bytes}:
  +k = U32.to_nat(n)
  +small = N.lt_of_le_of_lt(k, Nat.add(k, 3n), limit, N.le_add_right(k, 3n), rs)
  +end : N.lt(Nat.add(k, U32.to_nat(0)), limit) = (%Equal.sym(Nat, Nat.add(k, 0n), k, N.add_zero(k)) : N.lt(_, limit); small)
  +ptr = Packed.advance(k, 0)
  +count = L.u32_to_nat_inj(ptr, n, Equal.trans(Nat, U32.to_nat(ptr), Nat.add(k, U32.to_nat(0)), k,
    Packed.advance_nat(k, 0, limit, hu, end), N.add_zero(k)))
  Entry.short(len, t, p, lo, hi, n, s, before,
    Name.main(n, s, t, p, f, width, count, nz, bytes(n, s, len, t, p, limit, cs, ct, rs, rt, hu, fit, wire), stop, prefix),
    Copy.copy(len, t, p, n, s, ct, cs, limit, rt, rs, hu, fit, wire))

def subtract_header(+p: U32, +len: U32, fit: N.le(Nat.add(U32.to_nat(p), 512n), U32.to_nat(len))) ->
    {U32.sub(U32.add(p, 512), 512) == p : U32}:
  +q = U32.add(p, 512)
  +x = U32.to_nat(p)
  +e = B.exact(p, 512, len, fit)
  +ge : N.le(512n, U32.to_nat(q)) = (%Equal.sym(Nat, U32.to_nat(q), Nat.add(x, 512n), e) : N.le(512n, _); N.le_add_left(512n, x))
  L.u32_to_nat_inj(U32.sub(q, 512), p,
    (%Equal.sym(Nat, U32.to_nat(U32.sub(q, 512)), Nat.sub(U32.to_nat(q), 512n), L.u32_sub_nat(q, 512, ge)) : {_ == x : Nat};
     %Equal.sym(Nat, U32.to_nat(q), Nat.add(x, 512n), e) : {Nat.sub(_, 512n) == x : Nat};
     N.add_sub_cancel(x, 512n)))

def emitted(+n: U32, +s: Tree.Tree<U32>, +mode: U32, +sz: U32, +kind: U32,
    +len: U32, +a: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +limit: Nat,
    +cs: {G.Canon(n, s) == True{} : Bool}, +ca: {G.Canon(len, a) == True{} : Bool},
    +ch: {G.Canon(512, F.header_model(n, s, mode, sz, kind)) == True{} : Bool},
    +rs: N.lt(Nat.add(U32.to_nat(n), 3n), limit), +ra: N.lt(Nat.add(U32.to_nat(len), 3n), limit),
    +rh: N.lt(Nat.add(U32.to_nat(512), 3n), limit), +hu: N.le(limit, L.pow2(32n)),
    +fit: N.le(Nat.add(U32.to_nat(p), 512n), U32.to_nat(len)), +short: N.le(U32.to_nat(n), 100n),
    +layout: Layout.Copied(n, s, Packed.alloc(512)), nz: Accepted.Nonzero(U32.to_nat(n), s, 0),
    +frame: {W.window(U32.to_nat(p), 512n, A.content(len, a)) == A.content(512, F.header_model(n, s, mode, sz, kind)) : String}) ->
    {Tar.entry.name(C.cursor(len, a, U32.add(p, 512), lo, hi), None{}) ==
      (C.cursor(len, a, U32.add(p, 512), lo, hi), Bytes.Bytes{n, Tree.reify(U32, s)}) : Bytes.Cursor & Bytes.Bytes}:
  +h = F.header_model(n, s, mode, sz, kind)
  +j = U32.to_nat(n)
  +q = U32.to_nat(p)
  +f = Nat.sub(100n, j)
  +width = Equal.sym(Nat, Nat.add(j, f), 100n, N.add_sub_of_le(j, 100n, short))
  +inside = N.le_trans(j, 100n, 512n, short, {==})
  +cap = Nat.mul(L.pow2(Local.depth(Local.words(len))), 4n)
  +hd = R.depth_of(len, limit, ra, hu)
  +bound = Bound.byte_room(p, len, L.pow2(Local.depth(Local.words(len))), 512n, fit, R.cap_of(len, limit, ra, hu))
  +small = N.le_trans(512n, Nat.mul(L.pow2(7n), 4n), L.pow2(32n), {==}, Header.byte_cap(7n, {==}))
  +count = Layout.copied_size(n, n, s, limit, cs, rs, hu, N.le_refl(j))
  +raw = Header.raw_view(512n, len, h, a, p, limit, {==}, rh, ra, hu, ch, ca, fit, frame)
  +local = Short.name_content(n, s, h, limit, cs, ch, rs, rh, hu, inside,
    Short.name_field(n, s, mode, sz, kind, 512n, small, {==}, {==}, short, Short.copied(n, s, limit, cs, rs, hu, short, layout)))
  +head_text = A.content(512, h)
  +complete = whole(head_text, 512n,
    Equal.trans(Nat, String.length(head_text), U32.to_nat(512), 512n, G.content_len(512, h, ch, limit, rh, hu), {==}))
  +wire = view(j, q, A.content(n, s), A.content(512, h), A.content(len, a), inside, local,
    Equal.trans(String, W.window(q, 512n, A.content(len, a)), A.content(512, h), W.window(0n, 512n, A.content(512, h)), frame,
      Equal.sym(String, W.window(0n, 512n, head_text), head_text, complete)))
  read(n, s, len, a, p, lo, hi, limit, f, cs, ca, rs, ra, hu,
    N.le_trans(Nat.add(q, j), Nat.add(q, 512n), U32.to_nat(len), N.add_le_add_left(j, 512n, q, inside), fit), wire, width, nz,
    stop(f, n, p, a, cap, width, Header.byte_cap(Local.depth(Local.words(len)), hd), bound,
      strict => zero_at(n, h, len, a, p, limit, ch, ca, ra, hu, fit, N.lt_trans(j, 100n, 512n, strict, {==}), raw,
        Short.zero_field(True{}, n, s, n, mode, sz, kind, 512n, small, {==}, {==},
          N.lt_of_le_of_lt(1n+j, 100n, 512n, N.succ_le_of_lt(j, 100n, strict), {==}), N.succ_le_of_lt(j, 100n, strict), layout, count, N.le_refl(j)))),
    zero_at(345, h, len, a, p, limit, ch, ca, ra, hu, fit, {==}, raw, Short.zero_field(False{}, n, s, 345, mode, sz, kind, 512n, small, {==}, {==},
      {==}, {==}, layout, count, N.le_trans(j, 100n, 345n, short, {==}))), subtract_header(p, len, fit))
