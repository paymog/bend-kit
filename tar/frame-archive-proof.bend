import Base
import ./archive-copy-proof.bend as A
import ./archive-grow-proof.bend as G
import ./cursor-source-proof.bend as C
import ./frame-native-read-proof.bend as F
import ./header-archive-read-proof.bend as Read
import ./header-emitted-proof.bend as E
import ./frame-final-proof.bend as Final
import ./frame-geometry-proof.bend as Geo
import ./frame-ready-proof.bend as Ready
import ./archive-frame-prefix-proof.bend as Prefix
import ./header-proof.bend as H
import ./header-roundtrip-proof.bend as R
import ./tar.bend as Tar
import ./window-proof.bend as W
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def header(+len: U32, +t: Tree.Tree<U32>, +p: U32, +h: Tree.Tree<U32>, +ck: U32, +sz: U32, +kind: U32, +lim: Nat,
    +ct: {G.Canon(len, t) == True{} : Bool}, +ch: {G.Canon(512, h) == True{} : Bool},
    +rt: N.lt(Nat.add(U32.to_nat(len), 3n), lim), +rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +fit: N.le(Nat.add(U32.to_nat(p), 512n), U32.to_nat(len)), align: {U32.to_nat(p) == Nat.mul(U32.to_nat(U32.shrn(p, 2n)), 4n) : Nat},
    wire: {W.window(U32.to_nat(p), 512n, A.content(len, t)) == A.content(512, h) : String}, ev: E.Evidence(128n, h, ck, sz, kind)) ->
    R.HeaderRead(len, t, H.sum(128n, h, 0, 0), sz, kind, Tar.hdr.read(Bytes.Bytes{len, Tree.reify(U32, t)}, p)):
  Read.evidence(128n, 512n, len, h, t, p, ck, sz, kind, lim, {==}, {==}, {==}, rh, rt, hu, ch, ct, {==}, align, {==}, fit,
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, wire, ev)

def step(+len: U32, +t: Tree.Tree<U32>, +p: U32, +h: Tree.Tree<U32>, +ck: U32, +sz: U32, +kind: U32, +lim: Nat,
    +ct: {G.Canon(len, t) == True{} : Bool}, +ch: {G.Canon(512, h) == True{} : Bool},
    +rt: N.lt(Nat.add(U32.to_nat(len), 3n), lim), +rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +head: N.le(Nat.add(U32.to_nat(p), 512n), U32.to_nat(len)), align: {U32.to_nat(p) == Nat.mul(U32.to_nat(U32.shrn(p, 2n)), 4n) : Nat},
    cap: N.le(Nat.add(U32.to_nat(U32.add(p, 512)), U32.to_nat(Tar.pad(sz))), U32.to_nat(len)),
    size: {U32.is_le(sz, Tar.pad(sz)) == True{} : Bool},
    wire: {W.window(U32.to_nat(p), 512n, A.content(len, t)) == A.content(512, h) : String}, ev: E.Evidence(128n, h, ck, sz, kind),
    -path: Maybe<&1, Bytes.Bytes>, -acc: List<&1, Tar.Entry>, +after: U32, -st: Tar.St,
    body: {Tar.step.type(kind, C.cursor(len, t, U32.add(p, 512), U32.add(p, 512), U32.add(U32.add(p, 512), sz)), sz, Tar.Pax{path, None{}}, acc) ==
      (C.cursor(len, t, after, U32.add(p, 512), U32.add(U32.add(p, 512), sz)), st) : Bytes.Cursor & Tar.St}) ->
    {Tar.step(C.cursor(len, t, p, 0, len), Tar.Pax{path, None{}}, acc) ==
      (C.cursor(len, t, U32.add(U32.add(p, 512), Tar.pad(sz)), 0, len), st) : Bytes.Cursor & Tar.St}:
  (checksum, +nz, a, b, c) = ev
  F.step(len, t, p, H.sum(128n, h, 0, 0), sz, kind, path, acc, after, st, head, cap, size, nz,
    header(len, t, p, h, ck, sz, kind, lim, ct, ch, rt, rh, hu, head, align, wire, (checksum, nz, a, b, c)), body)

def retained_bounds(+o: U32, +p: U32, +sz: U32, +n: U32, +len: U32, +t: Tree.Tree<U32>, +h: Tree.Tree<U32>, +b: Tree.Tree<U32>,
    head: {U32.to_nat(p) == Nat.add(U32.to_nat(o), 512n) : Nat},
    end: {U32.to_nat(n) == Nat.add(U32.to_nat(p), U32.to_nat(Tar.pad(sz))) : Nat},
    data: N.le(Nat.add(U32.to_nat(p), U32.to_nat(sz)), U32.to_nat(n)),
    got: N.le(U32.to_nat(n), U32.to_nat(len)) &
      {W.window(U32.to_nat(o), 512n, A.content(len, t)) == A.content(512, h) : String} &
      {W.window(U32.to_nat(p), U32.to_nat(sz), A.content(len, t)) == A.content(sz, b) : String}) ->
    (N.le(Nat.add(U32.to_nat(o), 512n), U32.to_nat(len)) &
      N.le(Nat.add(U32.to_nat(p), U32.to_nat(sz)), U32.to_nat(len)) &
      N.le(Nat.add(U32.to_nat(p), U32.to_nat(Tar.pad(sz))), U32.to_nat(len))) &
    {W.window(U32.to_nat(o), 512n, A.content(len, t)) == A.content(512, h) : String} &
    {W.window(U32.to_nat(p), U32.to_nat(sz), A.content(len, t)) == A.content(sz, b) : String}:
  (enough, hw, bw) = got
  (Final.byte_bounds(U32.to_nat(o), U32.to_nat(p), U32.to_nat(sz), U32.to_nat(Tar.pad(sz)), U32.to_nat(n), U32.to_nat(len), head, end, data, enough), hw, bw)

def retained(+o: U32, +sz: U32, +n: U32, +mid: Tree.Tree<U32>, +len: U32, +t: Tree.Tree<U32>,
    +h: Tree.Tree<U32>, +b: Tree.Tree<U32>, +lim: Nat,
    +cm: {G.Canon(n, mid) == True{} : Bool}, +ct: {G.Canon(len, t) == True{} : Bool},
    +rm: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +rt: N.lt(Nat.add(U32.to_nat(len), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +head: {U32.to_nat(U32.add(o, 512)) == Nat.add(U32.to_nat(o), 512n) : Nat},
    +end: {U32.to_nat(n) == Nat.add(U32.to_nat(U32.add(o, 512)), U32.to_nat(Tar.pad(sz))) : Nat},
    +data: N.le(Nat.add(U32.to_nat(U32.add(o, 512)), U32.to_nat(sz)), U32.to_nat(n)),
    wh: {W.window(U32.to_nat(o), 512n, A.content(n, mid)) == A.content(512, h) : String},
    wb: {W.window(U32.to_nat(U32.add(o, 512)), U32.to_nat(sz), A.content(n, mid)) == A.content(sz, b) : String},
    pre: Prefix.Prefix(A.content(n, mid), A.content(len, t))) ->
    (N.le(Nat.add(U32.to_nat(o), 512n), U32.to_nat(len)) &
      N.le(Nat.add(U32.to_nat(U32.add(o, 512)), U32.to_nat(sz)), U32.to_nat(len)) &
      N.le(Nat.add(U32.to_nat(U32.add(o, 512)), U32.to_nat(Tar.pad(sz))), U32.to_nat(len))) &
    {W.window(U32.to_nat(o), 512n, A.content(len, t)) == A.content(512, h) : String} &
    {W.window(U32.to_nat(U32.add(o, 512)), U32.to_nat(sz), A.content(len, t)) == A.content(sz, b) : String}:
  +p = U32.add(o, 512)
  +pn = U32.to_nat(p)
  +nn = U32.to_nat(n)
  +pd = U32.to_nat(Tar.pad(sz))
  +first : N.le(Nat.add(U32.to_nat(o), 512n), nn) =
    (%head : N.le(_, nn); %Equal.sym(Nat, nn, Nat.add(pn, pd), end) : N.le(pn, _); N.le_add_right(pn, pd))
  retained_bounds(o, p, sz, n, len, t, h, b, head, end, data,
    Final.retained(o, p, sz, n, len, t, mid, h, b, lim, cm, ct, rm, rt, hu, first, data, wh, wb, pre))

def prepared(+o: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +q: Nat, +r: Nat, +cap: U32, +lim: Nat,
    +ca: {G.Canon(o, a) == True{} : Bool}, +ch: {G.Canon(512, h) == True{} : Bool}, +cb: {G.Canon(d, b) == True{} : Bool},
    +aligned: {U32.to_nat(o) == Nat.mul(q, 512n) : Nat},
    +reserve: N.le(511n, r), +hu: N.le(lim, L.pow2(32n)), +hc: N.lt(U32.to_nat(cap), lim),
    +sz: N.le(U32.to_nat(d), U32.to_nat(Tar.pad(d))),
    fit: N.le(Nat.add(U32.to_nat(o), Nat.add(Nat.add(U32.to_nat(512), r), U32.to_nat(Tar.pad(d)))), U32.to_nat(cap))) ->
    Ready.Ready(o, d, a, h, b, r, cap, lim, 511n):
  Ready.finished(o, d, a, h, b, q, 511n, r, cap, lim, {==}, {==}, {==}, aligned, reserve,
    N.le_trans(3n, 511n, r, {==}, reserve), hu, hc, sz, ca, ch, cb,
    Geo.frame(o, 512, d, r, cap, 511n, q, {==}, {==}, {==}, aligned, reserve, sz, fit))
