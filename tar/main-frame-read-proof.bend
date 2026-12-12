import Base
import ./archive-copy-proof.bend as A
import ./archive-entries-proof.bend as Entry
import ./archive-grow-proof.bend as G
import ./cursor-source-proof.bend as C
import ./entry-readback-proof.bend as Body
import ./frame-archive-proof.bend as Frame
import ./header-emitted-proof.bend as E
import ./tar.bend as Tar
import ./window-proof.bend as W
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def name_at(+len: U32, +t: Tree.Tree<U32>, +p: U32, +hi: U32, +nl: U32, +s: Tree.Tree<U32>, -path: Maybe<&1, Bytes.Bytes>) -> Type:
  {Tar.entry.name(C.cursor(len, t, U32.add(p, 512), U32.add(p, 512), hi), path) ==
    (C.cursor(len, t, U32.add(p, 512), U32.add(p, 512), hi), Entry.bytes(nl, s)) : Bytes.Cursor & Bytes.Bytes}

def file(+len: U32, +t: Tree.Tree<U32>, +p: U32, +end: U32, +h: Tree.Tree<U32>, +ck: U32, +nl: U32, +s: Tree.Tree<U32>,
    +dl: U32, +data: Tree.Tree<U32>, +lim: Nat, +acc: List<&2, Entry.Entry>, path: Maybe<&1, Bytes.Bytes>,
    +ct: {G.Canon(len, t) == True{} : Bool}, +ch: {G.Canon(512, h) == True{} : Bool}, cd: {G.Canon(dl, data) == True{} : Bool},
    +rt: N.lt(Nat.add(U32.to_nat(len), 3n), lim), rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim), rd: N.lt(Nat.add(U32.to_nat(dl), 3n), lim),
    +hu: N.le(lim, L.pow2(32n)), head: N.le(Nat.add(U32.to_nat(p), 512n), U32.to_nat(len)),
    body_room: N.le(Nat.add(U32.to_nat(U32.add(p, 512)), U32.to_nat(dl)), U32.to_nat(len)),
    pad: N.le(Nat.add(U32.to_nat(U32.add(p, 512)), U32.to_nat(Tar.pad(dl))), U32.to_nat(len)), sz: {U32.is_le(dl, Tar.pad(dl)) == True{} : Bool},
    align: {U32.to_nat(p) == Nat.mul(U32.to_nat(U32.shrn(p, 2n)), 4n) : Nat}, finish: {end == U32.add(U32.add(p, 512), Tar.pad(dl)) : U32},
    wh: {W.window(U32.to_nat(p), 512n, A.content(len, t)) == A.content(512, h) : String},
    wb: {W.window(U32.to_nat(U32.add(p, 512)), U32.to_nat(dl), A.content(len, t)) == A.content(dl, data) : String},
    ev: E.Evidence(128n, h, ck, dl, 48), named: name_at(len, t, p, U32.add(U32.add(p, 512), dl), nl, s, path)) ->
    {Tar.step(C.cursor(len, t, p, 0, len), Tar.Pax{path, None{}}, Entry.entries(acc)) ==
      (C.cursor(len, t, end, 0, len), Tar.SHead{Tar.Pax{None{}, None{}}, Entry.entries(Entry.File{nl, s, dl, data} <> acc)}) : Bytes.Cursor & Tar.St}:
  +q = U32.add(p, 512)
  -st = {Tar.SHead{Tar.Pax{None{}, None{}}, Entry.entries(Entry.File{nl, s, dl, data} <> acc)} : Tar.St}
  %Equal.sym(U32, end, U32.add(q, Tar.pad(dl)), finish) : {Tar.step(C.cursor(len, t, p, 0, len), Tar.Pax{path, None{}}, Entry.entries(acc)) ==
    (C.cursor(len, t, _, 0, len), st) : Bytes.Cursor & Tar.St}
  Frame.step(len, t, p, h, ck, dl, 48, lim, ct, ch, rt, rh, hu, head, align, pad, sz, wh, ev, path, Entry.entries(acc), q, st,
    Body.file_window(len, t, q, dl, data, lim, path, Entry.bytes(nl, s), Entry.entries(acc), ct, cd, rt, rd, hu, body_room, wb, named))

def dir(+len: U32, +t: Tree.Tree<U32>, +p: U32, +end: U32, +h: Tree.Tree<U32>, +ck: U32, +nl: U32, +s: Tree.Tree<U32>,
    +lim: Nat, +acc: List<&2, Entry.Entry>, path: Maybe<&1, Bytes.Bytes>,
    +ct: {G.Canon(len, t) == True{} : Bool}, +ch: {G.Canon(512, h) == True{} : Bool},
    +rt: N.lt(Nat.add(U32.to_nat(len), 3n), lim), rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim),
    hu: N.le(lim, L.pow2(32n)), head: N.le(Nat.add(U32.to_nat(p), 512n), U32.to_nat(len)),
    pad: N.le(Nat.add(U32.to_nat(U32.add(p, 512)), U32.to_nat(Tar.pad(0))), U32.to_nat(len)),
    align: {U32.to_nat(p) == Nat.mul(U32.to_nat(U32.shrn(p, 2n)), 4n) : Nat}, finish: {end == U32.add(U32.add(p, 512), Tar.pad(0)) : U32},
    wh: {W.window(U32.to_nat(p), 512n, A.content(len, t)) == A.content(512, h) : String},
    ev: E.Evidence(128n, h, ck, 0, 53), named: name_at(len, t, p, U32.add(U32.add(p, 512), 0), nl, s, path)) ->
    {Tar.step(C.cursor(len, t, p, 0, len), Tar.Pax{path, None{}}, Entry.entries(acc)) ==
      (C.cursor(len, t, end, 0, len), Tar.SHead{Tar.Pax{None{}, None{}}, Entry.entries(Entry.Dir{nl, s} <> acc)}) : Bytes.Cursor & Tar.St}:
  +q = U32.add(p, 512)
  -st = {Tar.SHead{Tar.Pax{None{}, None{}}, Entry.entries(Entry.Dir{nl, s} <> acc)} : Tar.St}
  %Equal.sym(U32, end, U32.add(q, Tar.pad(0)), finish) : {Tar.step(C.cursor(len, t, p, 0, len), Tar.Pax{path, None{}}, Entry.entries(acc)) ==
    (C.cursor(len, t, _, 0, len), st) : Bytes.Cursor & Tar.St}
  Frame.step(len, t, p, h, ck, 0, 53, lim, ct, ch, rt, rh, hu, head, align, pad, {==}, wh, ev, path, Entry.entries(acc), q, st,
    Body.directory(len, t, q, q, U32.add(q, 0), path, Entry.bytes(nl, s), Entry.entries(acc), named))

def extension(+len: U32, +t: Tree.Tree<U32>, +p: U32, +end: U32, +h: Tree.Tree<U32>, +ck: U32, +nl: U32, +s: Tree.Tree<U32>,
    +v: U32, +lim: Nat, +acc: List<&2, Entry.Entry>,
    +ct: {G.Canon(len, t) == True{} : Bool}, +ch: {G.Canon(512, h) == True{} : Bool},
    rt: N.lt(Nat.add(U32.to_nat(len), 3n), lim), rh: N.lt(Nat.add(U32.to_nat(512), 3n), lim),
    hu: N.le(lim, L.pow2(32n)), head: N.le(Nat.add(U32.to_nat(p), 512n), U32.to_nat(len)),
    pad: N.le(Nat.add(U32.to_nat(U32.add(p, 512)), U32.to_nat(Tar.pad(v))), U32.to_nat(len)), sz: {U32.is_le(v, Tar.pad(v)) == True{} : Bool},
    align: {U32.to_nat(p) == Nat.mul(U32.to_nat(U32.shrn(p, 2n)), 4n) : Nat}, finish: {end == U32.add(U32.add(p, 512), Tar.pad(v)) : U32},
    wh: {W.window(U32.to_nat(p), 512n, A.content(len, t)) == A.content(512, h) : String},
    ev: E.Evidence(128n, h, ck, v, 120),
    parsed: {Tar.pr.parse(C.cursor(len, t, U32.add(p, 512), U32.add(p, 512), U32.add(U32.add(p, 512), v)), Tar.Pax{None{}, None{}}) ==
      (C.cursor(len, t, U32.add(U32.add(p, 512), v), U32.add(p, 512), U32.add(U32.add(p, 512), v)), Some{Tar.Pax{Some{Entry.bytes(nl, s)}, None{}}}) : Bytes.Cursor & Maybe<&1, Tar.Pax>}) ->
    {Tar.step(C.cursor(len, t, p, 0, len), Tar.Pax{None{}, None{}}, Entry.entries(acc)) ==
      (C.cursor(len, t, end, 0, len), Tar.SHead{Tar.Pax{Some{Entry.bytes(nl, s)}, None{}}, Entry.entries(acc)}) : Bytes.Cursor & Tar.St}:
  +q = U32.add(p, 512)
  +hi = U32.add(q, v)
  -st = {Tar.SHead{Tar.Pax{Some{Entry.bytes(nl, s)}, None{}}, Entry.entries(acc)} : Tar.St}
  %Equal.sym(U32, end, U32.add(q, Tar.pad(v)), finish) : {Tar.step(C.cursor(len, t, p, 0, len), Tar.Pax{None{}, None{}}, Entry.entries(acc)) ==
    (C.cursor(len, t, _, 0, len), st) : Bytes.Cursor & Tar.St}
  Frame.step(len, t, p, h, ck, v, 120, lim, ct, ch, rt, rh, hu, head, align, pad, sz, wh, ev, None{}, Entry.entries(acc), hi, st,
    Body.pax(len, t, q, q, hi, v, Entry.bytes(nl, s), Entry.entries(acc), parsed))
