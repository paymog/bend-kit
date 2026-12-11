import Base
import ./tar.bend as Tar
import ./cursor-source-proof.bend as Cur
import ./header-roundtrip-proof.bend as Header
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def close(+len: U32, +t: Tree.Tree<U32>, +p: U32, +body: U32, +outer: U32, +lo: U32, +hi: U32, +after: U32, +pad: U32, -st: Tar.St,
    skip: {Bytes.Cursor.fits(len, body, p, outer, pad) == True{} : Bool}) ->
    {Tar.frame.body(Bytes.CursorLimit{body, p, outer}, Bytes.CursorLimit{outer, lo, hi}, pad, (Cur.cursor(len, t, after, p, body), st)) ==
      (Cur.cursor(len, t, outer, lo, hi), st) : Bytes.Cursor & Tar.St}:
  %Equal.sym(Bool, Bytes.Cursor.fits(len, body, p, outer, pad), True{}, skip) :
    {Tar.frame.padded(Bytes.CursorLimit{outer, lo, hi}, st, Bytes.Cursor.seek.if(_, Cur.cursor(len, t, body, p, outer), U32.add(body, pad))) ==
      (Cur.cursor(len, t, outer, lo, hi), st) : Bytes.Cursor & Tar.St}
  {==}

def inner(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +size: U32, +pad: U32, +kind: U32,
    -pax: Tar.Pax, -acc: List<&1, Tar.Entry>, +after: U32, -st: Tar.St,
    body_fits: {Bytes.Cursor.fits(len, p, p, U32.add(p, pad), size) == True{} : Bool},
    skip_fits: {Bytes.Cursor.fits(len, U32.add(p, size), p, U32.add(p, pad), U32.sub(pad, size)) == True{} : Bool},
    entry: {Tar.step.type(kind, Cur.cursor(len, t, p, p, U32.add(p, size)), size, pax, acc) ==
      (Cur.cursor(len, t, after, p, U32.add(p, size)), st) : Bytes.Cursor & Tar.St}) ->
    {Tar.frame.region(kind, size, pad, pax, acc, (Cur.cursor(len, t, p, p, U32.add(p, pad)), Some{Bytes.CursorLimit{U32.add(p, pad), lo, hi}})) ==
      (Cur.cursor(len, t, U32.add(p, pad), lo, hi), st) : Bytes.Cursor & Tar.St}:
  +end = U32.add(p, pad)
  +body = U32.add(p, size)
  +gap = U32.sub(pad, size)
  %Equal.sym(Bool, Bytes.Cursor.fits(len, p, p, end, size), True{}, body_fits) :
    {Tar.frame.payload(kind, size, gap, Bytes.CursorLimit{end, lo, hi}, pax, acc, Bytes.Cursor.region.if(_, Cur.cursor(len, t, p, p, end), size)) ==
      (Cur.cursor(len, t, end, lo, hi), st) : Bytes.Cursor & Tar.St}
  %Equal.sym(Bytes.Cursor & Tar.St, Tar.step.type(kind, Cur.cursor(len, t, p, p, body), size, pax, acc),
    (Cur.cursor(len, t, after, p, body), st), entry) :
    {Tar.frame.body(Bytes.CursorLimit{body, p, end}, Bytes.CursorLimit{end, lo, hi}, gap, _) == (Cur.cursor(len, t, end, lo, hi), st) : Bytes.Cursor & Tar.St}
  close(len, t, p, body, end, lo, hi, after, gap, st, skip_fits)

def outer(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +size: U32, +pad: U32, +kind: U32,
    -pax: Tar.Pax, -acc: List<&1, Tar.Entry>, -st: Tar.St,
    fits: {Bytes.Cursor.fits(len, p, lo, hi, pad) == True{} : Bool},
    region: {Tar.frame.region(kind, size, pad, pax, acc, (Cur.cursor(len, t, p, p, U32.add(p, pad)), Some{Bytes.CursorLimit{U32.add(p, pad), lo, hi}})) ==
      (Cur.cursor(len, t, U32.add(p, pad), lo, hi), st) : Bytes.Cursor & Tar.St}) ->
    {Tar.step.fit(True{}, kind, Cur.cursor(len, t, p, lo, hi), size, pad, pax, acc) ==
      (Cur.cursor(len, t, U32.add(p, pad), lo, hi), st) : Bytes.Cursor & Tar.St}:
  %Equal.sym(Bool, Bytes.Cursor.fits(len, p, lo, hi, pad), True{}, fits) :
    {Tar.frame.region(kind, size, pad, pax, acc, Bytes.Cursor.region.if(_, Cur.cursor(len, t, p, lo, hi), pad)) ==
      (Cur.cursor(len, t, U32.add(p, pad), lo, hi), st) : Bytes.Cursor & Tar.St}
  region

def header(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +s: U32, +size: U32, +kind: U32,
    room: {Bytes.Cursor.fits(len, p, lo, hi, 512) == True{} : Bool},
    valid: Header.HeaderRead(len, t, s, size, kind, Tar.hdr.read(Bytes.Bytes{len, Tree.reify(U32, t)}, p))) ->
    {Bytes.Cursor.read(~Tar.Hdr, ~Tar.hdr.read, Cur.cursor(len, t, p, lo, hi), 512) ==
      (Cur.cursor(len, t, U32.add(p, 512), lo, hi), Some{Tar.Hdr{s, True{}, size, True{}, kind}}) : Bytes.Cursor & Maybe<&2, Tar.Hdr>}:
  %Equal.sym(Bool, Bytes.Cursor.fits(len, p, lo, hi, 512), True{}, room) :
    {Bytes.Cursor.read.if(~Tar.Hdr, ~Tar.hdr.read, _, Cur.cursor(len, t, p, lo, hi), 512) ==
      (Cur.cursor(len, t, U32.add(p, 512), lo, hi), Some{Tar.Hdr{s, True{}, size, True{}, kind}}) : Bytes.Cursor & Maybe<&2, Tar.Hdr>}
  %Equal.sym(Bytes.Bytes & Maybe<&2, Tar.Hdr>, Tar.hdr.read(Bytes.Bytes{len, Tree.reify(U32, t)}, p),
    (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{Tar.Hdr{s, True{}, size, True{}, kind}}), valid) :
    {Bytes.Cursor.read.done(~Tar.Hdr, p, lo, hi, 512, _) ==
      (Cur.cursor(len, t, U32.add(p, 512), lo, hi), Some{Tar.Hdr{s, True{}, size, True{}, kind}}) : Bytes.Cursor & Maybe<&2, Tar.Hdr>}
  {==}

def step(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +s: U32, +size: U32, +kind: U32,
    -path: Maybe<&1, Bytes.Bytes>, -acc: List<&1, Tar.Entry>, -st: Tar.St,
    room: {Bytes.Cursor.fits(len, p, lo, hi, 512) == True{} : Bool},
    valid: Header.HeaderRead(len, t, s, size, kind, Tar.hdr.read(Bytes.Bytes{len, Tree.reify(U32, t)}, p)),
    nz: {U32.is_eq(s, 0) == False{} : Bool},
    no_wrap: {U32.is_le(size, Tar.pad(size)) == True{} : Bool},
    body: {Tar.step.fit(True{}, kind, Cur.cursor(len, t, U32.add(p, 512), lo, hi), size, Tar.pad(size), Tar.Pax{path, None{}}, acc) ==
      (Cur.cursor(len, t, U32.add(U32.add(p, 512), Tar.pad(size)), lo, hi), st) : Bytes.Cursor & Tar.St}) ->
    {Tar.step(Cur.cursor(len, t, p, lo, hi), Tar.Pax{path, None{}}, acc) ==
      (Cur.cursor(len, t, U32.add(U32.add(p, 512), Tar.pad(size)), lo, hi), st) : Bytes.Cursor & Tar.St}:
  +q = U32.add(p, 512)
  +pad = Tar.pad(size)
  %Equal.sym(Bytes.Cursor & Maybe<&2, Tar.Hdr>, Bytes.Cursor.read(~Tar.Hdr, ~Tar.hdr.read, Cur.cursor(len, t, p, lo, hi), 512),
    (Cur.cursor(len, t, q, lo, hi), Some{Tar.Hdr{s, True{}, size, True{}, kind}}), header(len, t, p, lo, hi, s, size, kind, room, valid)) :
    {Tar.step.read(Tar.Pax{path, None{}}, acc, _) == (Cur.cursor(len, t, U32.add(q, pad), lo, hi), st) : Bytes.Cursor & Tar.St}
  %Equal.sym(Bool, U32.is_eq(s, 0), False{}, nz) :
    {Tar.step.zero(_, True{}, size, True{}, kind, Cur.cursor(len, t, q, lo, hi), Tar.Pax{path, None{}}, acc) ==
      (Cur.cursor(len, t, U32.add(q, pad), lo, hi), st) : Bytes.Cursor & Tar.St}
  %Equal.sym(Bool, U32.is_le(size, pad), True{}, no_wrap) :
    {Tar.step.fit(_, kind, Cur.cursor(len, t, q, lo, hi), size, pad, Tar.Pax{path, None{}}, acc) ==
      (Cur.cursor(len, t, U32.add(q, pad), lo, hi), st) : Bytes.Cursor & Tar.St}
  body
