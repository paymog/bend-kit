import Base
import ./tar.bend as Tar
import ./cursor-source-proof.bend as Cur
import ./pax-key-proof.bend as Key
import ./header-proof.bend as H
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def state(name: Bytes.Bytes) -> Tar.Pst:
  Tar.PGo{Tar.Pax{Some{name}, None{}}}

def blank() -> Tar.Pax:
  Tar.Pax{None{}, None{}}

def path(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +lo: U32, +hi: U32, -name: Bytes.Bytes,
    +ne: {U32.is_ne(U32.sub(hi, pos), 0) == True{} : Bool},
    slice: {Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, pos, U32.sub(hi, pos)) == (Bytes.Bytes{len, Tree.reify(U32, t)}, name) : Bytes.Bytes & Bytes.Bytes}) ->
    {Tar.pr.path(Cur.cursor(len, t, pos, lo, hi), blank()) == (Cur.cursor(len, t, hi, lo, hi), state(name)) : Bytes.Cursor & Tar.Pst}:
  +n = U32.sub(hi, pos)
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, pos, n), (Bytes.Bytes{len, Tree.reify(U32,t)}, name), slice) :
    {Tar.pr.path.done(lo, hi, n, blank(), _) == (Cur.cursor(len, t, hi, lo, hi), state(name)) : Bytes.Cursor & Tar.Pst}
  %Equal.sym(Bool, U32.is_ne(n, 0), True{}, ne) :
    {(Cur.cursor(len, t, hi, lo, hi), Tar.PGo{Tar.Pax{Tar.pr.opt(_, name), None{}}}) == (Cur.cursor(len, t, hi, lo, hi), state(name)) : Bytes.Cursor & Tar.Pst}
  {==}

def key(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32,
    ok: {Bytes.Cursor.fits(len, p, lo, hi, 5) == True{} : Bool}, bytes: H.ReadSpan(Key.chars("path="), t, p)) ->
    {Bytes.Cursor.read(~Tar.PKey, ~Tar.pr.key, Cur.cursor(len, t, p, lo, hi), 5) == (Cur.cursor(len, t, U32.add(p, 5), lo, hi), Some{Tar.PPath{}}) : Bytes.Cursor & Maybe<&2, Tar.PKey>}:
  %Equal.sym(Bool, Bytes.Cursor.fits(len, p, lo, hi, 5), True{}, ok) :
    {Bytes.Cursor.read.if(~Tar.PKey, ~Tar.pr.key, _, Cur.cursor(len, t, p, lo, hi), 5) == (Cur.cursor(len, t, U32.add(p, 5), lo, hi), Some{Tar.PPath{}}) : Bytes.Cursor & Maybe<&2, Tar.PKey>}
  %Equal.sym(Bytes.Bytes & Maybe<&2, Tar.PKey>, Tar.pr.key(Bytes.Bytes{len, Tree.reify(U32, t)}, p), (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{Tar.PPath{}}), Key.path(len, t, p, bytes)) :
    {Bytes.Cursor.read.done(~Tar.PKey, p, lo, hi, 5, _) == (Cur.cursor(len, t, U32.add(p, 5), lo, hi), Some{Tar.PPath{}}) : Bytes.Cursor & Maybe<&2, Tar.PKey>}
  {==}

def newline(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32,
    +ok: {Bytes.Cursor.fits(len, p, lo, hi, 1) == True{} : Bool}, bounds: {U32.is_lt(p, len) == True{} : Bool}, byte: {Packed.peek(t, p) == 10 : U32}) ->
    {Bytes.Cursor.u8(Cur.cursor(len, t, p, lo, hi)) == (Cur.cursor(len, t, U32.add(p, 1), lo, hi), Some{10}) : Bytes.Cursor & Maybe<&2, U32>}:
  %Equal.sym(Bool, Bytes.Cursor.fits(len, p, lo, hi, 1), True{}, ok) : {Bytes.Cursor.read.if(~U32, ~Bytes.get, _, Cur.cursor(len, t, p, lo, hi), 1) ==
    (Cur.cursor(len, t, U32.add(p, 1), lo, hi), Some{10}) : Bytes.Cursor & Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_lt(p, len), True{}, bounds) : {Bytes.Cursor.read.done(~U32, p, lo, hi, 1, Bytes.get.if(_, len, Tree.reify(U32, t), p)) ==
    (Cur.cursor(len, t, U32.add(p, 1), lo, hi), Some{10}) : Bytes.Cursor & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), p), (Tree.reify(U32, t), Packed.peek(t, p)), Hub.peek(t, p)) :
    {Bytes.Cursor.read.done(~U32, p, lo, hi, 1, Bytes.get.some(len, _)) == (Cur.cursor(len, t, U32.add(p, 1), lo, hi), Some{10}) : Bytes.Cursor & Maybe<&2, U32>}
  %Equal.sym(U32, Packed.peek(t, p), 10, byte) : {Bytes.Cursor.read.done(~U32, p, lo, hi, 1, Bytes.get.some(len, (Tree.reify(U32, t), _))) ==
    (Cur.cursor(len, t, U32.add(p, 1), lo, hi), Some{10}) : Bytes.Cursor & Maybe<&2, U32>}
  {==}

def closed(+len: U32, +t: Tree.Tree<U32>, +q: U32, +p: U32, +lo: U32, +hi: U32, -name: Bytes.Bytes,
    nl: {Bytes.Cursor.u8(Cur.cursor(len, t, q, lo, hi)) == (Cur.cursor(len, t, U32.add(q, 1), lo, hi), Some{10}) : Bytes.Cursor & Maybe<&2, U32>}) ->
    {Tar.pr.close(Bytes.CursorLimit{q, lo, hi}, (Cur.cursor(len, t, q, p, q), state(name))) ==
      (Cur.cursor(len, t, U32.add(q, 1), lo, hi), state(name)) : Bytes.Cursor & Tar.Pst}:
  %Equal.sym(Bytes.Cursor & Maybe<&2, U32>, Bytes.Cursor.u8(Cur.cursor(len, t, q, lo, hi)),
    (Cur.cursor(len, t, U32.add(q, 1), lo, hi), Some{10}), nl) :
    {Tar.pr.nl(Tar.Pax{Some{name}, None{}}, _) == (Cur.cursor(len, t, U32.add(q, 1), lo, hi), state(name)) : Bytes.Cursor & Tar.Pst}
  {==}

def body(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +width: U32, -name: Bytes.Bytes,
    region: {Bytes.Cursor.fits(len, p, lo, hi, width) == True{} : Bool},
    key_read: {Bytes.Cursor.read(~Tar.PKey, ~Tar.pr.key, Cur.cursor(len, t, p, p, U32.add(p, width)), 5) ==
      (Cur.cursor(len, t, U32.add(p, 5), p, U32.add(p, width)), Some{Tar.PPath{}}) : Bytes.Cursor & Maybe<&2, Tar.PKey>},
    +nonempty: {U32.is_ne(U32.sub(U32.add(p, width), U32.add(p, 5)), 0) == True{} : Bool},
    slice: {Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, U32.add(p, 5), U32.sub(U32.add(p, width), U32.add(p, 5))) ==
      (Bytes.Bytes{len, Tree.reify(U32, t)}, name) : Bytes.Bytes & Bytes.Bytes},
    nl: {Bytes.Cursor.u8(Cur.cursor(len, t, U32.add(p, width), lo, hi)) == (Cur.cursor(len, t, U32.add(U32.add(p, width), 1), lo, hi), Some{10}) : Bytes.Cursor & Maybe<&2, U32>}) ->
    {Tar.pr.len.valid(True{}, Cur.cursor(len, t, p, lo, hi), width, blank()) ==
      (Cur.cursor(len, t, U32.add(U32.add(p, width), 1), lo, hi), state(name)) : Bytes.Cursor & Tar.Pst}:
  +q = U32.add(p, width)
  +k = U32.add(p, 5)
  +resume = U32.add(q, 1)
  %Equal.sym(Bool, Bytes.Cursor.fits(len, p, lo, hi, width), True{}, region) :
    {Tar.pr.body(blank(), Bytes.Cursor.region.if(_, Cur.cursor(len, t, p, lo, hi), width)) == (Cur.cursor(len, t, resume, lo, hi), state(name)) : Bytes.Cursor & Tar.Pst}
  %Equal.sym(Bytes.Cursor & Maybe<&2, Tar.PKey>, Bytes.Cursor.read(~Tar.PKey, ~Tar.pr.key, Cur.cursor(len, t, p, p, q), 5),
    (Cur.cursor(len, t, k, p, q), Some{Tar.PPath{}}), key_read) :
    {Tar.pr.close(Bytes.CursorLimit{q, lo, hi}, Tar.pr.value(blank(), _)) == (Cur.cursor(len, t, resume, lo, hi), state(name)) : Bytes.Cursor & Tar.Pst}
  %Equal.sym(Bytes.Cursor & Tar.Pst, Tar.pr.path(Cur.cursor(len, t, k, p, q), blank()),
    (Cur.cursor(len, t, q, p, q), state(name)), path(len, t, k, p, q, name, nonempty, slice)) :
    {Tar.pr.close(Bytes.CursorLimit{q, lo, hi}, _) == (Cur.cursor(len, t, resume, lo, hi), state(name)) : Bytes.Cursor & Tar.Pst}
  closed(len, t, q, p, lo, hi, name, nl)
