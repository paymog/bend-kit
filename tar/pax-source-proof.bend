import Base
import ./tar.bend as Tar
import ./cursor-source-proof.bend as C
import ./header-source-proof.bend as H
import ../bytes/hub-proof.bend as Hub
import ../bytes/append-proof.bend as Packed
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def byte(+len: U32, +t: Tree.Tree<U32>, +p: U32) -> H.Read(Tar.DByte, len, t, Tar.dec.byte(Bytes.Bytes{len, Tree.reify(U32, t)}, p)):
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), p), (Tree.reify(U32, t), Packed.peek(t, p)), Hub.peek(t, p)) :
    H.Read(Tar.DByte, len, t, Tar.dec.byte.of(len, _))
  +b = Packed.peek(t, p)
  (Some{Tar.DByte{b, Bytes.in(48, b, 57)}}, {==})

def digit.read(+len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32) ->
  C.Keep(Maybe<&2, Tar.DByte>, len, t, Bytes.Cursor.read(~Tar.DByte, ~Tar.dec.byte, C.cursor(len, t, p, s, e), 1)):
  C.read(~Tar.DByte, ~Tar.dec.byte, len, t, p, s, e, 1, byte(len, t, p))

def decimal.go(f: Nat, +len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32,
  m: Maybe<&2, Tar.DByte>, +a: U32, +digits: U32, +ok: Bool) ->
  C.Keep(Tar.Dec, len, t, Tar.dec.go(f, (C.cursor(len, t, p, s, e), m), a, digits, ok)):
  match f m:
    case 0n _:
      (p, s, e, Tar.Dec{a, digits, 0, True{}, ok}, {==})
    case 1n+f None{}:
      (p, s, e, Tar.Dec{a, digits, 0, True{}, False{}}, {==})
    case 1n+f Some{Tar.DByte{+b, False{}}}:
      (p, s, e, Tar.Dec{a, digits, b, False{}, ok}, {==})
    case 1n+ +g Some{Tar.DByte{+b, True{}}}:
      +v = U32.sub(b, 48)
      +a1 = U32.add(U32.mul(a, 10), v)
      +d1 = U32.add(digits, 1)
      +ok1 = Bool.and(ok, Bool.or(U32.is_lt(a, 429496729), Bool.and(U32.is_eq(a, 429496729), U32.is_le(v, 5))))
      C.chain(Maybe<&2, Tar.DByte>, Tar.Dec, len, t, Bytes.Cursor.read(~Tar.DByte, ~Tar.dec.byte, C.cursor(len, t, p, s, e), 1),
        r => Tar.dec.go(g, r, a1, d1, ok1), digit.read(len, t, p, s, e),
        i => start => end => x => decimal.go(g, len, t, i, start, end, x, a1, d1, ok1))

def decimal(+len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32) ->
  C.Keep(Tar.Dec, len, t, Tar.dec(C.cursor(len, t, p, s, e))):
  +f = U32.to_nat(U32.sub(e, U32.min(p, e)))
  C.chain(Maybe<&2, Tar.DByte>, Tar.Dec, len, t, Bytes.Cursor.read(~Tar.DByte, ~Tar.dec.byte, C.cursor(len, t, p, s, e), 1),
    r => Tar.dec.go(f, r, 0, 0, True{}), digit.read(len, t, p, s, e),
    i => start => end => x => decimal.go(f, len, t, i, start, end, x, 0, 0, True{}))

def key.size(hit: Bool, +len: U32, +t: Tree.Tree<U32>) -> H.Read(Tar.PKey, len, t, Tar.pr.key.size(hit, len, Tree.reify(U32, t))):
  match hit:
    case True{}:
      (Some{Tar.PSize{}}, {==})
    case False{}:
      (Some{Tar.POther{}}, {==})

def key.path(hit: Bool, +len: U32, +t: Tree.Tree<U32>, +p: U32) ->
  H.Read(Tar.PKey, len, t, Tar.pr.key.path(p, len, (Tree.reify(U32, t), hit))):
  match hit:
    case True{}:
      (Some{Tar.PPath{}}, {==})
    case False{}:
      +needle : String = "size="
      %Equal.sym(Array<U32> & Bool, Bytes.at(Tree.reify(U32, t), needle, p), (Tree.reify(U32, t), Hub.find_match(needle, t, p)),
        Hub.find_match_bridge(needle, t, p)) : H.Read(Tar.PKey, len, t, Tar.pr.key.sized(len, _))
      key.size(Hub.find_match(needle, t, p), len, t)

def key(+len: U32, +t: Tree.Tree<U32>, +p: U32) -> H.Read(Tar.PKey, len, t, Tar.pr.key(Bytes.Bytes{len, Tree.reify(U32, t)}, p)):
  +needle : String = "path="
  %Equal.sym(Array<U32> & Bool, Bytes.at(Tree.reify(U32, t), needle, p), (Tree.reify(U32, t), Hub.find_match(needle, t, p)),
    Hub.find_match_bridge(needle, t, p)) : H.Read(Tar.PKey, len, t, Tar.pr.key.path(p, len, _))
  key.path(Hub.find_match(needle, t, p), len, t, p)

def checked(+len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, ok: Bool, pax: Tar.Pax) ->
  C.Keep(Tar.Pst, len, t, Tar.pr.checked((C.cursor(len, t, p, s, e), ok), pax)):
  match ok:
    case True{}:
      (p, s, e, Tar.PGo{pax}, {==})
    case False{}:
      (p, s, e, Tar.PBad{}, {==})

def skip(+len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, pax: Tar.Pax) ->
  C.Keep(Tar.Pst, len, t, Tar.pr.skip(C.cursor(len, t, p, s, e), pax)):
  C.chain(Bool, Tar.Pst, len, t, Bytes.Cursor.seek(C.cursor(len, t, p, s, e), e), r => Tar.pr.checked(r, pax),
    C.seek(Bytes.Cursor.fits(len, e, s, e, 0), len, t, p, s, e, e),
    i => start => end => ok => checked(len, t, i, start, end, ok, pax))

def path(+len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, pax: Tar.Pax) ->
  C.Keep(Tar.Pst, len, t, Tar.pr.path(C.cursor(len, t, p, s, e), pax)):
  Tar.Pax{old, size} = pax
  +n = U32.sub(e, p)
  b : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, t)}
  v : Bytes.Bytes = Bytes.Bytes{Slice.slice_count(p, n, len), Tree.reify(U32, Slice.slice_tree(p, n, len, t))}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(b, p, n), (b, v), Hub.slice_bridge(len, t, p, n)) :
    C.Keep(Tar.Pst, len, t, Tar.pr.path.done(s, e, n, Tar.Pax{old, size}, _))
  (e, s, e, Tar.PGo{Tar.Pax{Tar.pr.opt(U32.is_ne(n, 0), v), size}}, {==})

def size.value(valid: Bool, +len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, +v: U32, path: Maybe<&1, Bytes.Bytes>) ->
  C.Keep(Tar.Pst, len, t, Tar.pr.size.valid(valid, C.cursor(len, t, p, s, e), v, path)):
  match valid:
    case True{}:
      (p, s, e, Tar.PGo{Tar.Pax{path, Some{v}}}, {==})
    case False{}:
      (p, s, e, Tar.PBad{}, {==})

def size.done(+len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, dec: Tar.Dec, pax: Tar.Pax) ->
  C.Keep(Tar.Pst, len, t, Tar.pr.size.done(pax, (C.cursor(len, t, p, s, e), dec))):
  Tar.Dec{+v, +digits, stop, +ended, +ok} = dec
  Tar.Pax{path, old} = pax
  size.value(Bool.and(Bool.and(ok, ended), U32.is_ne(digits, 0)), len, t, p, s, e, v, path)

def value(+len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, m: Maybe<&2, Tar.PKey>, pax: Tar.Pax) ->
  C.Keep(Tar.Pst, len, t, Tar.pr.value(pax, (C.cursor(len, t, p, s, e), m))):
  match m:
    case None{}:
      skip(len, t, p, s, e, pax)
    case Some{Tar.POther{}}:
      skip(len, t, p, s, e, pax)
    case Some{Tar.PPath{}}:
      path(len, t, p, s, e, pax)
    case Some{Tar.PSize{}}:
      C.chain(Tar.Dec, Tar.Pst, len, t, Tar.dec(C.cursor(len, t, p, s, e)), r => Tar.pr.size.done(pax, r),
        decimal(len, t, p, s, e), i => start => end => x => size.done(len, t, i, start, end, x, pax))

def get(inside: Bool, +len: U32, +t: Tree.Tree<U32>, +p: U32, ok: {inside == U32.is_lt(p, len) : Bool}) ->
  H.Read(U32, len, t, Bytes.get(Bytes.Bytes{len, Tree.reify(U32, t)}, p)):
  match inside:
    case False{}:
      %ok : H.Read(U32, len, t, Bytes.get.if(_, len, Tree.reify(U32, t), p))
      (None{}, {==})
    case True{}:
      %ok : H.Read(U32, len, t, Bytes.get.if(_, len, Tree.reify(U32, t), p))
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), p), (Tree.reify(U32, t), Packed.peek(t, p)), Hub.peek(t, p)) :
        H.Read(U32, len, t, Bytes.get.some(len, _))
      (Some{Packed.peek(t, p)}, {==})

def newline(+len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, m: Maybe<&2, U32>, pax: Tar.Pax) ->
  C.Keep(Tar.Pst, len, t, Tar.pr.nl(pax, (C.cursor(len, t, p, s, e), m))):
  match m:
    case None{}:
      (p, s, e, Tar.PBad{}, {==})
    case Some{+b}:
      checked(len, t, p, s, e, U32.is_eq(b, 10), pax)

def close(+len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, st: Tar.Pst, limit: Bytes.CursorLimit) ->
  C.Keep(Tar.Pst, len, t, Tar.pr.close(limit, (C.cursor(len, t, p, s, e), st))):
  match st limit:
    case Tar.PGo{pax} Bytes.CursorLimit{+q, +a, +b}:
      C.chain(Maybe<&2, U32>, Tar.Pst, len, t, Bytes.Cursor.u8(C.cursor(len, t, q, a, b)), r => Tar.pr.nl(pax, r),
        C.read(~U32, ~Bytes.get, len, t, q, a, b, 1, get(U32.is_lt(q, len), len, t, q, {==})),
        i => start => end => x => newline(len, t, i, start, end, x, pax))
    case Tar.PEnd{pax} Bytes.CursorLimit{q, a, b}:
      (q, a, b, Tar.PBad{}, {==})
    case Tar.PBad{} Bytes.CursorLimit{q, a, b}:
      (q, a, b, Tar.PBad{}, {==})

def field(+len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, pax: Tar.Pax) ->
  C.Keep(Tar.Pst, len, t, Tar.pr.value(pax, Bytes.Cursor.read(~Tar.PKey, ~Tar.pr.key, C.cursor(len, t, p, s, e), 5))):
  C.chain(Maybe<&2, Tar.PKey>, Tar.Pst, len, t, Bytes.Cursor.read(~Tar.PKey, ~Tar.pr.key, C.cursor(len, t, p, s, e), 5),
    r => Tar.pr.value(pax, r), C.read(~Tar.PKey, ~Tar.pr.key, len, t, p, s, e, 5, key(len, t, p)),
    i => start => end => x => value(len, t, i, start, end, x, pax))

def body(+len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, m: Maybe<&1, Bytes.CursorLimit>, pax: Tar.Pax) ->
  C.Keep(Tar.Pst, len, t, Tar.pr.body(pax, (C.cursor(len, t, p, s, e), m))):
  match m:
    case None{}:
      (p, s, e, Tar.PBad{}, {==})
    case Some{limit}:
      C.chain(Tar.Pst, Tar.Pst, len, t, Tar.pr.value(pax, Bytes.Cursor.read(~Tar.PKey, ~Tar.pr.key, C.cursor(len, t, p, s, e), 5)),
        r => Tar.pr.close(limit, r), field(len, t, p, s, e, pax),
        i => start => end => x => close(len, t, i, start, end, x, limit))

def len.valid(valid: Bool, +len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, +n: U32, pax: Tar.Pax) ->
  C.Keep(Tar.Pst, len, t, Tar.pr.len.valid(valid, C.cursor(len, t, p, s, e), n, pax)):
  match valid:
    case False{}:
      (p, s, e, Tar.PBad{}, {==})
    case True{}:
      C.chain(Maybe<&1, Bytes.CursorLimit>, Tar.Pst, len, t, Bytes.Cursor.region(C.cursor(len, t, p, s, e), n), r => Tar.pr.body(pax, r),
        C.region(Bytes.Cursor.fits(len, p, s, e, n), len, t, p, s, e, n), i => start => end => x => body(len, t, i, start, end, x, pax))

def len.done(+len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, +available: U32, d: Tar.Dec, pax: Tar.Pax) ->
  C.Keep(Tar.Pst, len, t, Tar.pr.len(available, pax, (C.cursor(len, t, p, s, e), d))):
  Tar.Dec{+n, +digits, +stop, +ended, +ok} = d
  +valid = ok && Bool.not(ended) && U32.is_eq(stop, 32) && U32.is_ne(digits, 0) && U32.is_lt(U32.add(digits, 1), n) && U32.is_le(n, available)
  len.valid(valid, len, t, p, s, e, U32.sub(U32.sub(n, digits), 2), pax)

def more(done: Bool, +len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, +available: U32, pax: Tar.Pax) ->
  C.Keep(Tar.Pst, len, t, Tar.pr.more.if(done, C.cursor(len, t, p, s, e), available, pax)):
  match done:
    case True{}:
      (p, s, e, Tar.PEnd{pax}, {==})
    case False{}:
      C.chain(Tar.Dec, Tar.Pst, len, t, Tar.dec(C.cursor(len, t, p, s, e)), r => Tar.pr.len(available, pax, r),
        decimal(len, t, p, s, e), i => start => end => x => len.done(len, t, i, start, end, available, x, pax))

def run(f: Nat, +len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, st: Tar.Pst) ->
  C.Keep(Maybe<&1, Tar.Pax>, len, t, Tar.pr.run(f, (C.cursor(len, t, p, s, e), st))):
  match f st:
    case 0n _:
      (p, s, e, None{}, {==})
    case 1n+f Tar.PEnd{pax}:
      (p, s, e, Some{pax}, {==})
    case 1n+f Tar.PBad{}:
      (p, s, e, None{}, {==})
    case 1n+ +k Tar.PGo{pax}:
      +available = U32.sub(e, U32.min(p, e))
      C.chain(Tar.Pst, Maybe<&1, Tar.Pax>, len, t, Tar.pr.more(pax, Bytes.Cursor.remaining(C.cursor(len, t, p, s, e))),
        r => Tar.pr.run(k, r), more(U32.is_eq(available, 0), len, t, p, s, e, available, pax),
        i => start => end => x => run(k, len, t, i, start, end, x))

def parse(+len: U32, +t: Tree.Tree<U32>, +p: U32, +s: U32, +e: U32, pax: Tar.Pax) ->
  C.Keep(Maybe<&1, Tar.Pax>, len, t, Tar.pr.parse(C.cursor(len, t, p, s, e), pax)):
  +available = U32.sub(e, U32.min(p, e))
  run(U32.to_nat(U32.add(U32.shrn(available, 1n), 2)), len, t, p, s, e, Tar.PGo{pax})
