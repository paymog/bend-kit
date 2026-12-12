import Base
import ../bytes/bytes.bend as Bytes
import ../bytes/lane-proof.bend as Lane
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/b64rt-proof.bend as RT
import ./byte-append-proof.bend as Byte
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ./protobuf.bend as P
import ./cursor-proof.bend as C
import ./wire-cursor-proof.bend as Window
import ./wire-segment-proof.bend as Segment
import ./varint-wire-write-proof.bend as W
import ./fixed-read-proof.bend as Read

def little(s: String) -> U32:
  match s:
    case SNil{}: 0
    case SCon{Chr{v}, tail}: U32.or(U32.shln(little(tail), 8n), v)

def recover(k: Nat, +w: U32, zero: Lane.top(k, w)) -> {little(Lane.lanes(k, w)) == w : U32}:
  match k:
    case 0n: Equal.sym(U32, w, 0, zero)
    case 1n+ +p:
      +v = Bytes.b8(w)
      +rest = U32.shrn(w, 8n)
      %Equal.sym(U32, little(Lane.lanes(p, rest)), rest, recover(p, rest, zero)) :
        {U32.or(U32.shln(_, 8n), v) == w : U32}
      %Equal.sym(U32, U32.or(U32.shln(rest, 8n), v), U32.or(v, U32.shln(rest, 8n)), Byte.or_comm(U32.shln(rest, 8n), v)) :
        {_ == w : U32}
      Lane.peel(w)

def length_lanes(k: Nat, +w: U32) -> {String.length(Lane.lanes(k, w)) == k : Nat}:
  match k:
    case 0n: {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, x => 1n+x, String.length(Lane.lanes(p, U32.shrn(w, 8n))), p, length_lanes(p, U32.shrn(w, 8n)))

def extra(k: Nat, +t: Tree.Tree<U32>, +j: U32, +acc: U32, +v: U32,
    h: {Packed.peek(t, Packed.retreat(k, j)) == v : U32}) ->
    {RT.ugo(1n+k, t, j, False{}, acc, Packed.peek(t, j)) ==
      U32.or(U32.shln(RT.ugo(k, t, j, False{}, acc, Packed.peek(t, j)), 8n), v) : U32}:
  match k:
    case 0n:
      Equal.cong(U32, U32, x => U32.or(U32.shln(acc, 8n), x), Packed.peek(t, j), v, h)
    case 1n+ +p:
      extra(p, t, U32.sub(j, 1), U32.or(U32.shln(acc, 8n), Packed.peek(t, j)), v, h)

def back(+k: Nat, +i: U32, +limit: Nat, +wide: N.le(limit, L.pow2(32n)), +bound: N.lt(1n+Nat.add(k, U32.to_nat(i)), limit)) ->
    {Packed.retreat(k, U32.sub(Packed.advance(k, U32.add(i, 1)), 1)) == i : U32}:
  +j = U32.add(i, 1)
  +incr = N.lt_of_le_of_lt(1n+U32.to_nat(i), 1n+Nat.add(k, U32.to_nat(i)), limit,
    N.succ_le_succ(U32.to_nat(i), Nat.add(k, U32.to_nat(i)), N.le_add_left(U32.to_nat(i), k)), bound)
  +ei = Packed.add_one_nat(i, N.lt_of_lt_of_le(1n+U32.to_nat(i), limit, L.pow2(32n), incr, wide))
  +next : N.lt(Nat.add(k, U32.to_nat(j)), limit) =
    %Equal.sym(Nat, U32.to_nat(j), 1n+U32.to_nat(i), ei) : N.lt(Nat.add(k, _), limit)
    %Equal.sym(Nat, Nat.add(k, 1n+U32.to_nat(i)), 1n+Nat.add(k, U32.to_nat(i)), N.add_succ(k, U32.to_nat(i))) : N.lt(_, limit)
    bound
  +last = Packed.advance(k, j)
  %Equal.sym(U32, Packed.retreat(k, U32.sub(last, 1)), U32.sub(Packed.retreat(k, last), 1), Packed.retreat_sub(k, last)) : {_ == i : U32}
  %Equal.sym(U32, Packed.retreat(k, last), j, Packed.retreat_advance(k, j, limit, wide, next)) : {U32.sub(_, 1) == i : U32}
  Packed.sub_add_one(i, limit, incr, wide)

def fold(s: String, +t: Tree.Tree<U32>, +i: U32, +limit: Nat, +wide: N.le(limit, L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(s), U32.to_nat(i)), limit), reads: Packed.Reads(s, t, i)) ->
    {RT.ugo(String.length(s), t, U32.sub(Packed.advance(String.length(s), i), 1), False{}, 0,
       Packed.peek(t, U32.sub(Packed.advance(String.length(s), i), 1))) == little(s) : U32}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+v}, +tail}:
      (head, more) = reads
      +k = String.length(tail)
      +j = U32.add(i, 1)
      +r = U32.sub(Packed.advance(k, j), 1)
      +incr = N.lt_of_le_of_lt(1n+U32.to_nat(i), 1n+Nat.add(k, U32.to_nat(i)), limit,
        N.succ_le_succ(U32.to_nat(i), Nat.add(k, U32.to_nat(i)), N.le_add_left(U32.to_nat(i), k)), bound)
      +ei = Packed.add_one_nat(i, N.lt_of_lt_of_le(1n+U32.to_nat(i), limit, L.pow2(32n), incr, wide))
      +next : N.lt(Nat.add(k, U32.to_nat(j)), limit) =
        %Equal.sym(Nat, U32.to_nat(j), 1n+U32.to_nat(i), ei) : N.lt(Nat.add(k, _), limit)
        %Equal.sym(Nat, Nat.add(k, 1n+U32.to_nat(i)), 1n+Nat.add(k, U32.to_nat(i)), N.add_succ(k, U32.to_nat(i))) : N.lt(_, limit)
        bound
      %fold(tail, t, j, limit, wide, next, more) :
        {RT.ugo(1n+k, t, r, False{}, 0, Packed.peek(t, r)) == U32.or(U32.shln(_, 8n), v) : U32}
      extra(k, t, r, 0, v, (%Equal.sym(U32, Packed.retreat(k, r), i, back(k, i, limit, wide, bound)) : {Packed.peek(t, _) == v : U32}; head))

def index(+i: U32, +m: U32, +limit: Nat,
    +b: N.lt(Nat.add(U32.to_nat(m), U32.to_nat(i)), limit), +wide: N.le(limit, L.pow2(32n))) ->
    {Packed.advance(U32.to_nat(m), i) == U32.add(i, m) : U32}:
  +s = Nat.add(U32.to_nat(m), U32.to_nat(i))
  +q = Nat.add(U32.to_nat(i), U32.to_nat(m))
  +e = N.add_comm(U32.to_nat(m), U32.to_nat(i))
  +r : N.lt(q, L.pow2(32n)) =
    %e : N.lt(_, L.pow2(32n))
    N.lt_of_lt_of_le(s, limit, L.pow2(32n), b, wide)
  L.u32_to_nat_inj(Packed.advance(U32.to_nat(m), i), U32.add(i, m),
    Equal.trans(Nat, U32.to_nat(Packed.advance(U32.to_nat(m), i)), s, U32.to_nat(U32.add(i, m)),
      Packed.advance_nat(U32.to_nat(m), i, limit, wide, b),
      Equal.trans(Nat, s, q, U32.to_nat(U32.add(i, m)), e, Equal.sym(Nat, U32.to_nat(U32.add(i, m)), q, L.u32_add_nat(i, m, r)))))

def lanes_read(+v: U32, +t: Tree.Tree<U32>, +i: U32, +bound: Nat, +wide: N.le(bound, L.pow2(32n)),
    +fits: N.lt(Nat.add(4n, U32.to_nat(i)), bound), bytes: Packed.Reads(Lane.lanes(4n, v), t, i)) ->
    {Read.little_endian(t, i) == v : U32}:
  +s = Lane.lanes(4n, v)
  +p = U32.sub(Packed.advance(4n, i), 1)
  +run = RT.ugo(4n, t, p, False{}, 0, Packed.peek(t, p))
  %index(i, 4, bound, fits, wide) : {RT.ugo(4n, t, U32.sub(_, 1), False{}, 0, Packed.peek(t, U32.sub(_, 1))) == v : U32}
  Equal.trans(U32, run, little(s), v, fold(s, t, i, bound, wide, fits, bytes), recover(4n, v, Lane.full(v)))

def read32_at(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +bound: Nat, room: N.lt(U32.to_nat(n), bound), wide: N.le(bound, L.pow2(32n)),
    +inside: N.le(Nat.add(4n, U32.to_nat(i)), U32.to_nat(n)), reads: Packed.Reads(Lane.lanes(4n, v), t, i)) ->
    {P.read32(C.cursor(Window.at(n, t, i))) == Done{(C.cursor(Window.at(n, t, U32.add(i, 4))), v)} : Result<&2, &1, P.Error, B.Cursor & U32>}:
  +c = Window.at(n, t, i)
  +j = Window.at(n, t, U32.add(i, 4))
  +le : N.le(Nat.add(U32.to_nat(i), 4n), U32.to_nat(n)) = (%Equal.sym(Nat, Nat.add(U32.to_nat(i), 4n), Nat.add(4n, U32.to_nat(i)), N.add_comm(U32.to_nat(i), 4n)) : N.le(_, U32.to_nat(n)); inside)
  +buf_fit : {B.fits(n, i, 4) == True{} : Bool} = (%Equal.sym(Bool, B.fits(n, i, 4), Nat.is_le(Nat.add(U32.to_nat(i), 4n), U32.to_nat(n)), L.u32_fits_nat(n, i, 4)) : {_ == True{} : Bool}; le)
  +cursor_fit = Window.full_fits(n, i, 4, le)
  +word = lanes_read(v, t, i, bound, wide, N.lt_of_le_of_lt(Nat.add(4n, U32.to_nat(i)), U32.to_nat(n), bound, inside, room), reads)
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & U32>, P.read32(C.cursor(c)), Read.view(~U32, Read.result(Read.read(c))), Read.fixed32(c)) :
    {_ == Done{(C.cursor(j), v)} : Result<&2, &1, P.Error, B.Cursor & U32>}
  %Equal.sym(Bool, B.Cursor.fits(n, i, 0, n, 4), True{}, cursor_fit) :
    {Read.view(~U32, Read.result(Read.read_if(Bool.and(_, B.fits(n, i, 4)), c))) == Done{(C.cursor(j), v)} : Result<&2, &1, P.Error, B.Cursor & U32>}
  %Equal.sym(Bool, B.fits(n, i, 4), True{}, buf_fit) :
    {Read.view(~U32, Read.result(Read.read_if(_, c))) == Done{(C.cursor(j), v)} : Result<&2, &1, P.Error, B.Cursor & U32>}
  Equal.cong(U32, Result<&2, &1, P.Error, B.Cursor & U32>, x => Done{(C.cursor(j), x)}, Read.little_endian(t, i), v, word)

def read32_span(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +bound: Nat, room: N.lt(U32.to_nat(n), bound), wide: N.le(bound, L.pow2(32n)),
    h: N.le(Nat.add(4n, U32.to_nat(i)), U32.to_nat(n)) & Packed.Reads(Lane.lanes(4n, v), t, i)) ->
    {P.read32(C.cursor(Window.at(n, t, i))) == Done{(C.cursor(Window.at(n, t, U32.add(i, 4))), v)} : Result<&2, &1, P.Error, B.Cursor & U32>}:
  (inside, reads) = h
  read32_at(n, t, i, v, bound, room, wide, inside, reads)

def read32(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +before: String, +after: String, +bound: Nat,
    +room: N.lt(U32.to_nat(n), bound), +wide: N.le(bound, L.pow2(32n)),
    obs: {W.observe(n, t) == before ++ (Lane.lanes(4n, v) ++ after) : String}, start: {U32.to_nat(i) == String.length(before) : Nat}) ->
    {P.read32(C.cursor(Window.at(n, t, i))) == Done{(C.cursor(Window.at(n, t, U32.add(i, 4))), v)} : Result<&2, &1, P.Error, B.Cursor & U32>}:
  read32_span(n, t, i, v, bound, room, wide, Segment.segment(n, t, before, Lane.lanes(4n, v), after, i, bound, room, wide, obs, start))

def add_inside(+i: U32, +m: U32, +n: U32, h: N.le(Nat.add(U32.to_nat(m), U32.to_nat(i)), U32.to_nat(n))) ->
    {U32.to_nat(U32.add(i, m)) == Nat.add(U32.to_nat(i), U32.to_nat(m)) : Nat}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(m)
  L.u32_add_nat(i, m,
    (%N.add_comm(b, a) : N.lt(_, L.pow2(32n)); N.lt_of_le_of_lt(Nat.add(b, a), U32.to_nat(n), L.pow2(32n), h, L.u32_to_nat_lt(n))))

def end4(+i: U32, +n: U32, +v: U32, +before: String, start: {U32.to_nat(i) == String.length(before) : Nat},
    inside: N.le(Nat.add(4n, U32.to_nat(i)), U32.to_nat(n))) ->
    {U32.to_nat(U32.add(i, 4)) == String.length(before ++ Lane.lanes(4n, v)) : Nat}:
  %Equal.sym(Nat, String.length(before ++ Lane.lanes(4n, v)), Nat.add(String.length(before), String.length(Lane.lanes(4n, v))), Packed.length_append(before, Lane.lanes(4n, v))) :
    {U32.to_nat(U32.add(i, 4)) == _ : Nat}
  %Equal.sym(Nat, String.length(Lane.lanes(4n, v)), 4n, length_lanes(4n, v)) :
    {U32.to_nat(U32.add(i, 4)) == Nat.add(String.length(before), _) : Nat}
  %start : {U32.to_nat(U32.add(i, 4)) == Nat.add(_, 4n) : Nat}
  add_inside(i, 4, n, inside)

def pair_read(+c: C.PbWindow, +j: C.PbWindow, +end: C.PbWindow, +l: U32, +h: U32,
    lo: {P.read32(C.cursor(c)) == Done{(C.cursor(j), l)} : Result<&2, &1, P.Error, B.Cursor & U32>},
    hi: {P.read32(C.cursor(j)) == Done{(C.cursor(end), h)} : Result<&2, &1, P.Error, B.Cursor & U32>}) ->
    {P.read64(C.cursor(c)) == Done{(C.cursor(end), P.Word64{h, l})} : Result<&2, &1, P.Error, B.Cursor & P.Word64>}:
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & U32>, P.read32(C.cursor(c)), Done{(C.cursor(j), l)}, lo) :
    {Result.bind(&2, &1, P.Error, B.Cursor & U32, B.Cursor & P.Word64, _, v => P.read64.lo(v)) ==
      Done{(C.cursor(end), P.Word64{h, l})} : Result<&2, &1, P.Error, B.Cursor & P.Word64>}
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & U32>, P.read32(C.cursor(j)), Done{(C.cursor(end), h)}, hi) :
    {Result.bind(&2, &1, P.Error, B.Cursor & U32, B.Cursor & P.Word64, _, v => P.read64.hi(l, v)) ==
      Done{(C.cursor(end), P.Word64{h, l})} : Result<&2, &1, P.Error, B.Cursor & P.Word64>}
  {==}

def read64_span(+n: U32, +t: Tree.Tree<U32>, +i: U32, +l: U32, +h: U32, +before: String, +after: String, +bound: Nat,
    +room: N.lt(U32.to_nat(n), bound), +wide: N.le(bound, L.pow2(32n)),
    obs: {W.observe(n, t) == (before ++ Lane.lanes(4n, l)) ++ (Lane.lanes(4n, h) ++ after) : String},
    start: {U32.to_nat(i) == String.length(before) : Nat},
    low: N.le(Nat.add(4n, U32.to_nat(i)), U32.to_nat(n)) & Packed.Reads(Lane.lanes(4n, l), t, i)) ->
    {P.read64(C.cursor(Window.at(n, t, i))) == Done{(C.cursor(Window.at(n, t, U32.add(U32.add(i, 4), 4))), P.Word64{h, l})} :
      Result<&2, &1, P.Error, B.Cursor & P.Word64>}:
  (+inside, reads) = low
  +j = U32.add(i, 4)
  pair_read(Window.at(n, t, i), Window.at(n, t, j), Window.at(n, t, U32.add(j, 4)), l, h,
    read32_at(n, t, i, l, bound, room, wide, inside, reads),
    read32(n, t, j, h, before ++ Lane.lanes(4n, l), after, bound, room, wide, obs, end4(i, n, l, before, start, inside)))

def read64(+n: U32, +t: Tree.Tree<U32>, +i: U32, +l: U32, +h: U32, +before: String, +after: String, +bound: Nat,
    +room: N.lt(U32.to_nat(n), bound), +wide: N.le(bound, L.pow2(32n)),
    +obs: {W.observe(n, t) == before ++ (Lane.lanes(4n, l) ++ (Lane.lanes(4n, h) ++ after)) : String},
    +start: {U32.to_nat(i) == String.length(before) : Nat}) ->
    {P.read64(C.cursor(Window.at(n, t, i))) == Done{(C.cursor(Window.at(n, t, U32.add(U32.add(i, 4), 4))), P.Word64{h, l})} :
      Result<&2, &1, P.Error, B.Cursor & P.Word64>}:
  +lo = Lane.lanes(4n, l)
  +hi = Lane.lanes(4n, h) ++ after
  read64_span(n, t, i, l, h, before, after, bound, room, wide,
    (%Equal.sym(String, (before ++ lo) ++ hi, before ++ (lo ++ hi), Packed.append_assoc(before, lo, hi)) : {W.observe(n, t) == _ : String}; obs), start,
    Segment.segment(n, t, before, lo, hi, i, bound, room, wide, obs, start))
