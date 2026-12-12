import Base
import ./archive-frame-link-proof.bend as Link
import ./archive-grow-proof.bend as G
import ./archive-terminal-positions-proof.bend as Pos
import ./encoder-frame-proof.bend as Enc
import ./frame-archive-proof.bend as Frame
import ./frame-budget-order-proof.bend as Order
import ./frame-write-proof.bend as Packed
import ./pax-length-bands-proof.bend as Bands
import ./pax-parser-geometry-proof.bend as Geo
import ./pax-record-bounds-proof.bend as Rec
import ./pax-width-proof.bend as Width
import ./tar.bend as Tar
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def slack(+nl: U32, +top: U32, +cap: U32,
    diff: {U32.sub(cap, top) == 255 : U32}, +ht: {U32.is_le(top, cap) == True{} : Bool}, fit: {U32.is_le(nl, top) == True{} : Bool}) ->
    N.le(Nat.add(U32.to_nat(nl), 18n), U32.to_nat(cap)):
  %L.u32_sub_prefix(cap, top, U32.to_nat(cap), Width.le_nat(top, cap, ht), {==}) : N.le(Nat.add(U32.to_nat(nl), 18n), _)
  %Equal.sym(U32, U32.sub(cap, top), 255, diff) : N.le(Nat.add(U32.to_nat(nl), 18n), Nat.add(U32.to_nat(top), U32.to_nat(_)))
  N.add_le_add(U32.to_nat(nl), 18n, U32.to_nat(top), U32.to_nat(255), Width.le_nat(nl, top, fit), {==})

def name_room(+nl: U32, +cap: U32, +lim: Nat, +hc: N.lt(U32.to_nat(cap), lim), fit: N.le(Nat.add(U32.to_nat(nl), 18n), U32.to_nat(cap))) ->
    N.lt(Nat.add(U32.to_nat(nl), 3n), lim):
  N.lt_of_le_of_lt(Nat.add(U32.to_nat(nl), 3n), U32.to_nat(cap), lim,
    N.le_trans(Nat.add(U32.to_nat(nl), 3n), Nat.add(U32.to_nat(nl), 18n), U32.to_nat(cap), N.add_le_add_left(3n, 18n, U32.to_nat(nl), {==}), fit), hc)

def record_room(+o: U32, +v: U32, +r: Nat, +cap: U32, +lim: Nat, +hc: N.lt(U32.to_nat(cap), lim),
    size: N.le(U32.to_nat(v), U32.to_nat(Tar.pad(v))),
    fit: N.le(Nat.add(U32.to_nat(o), Nat.add(Nat.add(U32.to_nat(512), r), U32.to_nat(Tar.pad(v)))), U32.to_nat(cap))) ->
    N.lt(Nat.add(U32.to_nat(v), 3n), lim):
  +h = Nat.add(U32.to_nat(512), r)
  +pd = U32.to_nat(Tar.pad(v))
  +d3 = Nat.add(U32.to_nat(v), 3n)
  +c = U32.to_nat(cap)
  +small = N.le_trans(3n, U32.to_nat(512), h, {==}, N.le_add_right(U32.to_nat(512), r))
  +ins : N.le(d3, Nat.add(h, pd)) =
    (%N.add_comm(pd, h) : N.le(d3, _); N.add_le_add(U32.to_nat(v), 3n, pd, h, size, small))
  N.lt_of_le_of_lt(d3, c, lim, N.le_trans(d3, Nat.add(U32.to_nat(o), Nat.add(h, pd)), c,
    N.le_trans(d3, Nat.add(h, pd), Nat.add(U32.to_nat(o), Nat.add(h, pd)), ins, N.le_add_left(Nat.add(h, pd), U32.to_nat(o))), fit), hc)

def record_length(+nl: U32, +below: {U32.is_le(nl, 4294967040) == True{} : Bool}, long: {U32.is_lt(100, nl) == True{} : Bool}) ->
    {U32.to_nat(Tar.rec.len(nl)) == Nat.add(Nat.add(U32.to_nat(nl), 7n), U32.to_nat(Tar.digits(Tar.rec.len(nl)))) : Nat}:
  Rec.length_nat(nl, Tar.rec.len(nl), 4294967295, Bands.record_length(nl, long, below), slack(nl, 4294967040, 4294967295, {==}, {==}, below))

def written(+n: U32, +v: U32, length: {U32.to_nat(v) == Nat.add(Nat.add(U32.to_nat(n), 7n), U32.to_nat(Tar.digits(v))) : Nat}) ->
    Geo.WrittenRoom<v, Tar.digits(v), n>:
  +x = U32.to_nat(n)
  +d = U32.to_nat(Tar.digits(v))
  +z = U32.to_nat(v)
  Geo.writer_room(v, Tar.digits(v), n, Geo.delimited_length(x, d, z, Geo.packed_length(x, d, z, length)))

def two(+o: U32, +a: Tree.Tree<U32>, +xh: Tree.Tree<U32>, +v: U32, +record: Tree.Tree<U32>,
    +h: Tree.Tree<U32>, +d: U32, +b: Tree.Tree<U32>, +lim: Nat, +cap: U32, +r: Nat,
    +hu: N.le(lim, L.pow2(32n)), +hc: N.lt(U32.to_nat(cap), lim),
    +body_reserve: {r == Nat.add(Nat.add(U32.to_nat(512), 1024n), U32.to_nat(Tar.pad(d))) : Nat},
    +sd: N.le(U32.to_nat(d), U32.to_nat(Tar.pad(d))),
    +ch: {G.Canon(512, h) == True{} : Bool}, +cd: {G.Canon(d, b) == True{} : Bool},
    ext: Link.Placement<o, a, xh, v, record, r, cap, lim>) ->
    Link.Placement<o, a, xh, v, record, r, cap, lim> &
    Link.Placement<Enc.next(o, v), Packed.frame_tree(o, a, xh, v, record), h, d, b, 1024n, cap, lim> &
    {U32.to_nat(Enc.next(o, v)) == Nat.mul(U32.to_nat(U32.shrn(Enc.next(o, v), 2n)), 4n) : Nat}:
  match ext:
    case Link.Placed{head, finish, end, inside, room, +c, Tuple{+next, Tuple{+aligned, +keep}}, adv, prefix, wh, wb}:
      +m = Enc.next(o, v)
      +t = Packed.frame_tree(o, a, xh, v, record)
      (Link.Placed{head, finish, end, inside, room, c, (next, aligned, keep), adv, prefix, wh, wb},
       Link.placement(m, t, h, d, b, 1024n, cap, lim,
         Frame.prepared(m, t, h, d, b, next, 1024n, cap, lim, c, ch, cd, aligned, {==}, hu, hc, sd,
           Order.body_budget(m, 512, d, 1024n, r, cap, body_reserve, keep))),
       Pos.word_index(m, next, 512n, 128n, aligned, {==}))
