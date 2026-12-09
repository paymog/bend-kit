import Base
import ../bits/field-proof.bend as Field
import ./model.bend as R
import ./codec-proof.bend as Codec
import ./payload-proof.bend as Payload
import ../lemmas/array.bend as Tree
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/hub-proof.bend as Hub
import ../bytes/word-proof.bend as Word
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Tag, low deadline word, high deadline word, then one padding word.
def header(+lo: U32, +hi: U32) -> Tree.Tree<U32>:
  Tree.Node{Tree.Node{Tree.Leaf{1}, Tree.Leaf{lo}}, Tree.Node{Tree.Leaf{hi}, Tree.Leaf{0}}}

def header.exact(+lo: U32, +hi: U32) ->
    {Bytes.set.u32le(Bytes.set.u32le(Bytes.set.u32le(Bytes.new(12), 0, 1), 4, lo), 8, hi) ==
      Bytes.Bytes{12, Tree.reify(U32, header(lo, hi))} : Bytes.Bytes}:
  %Codec.put.word.exact(0, lo) : {Bytes.set.u32le(Bytes.set.u32le(Bytes.set.u32le(Bytes.new(12), 0, 1), 4, lo), 8, hi) == Bytes.Bytes{12, Tree.reify(U32, header(_, hi))} : Bytes.Bytes}
  %Codec.put.word.exact(0, hi) : {Bytes.set.u32le(Bytes.set.u32le(Bytes.set.u32le(Bytes.new(12), 0, 1), 4, lo), 8, hi) == Bytes.Bytes{12, Tree.reify(U32, header(Codec.put.word(0, lo), _))} : Bytes.Bytes}
  {==}

def header.canonical(+lo: U32, +hi: U32) -> {Local.canonical(Local.Bytes{12, Tree.reify(U32, header(lo, hi))}) == True{} : Bool}:
  %Equal.sym(U32, U32.shrn(lo, 32n), 0, Field.shrn_shrn_zero(0n, 32n, lo, {==})) :
    {Bool.and(U32.is_eq(_, 0), Bool.and(U32.is_eq(U32.shrn(hi, 32n), 0), True{})) == True{} : Bool}
  %Equal.sym(U32, U32.shrn(hi, 32n), 0, Field.shrn_shrn_zero(0n, 32n, hi, {==})) :
    {Bool.and(U32.is_eq(_, 0), True{}) == True{} : Bool}
  {==}

def read.word(+n: U32, +t: Tree.Tree<U32>, +at: U32, +w: U32,
    f: {Bytes.fits(n, at, 4) == True{} : Bool},
    ed: {Packed.peek(t, U32.sub(U32.add(at, 4), 1)) == Word.read(w, 3n) : U32},
    ec: {Packed.peek(t, Bytes.step(False{}, U32.sub(U32.add(at, 4), 1))) == Word.read(w, 2n) : U32},
    eb: {Packed.peek(t, Bytes.step(False{}, Bytes.step(False{}, U32.sub(U32.add(at, 4), 1)))) == Word.read(w, 1n) : U32},
    ea: {Packed.peek(t, Bytes.step(False{}, Bytes.step(False{}, Bytes.step(False{}, U32.sub(U32.add(at, 4), 1))))) == Word.read(w, 0n) : U32}) ->
    {Bytes.get.u32le(Bytes.Bytes{n, Tree.reify(U32, t)}, at) == (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{w}) : Bytes.Bytes & Maybe<&2, U32>}:
  -b : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
  %Codec.get.word.exact(w) : {Bytes.get.u32le(b, at) == (b, Some{_}) : Bytes.Bytes & Maybe<&2, U32>}
  Hub.u32le.lanes(n, t, at, Word.read(w, 0n), Word.read(w, 1n), Word.read(w, 2n), Word.read(w, 3n), f, ed, ec, eb, ea)

def fits(+n: U32, +at: U32, h: N.le(Nat.add(U32.to_nat(at), 4n), U32.to_nat(n))) -> {Bytes.fits(n, at, 4) == True{} : Bool}:
  %Equal.sym(Bool, Bytes.fits(n, at, 4), Nat.is_le(Nat.add(U32.to_nat(at), 4n), U32.to_nat(n)), L.u32_fits_nat(n, at, 4)) : {_ == True{} : Bool}
  h

def decode.read(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +lo: U32, +hi: U32, +n: U32, +t: Tree.Tree<U32>, -p: Bytes.Bytes,
    ok: N.le(12n, U32.to_nat(n)),
    e0: {Bytes.get.u32le(Bytes.Bytes{n, Tree.reify(U32, t)}, 0) == (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{1}) : Bytes.Bytes & Maybe<&2, U32>},
    e4: {Bytes.get.u32le(Bytes.Bytes{n, Tree.reify(U32, t)}, 4) == (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{lo}) : Bytes.Bytes & Maybe<&2, U32>},
    e8: {Bytes.get.u32le(Bytes.Bytes{n, Tree.reify(U32, t)}, 8) == (Bytes.Bytes{n, Tree.reify(U32, t)}, Some{hi}) : Bytes.Bytes & Maybe<&2, U32>},
    ep: {Bytes.snd(Bytes.slice(Bytes.Bytes{n, Tree.reify(U32, t)}, 12, U32.sub(n, 12))) == p : Bytes.Bytes}) ->
    {R.decode(~A, ~pdec, Bytes.Bytes{n, Tree.reify(U32, t)}) == R.decode.payload(A, pdec(p), Codec.nat.join(R.W(), lo, hi)) : Maybe<&2, R.Op<A>>}:
  -b : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
  -out = R.decode.payload(A, pdec(p), Codec.nat.join(R.W(), lo, hi))
  +guard : {U32.is_ge(n, 12) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_ge(n, 12), Nat.is_le(12n, U32.to_nat(n)), L.u32_ge_le(n, 12)) : {_ == True{} : Bool}; ok)
  %Equal.sym(Bool, U32.is_ge(n, 12), True{}, guard) : {R.decode.len(~A, ~pdec, _, n, b) == out : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.get.u32le(b, 0), (b, Some{1}), e0) :
    {R.decode.tag(~A, ~pdec, n, R.get.u32(_)) == out : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.get.u32le(b, 4), (b, Some{lo}), e4) :
    {R.decode.a(~A, ~pdec, 1, n, R.get.lo(4, _)) == out : Maybe<&2, R.Op<A>>}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.get.u32le(b, 8), (b, Some{hi}), e8) :
    {R.decode.a(~A, ~pdec, 1, n, R.get.hi(lo, _)) == out : Maybe<&2, R.Op<A>>}
  %ep : {R.decode.payload(A, pdec(Bytes.snd(Bytes.slice(b, 12, U32.sub(n, 12)))), Codec.nat.join(R.W(), lo, hi)) == R.decode.payload(A, pdec(_), Codec.nat.join(R.W(), lo, hi)) : Maybe<&2, R.Op<A>>}
  {==}

def decode.packed.proof(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +lo: U32, +hi: U32, +lb: U32, +b: Tree.Tree<U32>,
    +limit: Nat, +hs: N.lt(Nat.add(Nat.add(12n, U32.to_nat(lb)), 3n), limit), +hu: N.le(limit, L.pow2(32n)),
    +hb: {Local.canonical(Local.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool},
    facts: Payload.AppendFacts(12, header(lo, hi), lb, b)) ->
    {R.decode(~A, ~pdec, Bytes.append(Bytes.Bytes{12, Tree.reify(U32, header(lo, hi))}, Bytes.Bytes{lb, Tree.reify(U32, b)})) ==
      R.decode.payload(A, pdec(Bytes.Bytes{lb, Tree.reify(U32, b)}), Codec.nat.join(R.W(), lo, hi)) : Maybe<&2, R.Op<A>>}:
  (+et, +hc) = facts
  +a = header(lo, hi)
  +n = U32.add(12, lb)
  +t = Packed.append(12, a, lb, b)
  +ha = header.canonical(lo, hi)
  +nn = Nat.add(12n, U32.to_nat(lb))
  +en = Payload.append.length(12, lb, limit, hs, hu)
  +min : N.le(12n, U32.to_nat(n)) = (%Equal.sym(Nat, U32.to_nat(n), nn, en) : N.le(12n, _); N.le_add_right(12n, U32.to_nat(lb)))
  +e0 = read.word(n, t, 0, 1, fits(n, 0, N.le_trans(4n, 12n, U32.to_nat(n), {==}, min)),
    Payload.peek.append.left(12, a, lb, b, 3, ha, limit, hs, hu, {==}, (et, hc)),
    Payload.peek.append.left(12, a, lb, b, 2, ha, limit, hs, hu, {==}, (et, hc)),
    Payload.peek.append.left(12, a, lb, b, 1, ha, limit, hs, hu, {==}, (et, hc)),
    Payload.peek.append.left(12, a, lb, b, 0, ha, limit, hs, hu, {==}, (et, hc)))
  +e4 = read.word(n, t, 4, lo, fits(n, 4, N.le_trans(8n, 12n, U32.to_nat(n), {==}, min)),
    Payload.peek.append.left(12, a, lb, b, 7, ha, limit, hs, hu, {==}, (et, hc)),
    Payload.peek.append.left(12, a, lb, b, 6, ha, limit, hs, hu, {==}, (et, hc)),
    Payload.peek.append.left(12, a, lb, b, 5, ha, limit, hs, hu, {==}, (et, hc)),
    Payload.peek.append.left(12, a, lb, b, 4, ha, limit, hs, hu, {==}, (et, hc)))
  +e8 = read.word(n, t, 8, hi, fits(n, 8, min),
    Payload.peek.append.left(12, a, lb, b, 11, ha, limit, hs, hu, {==}, (et, hc)),
    Payload.peek.append.left(12, a, lb, b, 10, ha, limit, hs, hu, {==}, (et, hc)),
    Payload.peek.append.left(12, a, lb, b, 9, ha, limit, hs, hu, {==}, (et, hc)),
    Payload.peek.append.left(12, a, lb, b, 8, ha, limit, hs, hu, {==}, (et, hc)))
  -a0 : Bytes.Bytes = Bytes.Bytes{12, Tree.reify(U32, a)}
  -p : Bytes.Bytes = Bytes.Bytes{lb, Tree.reify(U32, b)}
  -raw : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
  -out = R.decode.payload(A, pdec(p), Codec.nat.join(R.W(), lo, hi))
  +bridge = Hub.append_bridge(12, a, lb, b)
  +ep : {Bytes.snd(Bytes.slice(raw, 12, U32.sub(n, 12))) == p : Bytes.Bytes} =
    (%bridge : {Bytes.snd(Bytes.slice(_, 12, U32.sub(n, 12))) == p : Bytes.Bytes}
     Payload.payload.slice.hub(12, a, lb, b, ha, hb, limit, hs, hu))
  %Equal.sym(Bytes.Bytes, Bytes.append(a0, p), raw, bridge) : {R.decode(~A, ~pdec, _) == out : Maybe<&2, R.Op<A>>}
  decode.read(~A, ~pdec, lo, hi, n, t, p, min, e0, e4, e8, ep)

def decode.packed(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +lo: U32, +hi: U32, +lb: U32, +b: Tree.Tree<U32>,
    +limit: Nat, +hs: N.lt(Nat.add(Nat.add(12n, U32.to_nat(lb)), 3n), limit), +hu: N.le(limit, L.pow2(32n)),
    +hb: {Local.canonical(Local.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool}) ->
    {R.decode(~A, ~pdec, Bytes.append(Bytes.Bytes{12, Tree.reify(U32, header(lo, hi))}, Bytes.Bytes{lb, Tree.reify(U32, b)})) ==
      R.decode.payload(A, pdec(Bytes.Bytes{lb, Tree.reify(U32, b)}), Codec.nat.join(R.W(), lo, hi)) : Maybe<&2, R.Op<A>>}:
  decode.packed.proof(~A, ~pdec, lo, hi, lb, b, limit, hs, hu, hb,
    Buffer.append_tree(12, header(lo, hi), lb, b, header.canonical(lo, hi), hb, limit, hs, hu))

def decode.round.tree(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +d: Nat, +x: A, +lb: U32, +b: Tree.Tree<U32>,
    +limit: Nat, hs: N.lt(Nat.add(Nat.add(12n, U32.to_nat(lb)), 3n), limit), hu: N.le(limit, L.pow2(32n)),
    hb: {Local.canonical(Local.Bytes{lb, Tree.reify(U32, b)}) == True{} : Bool},
    hd: Codec.nat.representable(R.W(), d), ex: {pdec(Bytes.Bytes{lb, Tree.reify(U32, b)}) == Some{x} : Maybe<&2, A>}) ->
    {R.decode(~A, ~pdec, Bytes.append(R.put.u64(Bytes.set.u32le(Bytes.new(12), 0, 1), 4, d), Bytes.Bytes{lb, Tree.reify(U32, b)})) ==
      Some{R.Enqueue{d, x}} : Maybe<&2, R.Op<A>>}:
  +lo = U32.from_nat(Nat.mod(d, R.W()))
  +hi = U32.from_nat(Nat.div(d, R.W()))
  -p : Bytes.Bytes = Bytes.Bytes{lb, Tree.reify(U32, b)}
  %Equal.sym(Bytes.Bytes, R.put.u64(Bytes.set.u32le(Bytes.new(12), 0, 1), 4, d), Bytes.Bytes{12, Tree.reify(U32, header(lo, hi))}, header.exact(lo, hi)) :
    {R.decode(~A, ~pdec, Bytes.append(_, p)) == Some{R.Enqueue{d, x}} : Maybe<&2, R.Op<A>>}
  %Codec.nat.join.words(R.W(), d, hd) :
    {R.decode(~A, ~pdec, Bytes.append(Bytes.Bytes{12, Tree.reify(U32, header(lo, hi))}, p)) == Some{R.Enqueue{_, x}} : Maybe<&2, R.Op<A>>}
  %ex : {R.decode(~A, ~pdec, Bytes.append(Bytes.Bytes{12, Tree.reify(U32, header(lo, hi))}, p)) == R.decode.payload(A, _, Codec.nat.join(R.W(), lo, hi)) : Maybe<&2, R.Op<A>>}
  decode.packed(~A, ~pdec, lo, hi, lb, b, limit, hs, hu, hb)

def payload.rep(p: Bytes.Bytes, +limit: Nat) -> Type:
  Bytes.Bytes{+len, buf} = p
  {Local.canonical(Local.Bytes{len, buf}) == True{} : Bool} & N.lt(Nat.add(Nat.add(12n, U32.to_nat(len)), 3n), limit)

def round.snapshot(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +d: Nat, +x: A, +lb: U32, -a: Array<U32>, +limit: Nat,
    hu: N.le(limit, L.pow2(32n)), hd: Codec.nat.representable(R.W(), d),
    hp: payload.rep(Bytes.Bytes{lb, a}, limit), ex: {pdec(Bytes.Bytes{lb, a}) == Some{x} : Maybe<&2, A>},
    snap: Tree.Snapshot(U32, a)) ->
    {R.decode(~A, ~pdec, Bytes.append(R.put.u64(Bytes.set.u32le(Bytes.new(12), 0, 1), 4, d), Bytes.Bytes{lb, a})) ==
      Some{R.Enqueue{d, x}} : Maybe<&2, R.Op<A>>}:
  match hp snap:
    case Tuple{hc, hs} Tuple{+t, Tuple{+e, u}}:
      %e : {R.decode(~A, ~pdec, Bytes.append(R.put.u64(Bytes.set.u32le(Bytes.new(12), 0, 1), 4, d), Bytes.Bytes{lb, _})) ==
        Some{R.Enqueue{d, x}} : Maybe<&2, R.Op<A>>}
      decode.round.tree(~A, ~pdec, d, x, lb, t, limit, hs, hu,
        (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, e) : {Local.canonical(Local.Bytes{lb, _}) == True{} : Bool}; hc),
        hd,
        (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, e) : {pdec(Bytes.Bytes{lb, _}) == Some{x} : Maybe<&2, A>}; ex))

def round.bytes(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +d: Nat, +x: A, p: Bytes.Bytes, +limit: Nat,
    hu: N.le(limit, L.pow2(32n)), hd: Codec.nat.representable(R.W(), d),
    hp: payload.rep(p, limit), ex: {pdec(p) == Some{x} : Maybe<&2, A>}) ->
    {R.decode(~A, ~pdec, Bytes.append(R.put.u64(Bytes.set.u32le(Bytes.new(12), 0, 1), 4, d), p)) ==
      Some{R.Enqueue{d, x}} : Maybe<&2, R.Op<A>>}:
  match p:
    case Bytes.Bytes{+lb, a}:
      round.snapshot(~A, ~pdec, d, x, lb, a, limit, hu, hd, hp, ex, Tree.snapshot(U32, a))

def round(~A: Data, ~penc: A -> Bytes.Bytes, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +d: Nat, +x: A, +limit: Nat,
    hu: N.le(limit, L.pow2(32n)), hd: Codec.nat.representable(R.W(), d),
    hp: payload.rep(penc(x), limit), ex: {pdec(penc(x)) == Some{x} : Maybe<&2, A>}) ->
    {R.decode(~A, ~pdec, R.encode(~A, ~penc, R.Enqueue{d, x})) == Some{R.Enqueue{d, x}} : Maybe<&2, R.Op<A>>}:
  round.bytes(~A, ~pdec, d, x, penc(x), limit, hu, hd, hp, ex)

type Rep<+d: Nat, -p: Bytes.Bytes, +limit: Nat> is Type:
  Rep{deadline: Codec.nat.representable(R.W(), d), bytes: payload.rep(p, limit)}

def round.rep(~A: Data, ~penc: A -> Bytes.Bytes, ~pdec: Bytes.Bytes -> Maybe<&2, A>, +d: Nat, +x: A, +limit: Nat,
    hu: N.le(limit, L.pow2(32n)), rep: Rep<d, penc(x), limit>, ex: {pdec(penc(x)) == Some{x} : Maybe<&2, A>}) ->
    {R.decode(~A, ~pdec, R.encode(~A, ~penc, R.Enqueue{d, x})) == Some{R.Enqueue{d, x}} : Maybe<&2, R.Op<A>>}:
  Rep{hd, hp} = rep
  round(~A, ~penc, ~pdec, d, x, limit, hu, hd, hp, ex)
