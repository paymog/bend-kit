import Base
import ./huffman.bend as Huff
import ./huffman-stream-proof.bend as Stream
import ./huffman-fold-proof.bend as Fold
import ./huffman-finish-proof.bend as Finish
import ./huffman-write-proof.bend as Write
import ./huffman-observe-proof.bend as Obs
import ./huffman-align-proof.bend as Align
import ./huffman-pad-proof.bend as Pad
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ./frame-encode-flags.bend as Set
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def BitList(xs: List<&2, U32>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{b, t}: Obs.IsBit(b) & BitList(t)

def Acc(+used: Nat, +xs: List<&2, U32>, +p: Nat, +left: Nat) -> Data:
  {Nat.add(used, Nat.add(List.length(&2, U32, xs), p)) == Align.whole(left) : Nat}

def Goal(+xs: List<&2, U32>, +p: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +w: U32, +used: Nat) -> Type:
  Obs.Written(Huff.encode.finish(Fold.fill(xs, Finish.buffer(n, t, i, v, w))), n,
    Obs.observed(n, t, i, used, v, List.append(&2, U32, xs, Pad.ones(p, Nil{}))))

def choose_width(k: Nat, -R: Type, h: MNat.lt(k, 8n), full: {k == 7n : Nat} -> R, short: MNat.lt(k, 7n) -> R) -> R:
  match k:
    case 0n: short({==})
    case 1n: short({==})
    case 2n: short({==})
    case 3n: short({==})
    case 4n: short({==})
    case 5n: short({==})
    case 6n: short({==})
    case 7n: full({==})
    case 8n+j: Empty.absurd(R, MNat.lt_zero(j)(h))

def ne_lt(a: Nat, b: Nat, h: MNat.lt(a, b)) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case k 0n:
      Empty.absurd({Nat.is_eq(k, 0n) == False{} : Bool}, MNat.lt_zero(k)(h))
    case 0n 1n+p: {==}
    case 1n+k 1n+p: ne_lt(k, p, h)

def short_eq(+w: U32, +used: Nat, e: {U32.to_nat(w) == used : Nat}, h: MNat.lt(used, 7n)) -> {U32.is_eq(w, 7) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(w, 7), Nat.is_eq(U32.to_nat(w), 7n), Lemmas.u32_is_eq_nat(w, 7)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(w), used, e) : {Nat.is_eq(_, 7n) == False{} : Bool}
  ne_lt(used, 7n, h)

def short_inc(+w: U32, +used: Nat, +e: {U32.to_nat(w) == used : Nat}, h: MNat.lt(used, 7n)) ->
    {U32.to_nat(U32.add(w, 1)) == 1n+used : Nat}:
  +bound : MNat.lt(1n+U32.to_nat(w), Lemmas.pow2(32n)) = (
    %Equal.sym(Nat, U32.to_nat(w), used, e) : MNat.lt(1n+_, Lemmas.pow2(32n))
    MNat.lt_of_le_of_lt(1n+used, 7n, Lemmas.pow2(32n), MNat.succ_le_of_lt(used, 7n, h), Lemmas.u32_to_nat_lt(7)))
  %e : {U32.to_nat(U32.add(w, 1)) == 1n+_ : Nat}
  Packed.add_one_nat(w, bound)

def emit_short(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +w: U32, +b: U32, short: {U32.is_eq(w, 7) == False{} : Bool}) ->
    {Huff.emit.bit(b, Finish.buffer(n, t, i, v, w)) == Finish.buffer(n, t, i, Obs.step(v, b), U32.add(w, 1)) : Huff.Builder}:
  %Equal.sym(Bool, U32.is_eq(w, 7), False{}, short) :
    {Huff.emit.full(_, Head.buf(n, t), i, Obs.step(v, b), w) == Finish.buffer(n, t, i, Obs.step(v, b), U32.add(w, 1)) : Huff.Builder}
  {==}

def emit_full(+n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +w: U32, +b: U32, width: {w == 7 : U32},
    eq: {Huff.emit.full(True{}, Head.buf(n, t), i, Obs.step(v, b), w) == Finish.buffer(n, Packed.poke(t, i, Obs.step(v, b)), U32.add(i, 1), 0, 0) : Huff.Builder}) ->
    {Huff.emit.bit(b, Finish.buffer(n, t, i, v, w)) == Finish.buffer(n, Packed.poke(t, i, Obs.step(v, b)), U32.add(i, 1), 0, 0) : Huff.Builder}:
  -rhs = Finish.buffer(n, Packed.poke(t, i, Obs.step(v, b)), U32.add(i, 1), 0, 0)
  %Equal.sym(U32, w, 7, width) :
    {Huff.emit.full(U32.is_eq(_, 7), Head.buf(n, t), i, Obs.step(v, b), w) == rhs : Huff.Builder}
  eq

def close_step(+b: U32, +xs: List<&2, U32>, +p: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +w: U32, +used: Nat,
    -next: Huff.Builder, +bits: List<&2, U32>, eq: {Huff.emit.bit(b, Finish.buffer(n, t, i, v, w)) == next : Huff.Builder},
    obs: {Obs.observed(n, t, i, used, v, List.append(&2, U32, Con{b, xs}, Pad.ones(p, Nil{}))) == bits : List<&2, U32>},
    rest: Obs.Written(Huff.encode.finish(Fold.fill(xs, next)), n, bits)) -> Goal(Con{b, xs}, p, n, t, i, v, w, used):
  Obs.rewrite(Huff.encode.finish(Fold.fill(Con{b, xs}, Finish.buffer(n, t, i, v, w))), Huff.encode.finish(Fold.fill(xs, next)), n,
    Obs.observed(n, t, i, used, v, List.append(&2, U32, Con{b, xs}, Pad.ones(p, Nil{}))), bits,
    Equal.cong(Huff.Builder, Bytes.Bytes, s => Huff.encode.finish(Fold.fill(xs, s)), Huff.emit.bit(b, Finish.buffer(n, t, i, v, w)), next, eq), obs, rest)

def small_step(+b: U32, +xs: List<&2, U32>, +p: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +w: U32, +used: Nat, +left: Nat,
    bit: Obs.IsBit(b), align: Acc(used, Con{b, xs}, p, left), +eq: {U32.to_nat(w) == used : Nat}, +short: MNat.lt(used, 7n),
    k: {U32.to_nat(U32.add(w, 1)) == 1n+used : Nat} -> MNat.lt(1n+used, 8n) -> Acc(1n+used, xs, p, left) ->
      Goal(xs, p, n, t, i, Obs.step(v, b), U32.add(w, 1), 1n+used)) -> Goal(Con{b, xs}, p, n, t, i, v, w, used):
  +tail = List.append(&2, U32, xs, Pad.ones(p, Nil{}))
  +lt = MNat.lt_trans(used, 7n, 31n, short, {==})
  close_step(b, xs, p, n, t, i, v, w, used, Finish.buffer(n, t, i, Obs.step(v, b), U32.add(w, 1)),
    Obs.observed(n, t, i, 1n+used, Obs.step(v, b), tail), emit_short(n, t, i, v, w, b, short_eq(w, used, eq, short)),
    Obs.partial(n, t, i, used, v, b, tail, bit, MNat.le_of_lt(used, 31n, lt)),
    k(short_inc(w, used, eq, short), short, Align.advance(used, List.length(&2, U32, xs), p, left, align)))

def large_step(left: Nat, +b: U32, +xs: List<&2, U32>, +p: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +w: U32, +lim: Nat,
    bit: Obs.IsBit(b), align: Acc(7n, Con{b, xs}, p, left), width: {w == 7 : U32},
    +safe: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)), +can: Wire.Canon(n, t), +room: Finish.Room(left, n, i),
    k: @r: Nat -> Finish.Room(r, n, U32.add(i, 1)) -> Acc(0n, xs, p, r) -> Wire.Canon(n, Packed.poke(t, i, Obs.step(v, b))) ->
      Goal(xs, p, n, Packed.poke(t, i, Obs.step(v, b)), U32.add(i, 1), 0, 0, 0n)) -> Goal(Con{b, xs}, p, n, t, i, v, w, 7n):
  match left:
    case 0n:
      +no : {8n+Nat.add(List.length(&2, U32, xs), p) == 0n : Nat} = align
      Empty.absurd(Goal(Con{b, xs}, p, n, t, i, v, w, 7n), Align.head_empty(Nat.add(List.length(&2, U32, xs), p))(no))
    case 1n+ +r:
      +byte = Obs.step(v, b)
      +next = Packed.poke(t, i, byte)
      +j = U32.add(i, 1)
      +tail = List.append(&2, U32, xs, Pad.ones(p, Nil{}))
      +inside = Finish.full_room(r, n, i, room)
      +inc = Write.increment(n, i, inside)
      +len = Wire.length(n, t, lim, can, safe, fits)
      +prefix = Write.prefix(n, t, i, byte, Finish.in_text(n, t, i, inside, len), inc, Write.text(n, t, i, byte, lim, safe, fits, inside, can))
      +bs : {Obs.observed(n, t, i, 7n, v, Con{b, tail}) == Obs.observed(n, next, j, 0n, 0, tail) : List<&2, U32>} =
        Obs.saved(Model.take_s(U32.to_nat(i), Wire.text(n, t)), Model.take_s(U32.to_nat(j), Wire.text(n, next)),
          byte, tail, Stream.emit(7n, v, Con{b, tail}), prefix, Obs.push(7n, v, b, tail, {==}, bit))
      +align2 : Acc(0n, xs, p, r) = Align.eight_cancel(Nat.add(List.length(&2, U32, xs), p), Align.whole(r), align)
      +cn : Wire.Canon(n, next) = Write.canon(n, t, i, byte, lim, safe, fits, inside, can)
      +room2 : Finish.Room(r, n, j) = Finish.next_room(r, n, i, room, inc)
      +effect : {Huff.emit.bit(b, Finish.buffer(n, t, i, v, w)) == Finish.buffer(n, next, j, 0, 0) : Huff.Builder} =
        emit_full(n, t, i, v, w, b, width, Write.store(n, t, i, byte, w, Set.set(n, t, i, byte, inside)))
      result : Goal(Con{b, xs}, p, n, t, i, v, w, 7n) =
        close_step(b, xs, p, n, t, i, v, w, 7n, Finish.buffer(n, next, j, 0, 0), Obs.observed(n, next, j, 0n, 0, tail),
          effect, bs, k(r, room2, align2, cn))
      result

def fill(xs: List<&2, U32>, +p: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, +w: U32, +used: Nat, +left: Nat, +lim: Nat,
    valid: BitList(xs), +align: Acc(used, xs, p, left), +eq: {U32.to_nat(w) == used : Nat}, hu: MNat.lt(used, 8n), +hp: MNat.lt(p, 8n),
    +safe: Wire.Bounded(n, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)), +can: Wire.Canon(n, t), +room: Finish.Room(left, n, i)) -> Goal(xs, p, n, t, i, v, w, used):
  match xs:
    case Nil{}:
      Finish.finish(left, used, p, n, t, i, v, w, lim, safe, fits, can, room, eq, hu, hp, align)
    case Con{+b, +rest}:
      (bit, bits) = valid
      choose_width(used, Obs.IsBit(b) -> BitList(rest) -> Goal(Con{b, rest}, p, n, t, i, v, w, used), hu,
        +full => head => tail => (
          %Equal.sym(Nat, used, 7n, full) : Goal(Con{b, rest}, p, n, t, i, v, w, _)
          large_step(left, b, rest, p, n, t, i, v, w, lim, head,
            (%full : Acc(_, Con{b, rest}, p, left); align),
            Lemmas.u32_to_nat_inj(w, 7, Equal.trans(Nat, U32.to_nat(w), used, 7n, eq, full)), safe, fits, can, room,
            r => after => a => c => fill(rest, p, n, Packed.poke(t, i, Obs.step(v, b)), U32.add(i, 1), 0, 0, 0n, r, lim, tail, a, {==}, {==}, hp, safe, fits, c, after))),
        short => head => tail => small_step(b, rest, p, n, t, i, v, w, used, left, head, align, eq, short,
          step_eq => phase => a => fill(rest, p, n, t, i, Obs.step(v, b), U32.add(w, 1), 1n+used, left, lim, tail, a, step_eq, phase, hp, safe, fits, can, room)))(bit, bits)
