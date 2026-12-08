import Base
import ./cbor.bend as Cbor
import ./model.bend as Model
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as LocalBytes
import ../lemmas/array.bend as ArrayModel
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# The writer after each octet of a list.
def feed(xs: List<&2, U32>, w: Cbor.W) -> Cbor.W:
  match xs:
    case Nil{}:
      w
    case c <> tail:
      feed(tail, Cbor.w.put(w, c))

def raw(s: String, w: Cbor.W) -> Cbor.W:
  match s:
    case SNil{}:
      w
    case SCon{Chr{c}, t}:
      raw(t, Cbor.w.put(w, c))

def peek.pair(+t: ArrayModel.Tree<U32>, +i: U32) -> {(ArrayModel.reify(U32, t), Packed.peek(t, i)) == Bytes.peek(ArrayModel.reify(U32, t), i) : Array<U32> & U32}:
  %ArrayModel.tree_get(U32, t, U32.shrn(i, 2n)) : {(ArrayModel.reify(U32, t), Packed.peek(t, i)) == Bytes.peek.of(Bytes.shift(i), _) : Array<U32> & U32}
  {==}

def from.raw(+s: String, +t: ArrayModel.Tree<U32>, +i: U32, -w: Cbor.W, h: Packed.Reads(s, t, i)) -> {raw(s, w) == Cbor.raw.bytes.go(String.length(s), Bytes.peek(ArrayModel.reify(U32, t), i), i, w) : Cbor.W}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +rest}:
      match h:
        case Tuple{e, more}:
          %peek.pair(t, i) : {raw(s, w) == Cbor.raw.bytes.go(String.length(s), _, i, w) : Cbor.W}
          %Equal.sym(U32, Packed.peek(t, i), c, e) : {raw(s, w) == Cbor.raw.bytes.go(String.length(rest), Bytes.peek(ArrayModel.reify(U32, t), U32.add(i, 1)), U32.add(i, 1), Cbor.w.put(w, _)) : Cbor.W}
          from.raw(rest, t, U32.add(i, 1), Cbor.w.put(w, c), more)

# The decoder's copy loop writes the octets it reads, and hands the array back.
def from.span(+s: String, +t: ArrayModel.Tree<U32>, +i: U32, -w: Cbor.W, h: Packed.Reads(s, t, i)) -> {(ArrayModel.reify(U32, t), raw(s, w)) == Cbor.w.span.go(String.length(s), Bytes.peek(ArrayModel.reify(U32, t), i), i, w) : Array<U32> & Cbor.W}:
  match s:
    case SNil{}:
      %peek.pair(t, i) : {(ArrayModel.reify(U32, t), w) == Cbor.w.span.go(0n, _, i, w) : Array<U32> & Cbor.W}
      {==}
    case SCon{Chr{+c}, +rest}:
      match h:
        case Tuple{e, more}:
          %peek.pair(t, i) : {(ArrayModel.reify(U32, t), raw(s, w)) == Cbor.w.span.go(String.length(s), _, i, w) : Array<U32> & Cbor.W}
          %Equal.sym(U32, Packed.peek(t, i), c, e) : {(ArrayModel.reify(U32, t), raw(s, w)) == Cbor.w.span.go(String.length(rest), Bytes.peek(ArrayModel.reify(U32, t), U32.add(i, 1)), U32.add(i, 1), Cbor.w.put(w, _)) : Array<U32> & Cbor.W}
          from.span(rest, t, U32.add(i, 1), Cbor.w.put(w, c), more)

def len.mask(+s: String) -> {String.length(Packed.mask(s)) == String.length(s) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, +t}:
      %len.mask(t) : {String.length(Packed.mask(s)) == 1n+_ : Nat}
      {==}

# The array model states its bridges against the checkout's bytes module.
# Replay the shared packing loops across the hub import used by Cbor.Val.
def count.same(s: String, +n: U32) -> {LocalBytes.count(s, n) == Bytes.count(s, n) : U32}:
  match s:
    case SNil{}:
      {==}
    case SCon{c, t}:
      count.same(t, U32.add(n, 1))

def depth.same(f: Nat, more: Bool, +words: U32, +d: Nat, +cap: U32) -> {LocalBytes.depth.go(f, more, words, d, cap) == Bytes.depth.go(f, more, words, d, cap) : Nat}:
  match f more:
    case 0n _:
      {==}
    case 1n+p False{}:
      {==}
    case 1n+p True{}:
      depth.same(p, U32.is_lt(U32.mul(cap, 2), words), words, 1n+d, U32.mul(cap, 2))

def flush.same(full: Bool, -a: Array<U32>, +k: U32, +w: U32) -> {LocalBytes.flush(full, a, k, w) == Bytes.flush(full, a, k, w) : Array<U32>}:
  match full:
    case True{}:
      {==}
    case False{}:
      {==}

def pack.same(s: String, a: Array<U32>, +i: U32, +w: U32) -> {LocalBytes.from.go(s, a, i, w) == Bytes.from.go(s, a, i, w) : Array<U32>}:
  match s:
    case SNil{}:
      +r = U32.and(i, 3)
      flush.same(U32.is_ne(r, 0), a, U32.shrn(i, 2n), U32.shrn(w, U32.to_nat(U32.mul(U32.and(U32.sub(4, r), 3), 8))))
    case SCon{Chr{+c}, t}:
      +w2 = U32.or(U32.shrn(w, 8n), U32.shln(Bytes.b8(c), 24n))
      +k = U32.shrn(i, 2n)
      +full = U32.is_eq(U32.and(i, 3), 3)
      +n = U32.add(i, 1)
      +carry = Bool.pick(U32, full, 0, w2)
      %flush.same(full, a, k, w2) : {LocalBytes.from.go(t, LocalBytes.flush(full, a, k, w2), n, carry) == Bytes.from.go(t, _, n, carry) : Array<U32>}
      pack.same(t, LocalBytes.flush(full, a, k, w2), n, carry)

def canonical(+s: String) -> {Bytes.Bytes{LocalBytes.count(s, 0), ArrayModel.reify(U32, Packed.from_string(s))} == Bytes.from_string(s) : Bytes.Bytes}:
  +n = LocalBytes.count(s, 0)
  +words = Bytes.words(n)
  +d = LocalBytes.depth(words)
  +t = Packed.fresh(d)
  %count.same(s, 0) : {Bytes.Bytes{n, ArrayModel.reify(U32, Packed.from_string(s))} == Bytes.Bytes{_, Bytes.from.go(s, Bytes.alloc(_), 0, 0)} : Bytes.Bytes}
  %depth.same(32n, U32.is_lt(1, words), words, 0n, 1) : {Bytes.Bytes{n, ArrayModel.reify(U32, Packed.from_string(s))} == Bytes.Bytes{n, Bytes.from.go(s, Array.new(U32, _, 0), 0, 0)} : Bytes.Bytes}
  %Packed.fresh_bridge(d) : {Bytes.Bytes{n, ArrayModel.reify(U32, Packed.from_string(s))} == Bytes.Bytes{n, Bytes.from.go(s, _, 0, 0)} : Bytes.Bytes}
  %pack.same(s, ArrayModel.reify(U32, t), 0, 0) : {Bytes.Bytes{n, ArrayModel.reify(U32, Packed.from_string(s))} == Bytes.Bytes{n, _} : Bytes.Bytes}
  %Packed.from.go_bridge(s, t, 0, 0) : {Bytes.Bytes{n, _} == Bytes.Bytes{n, LocalBytes.from.go(s, ArrayModel.reify(U32, t), 0, 0)} : Bytes.Bytes}
  {==}

def len.canonical(+s: String, +limit: Nat, h: MNat.lt(Nat.add(String.length(s), 3n), limit), hu: MNat.le(limit, Lemmas.pow2(32n))) -> {String.length(s) == U32.to_nat(LocalBytes.count(s, 0)) : Nat}:
  Equal.sym(Nat, U32.to_nat(LocalBytes.count(s, 0)), String.length(s), Packed.canonical_length(s, limit, h, hu))

def mask.octets(+xs: List<&2, U32>, h: Model.octets(xs)) -> {Packed.mask(Model.byte.text(xs)) == Model.byte.text(xs) : String}:
  match xs:
    case Nil{}:
      {==}
    case +c <> +t:
      match h:
        case Tuple{e, more}:
          %e : {Packed.mask(Model.byte.text(xs)) == SCon{Chr{_}, Model.byte.text(t)} : String}
          %mask.octets(t, more) : {Packed.mask(Model.byte.text(xs)) == SCon{Chr{Bytes.b8(c)}, _} : String}
          {==}

def feed.cat(+xs: List<&2, U32>, +tail: List<&2, U32>, -w: Cbor.W) -> {feed(List.append(&2, U32, xs, tail), w) == feed(tail, feed(xs, w)) : Cbor.W}:
  match xs:
    case Nil{}:
      {==}
    case c <> t:
      feed.cat(t, tail, Cbor.w.put(w, c))

def raw.nil(+xs: List<&2, U32>, -w: Cbor.W) -> {raw(Model.byte.text(xs), w) == feed(xs, w) : Cbor.W}:
  match xs:
    case Nil{}:
      {==}
    case c <> t:
      raw.nil(t, Cbor.w.put(w, c))

# Writing a canonical payload writes its octets.
def raw.bridge(+xs: List<&2, U32>, -w: Cbor.W, +limit: Nat, +h: MNat.lt(Nat.add(String.length(Model.byte.text(xs)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), octs: Model.octets(xs)) -> {Cbor.raw.bytes(Model.pack(xs), w) == feed(xs, w) : Cbor.W}:
  +s = Model.byte.text(xs)
  +T = Packed.from_string(s)
  reads : Packed.Reads(s, T, 0) = (%mask.octets(xs, octs) : Packed.Reads(_, T, 0); Packed.canonical_reads(s, SNil{}, limit, h, hu))
  %canonical(s) : {Cbor.raw.bytes(_, w) == feed(xs, w) : Cbor.W}
  %len.canonical(s, limit, h, hu) : {Cbor.raw.bytes.go(_, Bytes.peek(ArrayModel.reify(U32, T), 0), 0, w) == feed(xs, w) : Cbor.W}
  %raw.nil(xs, w) : {Cbor.raw.bytes.go(String.length(s), Bytes.peek(ArrayModel.reify(U32, T), 0), 0, w) == _ : Cbor.W}
  Equal.sym(Cbor.W, raw(s, w), Cbor.raw.bytes.go(String.length(s), Bytes.peek(ArrayModel.reify(U32, T), 0), 0, w), from.raw(s, T, 0, w, reads))
