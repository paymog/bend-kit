import Base
import ./json.bend as Json
import ./string-proof.bend as Text
import ./value-model.bend as Model
import ./number-proof.bend as Num
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as LocalBytes
import ../lemmas/array.bend as ArrayModel
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def raw(s: String, w: Json.W) -> Json.W:
  match s:
    case SNil{}:
      w
    case SCon{Chr{c}, t}:
      raw(t, Json.w.put(w, c))

def quoted(s: String, w: Json.W) -> Json.W:
  match s:
    case SNil{}:
      Json.w.put(w, 34)
    case SCon{Chr{c}, t}:
      quoted(t, Json.w.esc.c(c, w))

def peek.pair(+t: ArrayModel.Tree<U32>, +i: U32) -> {(ArrayModel.reify(U32, t), Packed.peek(t, i)) == Bytes.peek(ArrayModel.reify(U32, t), i) : Array<U32> & U32}:
  %ArrayModel.tree_get(U32, t, U32.shrn(i, 2n)) : {(ArrayModel.reify(U32, t), Packed.peek(t, i)) == Bytes.peek.of(Bytes.shift(i), _) : Array<U32> & U32}
  {==}

def from.raw(+s: String, +t: ArrayModel.Tree<U32>, +i: U32, -w: Json.W, h: Packed.Reads(s, t, i)) -> {raw(s, w) == Json.w.bytes.go(String.length(s), Bytes.peek(ArrayModel.reify(U32, t), i), i, w) : Json.W}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +rest}:
      match h:
        case Tuple{e, more}:
          %peek.pair(t, i) : {raw(s, w) == Json.w.bytes.go(String.length(s), _, i, w) : Json.W}
          %Equal.sym(U32, Packed.peek(t, i), c, e) : {raw(s, w) == Json.w.bytes.go(String.length(rest), Bytes.peek(ArrayModel.reify(U32, t), U32.add(i, 1)), U32.add(i, 1), Json.w.put(w, _)) : Json.W}
          from.raw(rest, t, U32.add(i, 1), Json.w.put(w, c), more)

def from.quoted(+s: String, +t: ArrayModel.Tree<U32>, +i: U32, -w: Json.W, h: Packed.Reads(s, t, i)) -> {quoted(s, w) == Json.w.str.go(String.length(s), Bytes.peek(ArrayModel.reify(U32, t), i), i, w) : Json.W}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +rest}:
      match h:
        case Tuple{e, more}:
          %peek.pair(t, i) : {quoted(s, w) == Json.w.str.go(String.length(s), _, i, w) : Json.W}
          %Equal.sym(U32, Packed.peek(t, i), c, e) : {quoted(s, w) == Json.w.str.go(String.length(rest), Bytes.peek(ArrayModel.reify(U32, t), U32.add(i, 1)), U32.add(i, 1), Json.w.esc.c(_, w)) : Json.W}
          from.quoted(rest, t, U32.add(i, 1), Json.w.esc.c(c, w), more)

def len.mask(+s: String) -> {String.length(Packed.mask(s)) == String.length(s) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, +t}:
      %len.mask(t) : {String.length(Packed.mask(s)) == 1n+_ : Nat}
      {==}

# The array model states its bridges against the checkout's bytes module.
# Replay the shared packing loops across the hub import used by Json.Val.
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

def raw.bridge(+s: String, -w: Json.W, +limit: Nat, +h: MNat.lt(Nat.add(String.length(s), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {raw(Packed.mask(s), w) == Json.w.bytes(Bytes.from_string(s), w) : Json.W}:
  %canonical(s) : {raw(Packed.mask(s), w) == Json.w.bytes(_, w) : Json.W}
  %len.canonical(s, limit, h, hu) : {raw(Packed.mask(s), w) == Json.w.bytes.go(_, Bytes.peek(ArrayModel.reify(U32, Packed.from_string(s)), 0), 0, w) : Json.W}
  %len.mask(s) : {raw(Packed.mask(s), w) == Json.w.bytes.go(_, Bytes.peek(ArrayModel.reify(U32, Packed.from_string(s)), 0), 0, w) : Json.W}
  from.raw(Packed.mask(s), Packed.from_string(s), 0, w, Packed.canonical_reads(s, SNil{}, limit, h, hu))

def quoted.bridge(+s: String, -w: Json.W, +limit: Nat, +h: MNat.lt(Nat.add(String.length(s), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {quoted(Packed.mask(s), Json.w.put(w, 34)) == Json.w.str(Bytes.from_string(s), w) : Json.W}:
  %canonical(s) : {quoted(Packed.mask(s), Json.w.put(w, 34)) == Json.w.str(_, w) : Json.W}
  %len.canonical(s, limit, h, hu) : {quoted(Packed.mask(s), Json.w.put(w, 34)) == Json.w.str.go(_, Bytes.peek(ArrayModel.reify(U32, Packed.from_string(s)), 0), 0, Json.w.put(w, 34)) : Json.W}
  %len.mask(s) : {quoted(Packed.mask(s), Json.w.put(w, 34)) == Json.w.str.go(_, Bytes.peek(ArrayModel.reify(U32, Packed.from_string(s)), 0), 0, Json.w.put(w, 34)) : Json.W}
  from.quoted(Packed.mask(s), Packed.from_string(s), 0, Json.w.put(w, 34), Packed.canonical_reads(s, SNil{}, limit, h, hu))

def feed(xs: List<&2, U32>, w: Json.W) -> Json.W:
  match xs:
    case Nil{}:
      w
    case c <> tail:
      feed(tail, Json.w.put(w, c))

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

def raw.feed(+xs: List<&2, U32>, +tail: List<&2, U32>, -w: Json.W) -> {feed(Num.joining(xs, tail), w) == feed(tail, raw(Model.byte.text(xs), w)) : Json.W}:
  match xs:
    case Nil{}:
      {==}
    case c <> t:
      raw.feed(t, tail, Json.w.put(w, c))

def control.feed(hex: Bool, code: U32, +c: U32, +t: List<&2, U32>, -w: Json.W) -> {feed(t, Json.w.ctl(hex, code, c, w)) == feed(Text.emit.control.of(hex, code, c, t), w) : Json.W}:
  match hex:
    case True{}:
      {==}
    case False{}:
      {==}

def escape.feed(r: Json.Escape, +c: U32, +t: List<&2, U32>, -w: Json.W) -> {feed(t, Json.w.esc.of(r, c, w)) == feed(Text.emit.of(r, c, t), w) : Json.W}:
  match r:
    case Json.Quote{}:
      {==}
    case Json.Backslash{}:
      {==}
    case Json.Raw{}:
      {==}
    case Json.Control{}:
      +code = Json.escape.control.code(c)
      control.feed(U32.is_eq(code, 117), code, c, t, w)

def quoted.feed(+xs: List<&2, U32>, +tail: List<&2, U32>, -w: Json.W) -> {feed(Text.quoted.body(xs, tail), w) == feed(tail, quoted(Model.byte.text(xs), w)) : Json.W}:
  match xs:
    case Nil{}:
      {==}
    case +c <> +t:
      %escape.feed(Json.escape.role(c), c, Text.quoted.body(t, tail), w) : {_ == feed(tail, quoted(Model.byte.text(xs), w)) : Json.W}
      quoted.feed(t, tail, Json.w.esc.c(c, w))

def number.output(+xs: List<&2, U32>, +tail: List<&2, U32>, -w: Json.W, +limit: Nat, upper: MNat.le(limit, Lemmas.pow2(32n)), h: Model.octets(xs), fit: MNat.lt(Nat.add(String.length(Model.byte.text(xs)), 3n), limit)) -> {feed(Num.joining(xs, tail), w) == feed(tail, Json.w.bytes(Model.pack(xs), w)) : Json.W}:
  +s = Model.byte.text(xs)
  %raw.bridge(s, w, limit, fit, upper) : {feed(Num.joining(xs, tail), w) == feed(tail, _) : Json.W}
  %Equal.sym(String, Packed.mask(s), s, mask.octets(xs, h)) : {feed(Num.joining(xs, tail), w) == feed(tail, raw(_, w)) : Json.W}
  raw.feed(xs, tail, w)

def string.output(+xs: List<&2, U32>, +tail: List<&2, U32>, -w: Json.W, +limit: Nat, upper: MNat.le(limit, Lemmas.pow2(32n)), h: Model.octets(xs), fit: MNat.lt(Nat.add(String.length(Model.byte.text(xs)), 3n), limit)) -> {feed(Text.quoted(xs, tail), w) == feed(tail, Json.w.str(Model.pack(xs), w)) : Json.W}:
  +s = Model.byte.text(xs)
  %quoted.bridge(s, w, limit, fit, upper) : {feed(Text.quoted(xs, tail), w) == feed(tail, _) : Json.W}
  %Equal.sym(String, Packed.mask(s), s, mask.octets(xs, h)) : {feed(Text.quoted(xs, tail), w) == feed(tail, quoted(_, Json.w.put(w, 34))) : Json.W}
  quoted.feed(xs, tail, Json.w.put(w, 34))
