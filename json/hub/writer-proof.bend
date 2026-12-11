# Generated from json/writer-proof.bend by python3 scripts/gen-hub-proof.py.
import Base
import bend-kit-json@0.7.3.3/json.bend as Json
import ../../lemmas/array.bend as ArrayModel
import ../../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../writer-proof.bend as Shared
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ../number-proof.bend as Num
import ../value-model.bend as Model
import ./string-proof.bend as Text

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

def from.raw(+s: String, +t: ArrayModel.Tree<U32>, +i: U32, -w: Json.W, h: Packed.Reads(s, t, i)) -> {raw(s, w) == Json.w.bytes.go(String.length(s), Bytes.peek(ArrayModel.reify(U32, t), i), i, w) : Json.W}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +rest}:
      match h:
        case Tuple{e, more}:
          %Shared.peek.pair(t, i) : {raw(s, w) == Json.w.bytes.go(String.length(s), _, i, w) : Json.W}
          %Equal.sym(U32, Packed.peek(t, i), c, e) : {raw(s, w) == Json.w.bytes.go(String.length(rest), Bytes.peek(ArrayModel.reify(U32, t), U32.add(i, 1)), U32.add(i, 1), Json.w.put(w, _)) : Json.W}
          from.raw(rest, t, U32.add(i, 1), Json.w.put(w, c), more)

def from.quoted(+s: String, +t: ArrayModel.Tree<U32>, +i: U32, -w: Json.W, h: Packed.Reads(s, t, i)) -> {quoted(s, w) == Json.w.str.go(String.length(s), Bytes.peek(ArrayModel.reify(U32, t), i), i, w) : Json.W}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +rest}:
      match h:
        case Tuple{e, more}:
          %Shared.peek.pair(t, i) : {quoted(s, w) == Json.w.str.go(String.length(s), _, i, w) : Json.W}
          %Equal.sym(U32, Packed.peek(t, i), c, e) : {quoted(s, w) == Json.w.str.go(String.length(rest), Bytes.peek(ArrayModel.reify(U32, t), U32.add(i, 1)), U32.add(i, 1), Json.w.esc.c(_, w)) : Json.W}
          from.quoted(rest, t, U32.add(i, 1), Json.w.esc.c(c, w), more)

def raw.bridge(+s: String, -w: Json.W, +limit: Nat, +h: MNat.lt(Nat.add(String.length(s), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {raw(Packed.mask(s), w) == Json.w.bytes(Bytes.from_string(s), w) : Json.W}:
  %Shared.canonical(s) : {raw(Packed.mask(s), w) == Json.w.bytes(_, w) : Json.W}
  %Shared.len.canonical(s, limit, h, hu) : {raw(Packed.mask(s), w) == Json.w.bytes.go(_, Bytes.peek(ArrayModel.reify(U32, Packed.from_string(s)), 0), 0, w) : Json.W}
  %Shared.len.mask(s) : {raw(Packed.mask(s), w) == Json.w.bytes.go(_, Bytes.peek(ArrayModel.reify(U32, Packed.from_string(s)), 0), 0, w) : Json.W}
  from.raw(Packed.mask(s), Packed.from_string(s), 0, w, Packed.canonical_reads(s, SNil{}, limit, h, hu))

def quoted.bridge(+s: String, -w: Json.W, +limit: Nat, +h: MNat.lt(Nat.add(String.length(s), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {quoted(Packed.mask(s), Json.w.put(w, 34)) == Json.w.str(Bytes.from_string(s), w) : Json.W}:
  %Shared.canonical(s) : {quoted(Packed.mask(s), Json.w.put(w, 34)) == Json.w.str(_, w) : Json.W}
  %Shared.len.canonical(s, limit, h, hu) : {quoted(Packed.mask(s), Json.w.put(w, 34)) == Json.w.str.go(_, Bytes.peek(ArrayModel.reify(U32, Packed.from_string(s)), 0), 0, Json.w.put(w, 34)) : Json.W}
  %Shared.len.mask(s) : {quoted(Packed.mask(s), Json.w.put(w, 34)) == Json.w.str.go(_, Bytes.peek(ArrayModel.reify(U32, Packed.from_string(s)), 0), 0, Json.w.put(w, 34)) : Json.W}
  from.quoted(Packed.mask(s), Packed.from_string(s), 0, Json.w.put(w, 34), Packed.canonical_reads(s, SNil{}, limit, h, hu))

def feed(xs: List<&2, U32>, w: Json.W) -> Json.W:
  match xs:
    case Nil{}:
      w
    case c <> tail:
      feed(tail, Json.w.put(w, c))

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
  %Equal.sym(String, Packed.mask(s), s, Shared.mask.octets(xs, h)) : {feed(Num.joining(xs, tail), w) == feed(tail, raw(_, w)) : Json.W}
  raw.feed(xs, tail, w)

def string.output(+xs: List<&2, U32>, +tail: List<&2, U32>, -w: Json.W, +limit: Nat, upper: MNat.le(limit, Lemmas.pow2(32n)), h: Model.octets(xs), fit: MNat.lt(Nat.add(String.length(Model.byte.text(xs)), 3n), limit)) -> {feed(Text.quoted(xs, tail), w) == feed(tail, Json.w.str(Model.pack(xs), w)) : Json.W}:
  +s = Model.byte.text(xs)
  %quoted.bridge(s, w, limit, fit, upper) : {feed(Text.quoted(xs, tail), w) == feed(tail, _) : Json.W}
  %Equal.sym(String, Packed.mask(s), s, Shared.mask.octets(xs, h)) : {feed(Text.quoted(xs, tail), w) == feed(tail, quoted(_, Json.w.put(w, 34))) : Json.W}
  quoted.feed(xs, tail, Json.w.put(w, 34))
