import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/search-proof.bend as Search
import ../bytes/slice-proof.bend as Str
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-search-extend-proof.bend as Find
import ./decode-frame-step-proof.bend as Frame
import ./search-frame-proof.bend as Start
import ./frame-window-proof.bend as Window

def indexed(+v: Bytes.View, +body: Bytes.View, +delim: String, +suffix: String,
    source: {Bytes.observe(v) == Bytes.observe(body) ++ (delim ++ suffix) : String},
    len: {String.length(Bytes.observe(body)) == Bytes.count(body) : Nat},
    clear: Start.NoWindow(delim, Bytes.observe(body), delim ++ suffix)) ->
    {Search.seek(Bytes.observe(v), delim, 0n) == Some{Bytes.count(body)} : Maybe<&2, Nat>}:
  +p = Bytes.observe(body)
  +a = delim ++ suffix
  +d = String.length(delim)
  +room : N.le(d, String.length(a)) = (
    %Equal.sym(Nat, String.length(a), Nat.add(d, String.length(suffix)), Packed.length_append(delim, suffix)) : N.le(d, _)
    N.le_add_right(d, String.length(suffix)))
  %Equal.sym(String, Bytes.observe(v), p ++ a, source) : {Search.seek(_, delim, 0n) == Some{Bytes.count(body)} : Maybe<&2, Nat>}
  %len : {Search.seek(p ++ a, delim, 0n) == Some{_} : Maybe<&2, Nat>}
  Start.first_match(p, a, delim, room, clear, Start.starts(delim, suffix))

def piece(+v: Bytes.View, +body: Bytes.View, +rest: String, +i: U32, +bound: Nat,
    whole: Bytes.room(Bytes.count(v), bound), room: Bytes.room(Bytes.count(body), bound), wide: N.le(bound, L.pow2(32n)), clean: Bytes.Canonical(body),
    source: {Bytes.observe(v) == Bytes.observe(body) ++ rest : String}, len: {String.length(Bytes.observe(body)) == U32.to_nat(i) : Nat},
    prefix: {Bytes.observe(Slice.slice(v, 0, i)) == String.take(String.drop(Bytes.observe(v), 0n), U32.to_nat(i)) : String} & Bytes.Canonical(Slice.slice(v, 0, i))) ->
    {Bytes.wire(Slice.slice(v, 0, i)) == Bytes.wire(body) : B.Bytes}:
  (text, good) = prefix
  +p = Bytes.observe(body)
  +chunk = Slice.slice(v, 0, i)
  +k = U32.to_nat(i)
  e : {Bytes.observe(chunk) == p : String} = (
    %Equal.sym(String, Bytes.observe(chunk), String.take(String.drop(Bytes.observe(v), 0n), k), text) : {_ == p : String}
    %Equal.sym(String, String.drop(Bytes.observe(v), 0n), Bytes.observe(v), Str.drop_bridge(Bytes.observe(v), 0n)) : {String.take(_, k) == p : String}
    %Equal.sym(String, Bytes.observe(v), p ++ rest, source) : {String.take(_, k) == p : String}
    %len : {String.take(p ++ rest, _) == p : String}
    %Equal.sym(String, String.take(p ++ rest, String.length(p)), Model.take_s(String.length(p), p ++ rest), Str.take_bridge(p ++ rest, String.length(p))) : {_ == p : String}
    Model.take_append_len(p, rest))
  Bytes.ext(chunk, body, good, clean, bound, Bytes.room_le(Bytes.count(chunk), Bytes.count(v), bound, Slice.size_le(v, 0, i), whole), room, wide, e)

def width_count(v: Bytes.View) -> {Bytes.count(v) == U32.to_nat(Slice.width_of(v)) : Nat}:
  Bytes.View{n, t} = v
  {==}

def body(+v: Bytes.View, +p: Bytes.View, +delim: String, +dlen: U32, +suffix: String, -out: List<&1, Mp.Item>, +bound: Nat,
    +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound), +clean: Bytes.Canonical(p), +fit: Bytes.room(Bytes.count(p), bound),
    +wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(delim), bound),
    +source: {Bytes.observe(v) == Bytes.observe(p) ++ (delim ++ suffix) : String},
    clear: Start.NoWindow(delim, Bytes.observe(p), delim ++ suffix),
    ok: {Mp.suffix.at(Bytes.wire(v), Slice.width_of(p), dlen) == (Bytes.wire(v), 0) : B.Bytes & U32}) ->
    {Mp.step(Mp.Content{}, delim, dlen, Bytes.wire(v), out) ==
      Mp.More{Mp.After{}, Bytes.wire(Slice.drop(v, U32.add(Slice.width_of(p), dlen))), Con{Mp.Tail{}, Mp.emit(U32.is_eq(Slice.width_of(p), 0), Bytes.wire(p), out)}} : Mp.Step}:
  +i = Slice.width_of(p)
  +j = U32.add(i, dlen)
  +s = Bytes.observe(p)
  +len = Bytes.visible_length(p, bound, clean, fit, wide)
  match_pos : {Search.seek(Bytes.observe(v), delim, 0n) == Some{U32.to_nat(i)} : Maybe<&2, Nat>} = (
    %width_count(p) : {Search.seek(Bytes.observe(v), delim, 0n) == Some{_} : Maybe<&2, Nat>}
    indexed(v, p, delim, suffix, source, len, clear))
  content = piece(v, p, delim ++ suffix, i, bound, room, fit, wide, clean, source,
    Equal.trans(Nat, String.length(s), Bytes.count(p), U32.to_nat(i), len, width_count(p)), Slice.window(v, 0, i, bound, valid, room, wide))
  %content : {Mp.step(Mp.Content{}, delim, dlen, Bytes.wire(v), out) ==
    Mp.More{Mp.After{}, Bytes.wire(Slice.drop(v, j)), Con{Mp.Tail{}, Mp.emit(U32.is_eq(i, 0), _, out)}} : Mp.Step}
  Frame.body(v, delim, dlen, i, out, Find.hit(v, delim, i, bound, valid, room, wide, nf, match_pos), ok)

def suffix_pos(+v: Bytes.View, +p: Bytes.View, +delim: String, +dlen: U32, +suffix: String, +bound: Nat,
    +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound), clean: Bytes.Canonical(p), fit: Bytes.room(Bytes.count(p), bound),
    +wide: N.le(bound, L.pow2(32n)), seen: {Bytes.observe(v) == Bytes.observe(p) ++ (delim ++ suffix) : String},
    dlen_nat: {U32.to_nat(dlen) == String.length(delim) : Nat}) ->
    {U32.to_nat(U32.add(Slice.width_of(p), dlen)) == String.length(Bytes.observe(p) ++ delim) : Nat}:
  +body = Bytes.observe(p)
  +left = body ++ delim
  +i = Slice.width_of(p)
  pos : {U32.to_nat(i) == String.length(body) : Nat} = (
    %width_count(p) : {_ == String.length(body) : Nat}
    Equal.sym(Nat, String.length(body), Bytes.count(p), Bytes.visible_length(p, bound, clean, fit, wide)))
  +split : {Bytes.observe(v) == left ++ suffix : String} =
    (%Equal.sym(String, left ++ suffix, body ++ (delim ++ suffix), Packed.append_assoc(body, delim, suffix)) : {Bytes.observe(v) == _ : String}; seen)
  Window.add_position(v, i, dlen, body, delim, suffix, bound, split, Bytes.visible_length(v, bound, valid, room, wide), room, wide, pos, dlen_nat)

def remainder(+v: Bytes.View, +p: Bytes.View, +delim: String, +dlen: U32, +suffix: String, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    seen: {Bytes.observe(v) == Bytes.observe(p) ++ (delim ++ suffix) : String},
    pos: {U32.to_nat(U32.add(Slice.width_of(p), dlen)) == String.length(Bytes.observe(p) ++ delim) : Nat}) ->
    Window.Rest(v, U32.add(Slice.width_of(p), dlen), suffix, bound):
  +a = Bytes.observe(p)
  Window.suffix(v, U32.add(Slice.width_of(p), dlen), a ++ delim, suffix, bound, valid, room, wide,
    (%Equal.sym(String, (a ++ delim) ++ suffix, a ++ (delim ++ suffix), Packed.append_assoc(a, delim, suffix)) : {Bytes.observe(v) == _ : String}; seen), pos)
