import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/canonical-model.bend as Model
import ../bytes/append-proof.bend as Packed
import ../bytes/search-proof.bend as Search
import ../bytes/slice-proof.bend as Str
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-search-extend-proof.bend as Find
import ./parser-step-proof.bend as Step
import ./decode-frame-step-proof.bend as Frame
import ./header-roundtrip-proof.bend as Header
import ./header-first-proof.bend as First
import ./disposition-proof.bend as Disp

import ./frame-window-proof.bend as Window
def width(+j: U32, +k: Nat, +len: {U32.to_nat(j) == 2n+k : Nat}) ->
    {U32.to_nat(U32.sub(U32.max(j, 2), 2)) == k : Nat}:
  +max = U32.max(j, 2)
  +lo : N.le(2n, U32.to_nat(j)) = (%Equal.sym(Nat, U32.to_nat(j), 2n+k, len) : N.le(2n, _); N.le_add_right(2n, k))
  +lo_word : {U32.is_le(2, j) == True{} : Bool} = (%L.u32_le_nat_sym(2, j) : {_ == True{} : Bool}; lo)
  +self : {U32.is_le(j, j) == True{} : Bool} = (%L.u32_le_nat_sym(j, j) : {_ == True{} : Bool}; N.le_refl(U32.to_nat(j)))
  +top = Slice.fit_width(max, j, L.u32_max_le(j, 2, j, self, lo_word))
  +base = Slice.fit_width(j, max, L.u32_le_max_l(j, 2))
  %Equal.sym(Nat, U32.to_nat(U32.sub(max, 2)), Nat.sub(U32.to_nat(max), 2n), L.u32_sub_nat(max, 2, Slice.fit_width(2, max, L.u32_le_max_r(j, 2)))) :
    {_ == k : Nat}
  %Equal.sym(Nat, U32.to_nat(max), U32.to_nat(j), N.le_antisymm(U32.to_nat(max), U32.to_nat(j), top, base)) : {Nat.sub(_, 2n) == k : Nat}
  %Equal.sym(Nat, U32.to_nat(j), 2n+k, len) : {Nat.sub(_, 2n) == k : Nat}
  N.add_sub_cancel_left(2n, k)

def block_text(+v: Bytes.View, +j: U32, +raw: String, +after: String,
    source: {Bytes.observe(v) == "\r\n" ++ (raw ++ after) : String}, len: {U32.to_nat(j) == 2n+String.length(raw) : Nat}) ->
    {Step.text_of(v, 2, U32.sub(U32.max(j, 2), 2)) == raw : String}:
  +w = U32.to_nat(U32.sub(U32.max(j, 2), 2))
  +k = String.length(raw)
  %Equal.sym(String, Bytes.observe(v), "\r\n" ++ (raw ++ after), source) : {String.take(String.drop(_, 2n), w) == raw : String}
  %Equal.sym(String, String.drop(raw ++ after, 0n), raw ++ after, Str.drop_bridge(raw ++ after, 0n)) : {String.take(_, w) == raw : String}
  %Equal.sym(Nat, w, k, width(j, k, len)) : {String.take(raw ++ after, _) == raw : String}
  %Equal.sym(String, String.take(raw ++ after, k), Model.take_s(k, raw ++ after), Str.take_bridge(raw ++ after, k)) : {_ == raw : String}
  Model.take_append_len(raw, after)

def indexed(+v: Bytes.View, +j: U32, +name: String, +file: Maybe<&2, String>, +ct: Maybe<&2, String>, +body: String,
    source: {Bytes.observe(v) == "\r\n" ++ (Header.block(name, file, ct) ++ ("\r\n\r\n" ++ body)) : String},
    len: {U32.to_nat(j) == 2n+String.length(Header.block(name, file, ct)) : Nat}, no_cr: First.CTypeNoCR(ct)) ->
    {Search.seek(Bytes.observe(v), "\r\n\r\n", 0n) == Some{U32.to_nat(j)} : Maybe<&2, Nat>}:
  +raw = Header.block(name, file, ct)
  +s = ("\r\n" ++ raw) ++ ("\r\n\r\n" ++ body)
  %Equal.sym(String, Bytes.observe(v), s, source) : {Search.seek(_, "\r\n\r\n", 0n) == Some{U32.to_nat(j)} : Maybe<&2, Nat>}
  %Equal.sym(Nat, U32.to_nat(j), 2n+String.length(raw), len) : {Search.seek(s, "\r\n\r\n", 0n) == Some{_} : Maybe<&2, Nat>}
  First.first(name, file, ct, body, no_cr)

def head(+v: Bytes.View, +j: U32, +delim: String, +dlen: U32, +name: String, +file: Maybe<&2, String>, +ct: Maybe<&2, String>, +body: String,
    -out: List<&1, Mp.Item>, +bound: Nat, +canonical: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    nf: N.lt(4n, bound), +source: {Bytes.observe(v) == "\r\n" ++ (Header.block(name, file, ct) ++ ("\r\n\r\n" ++ body)) : String},
    +len: {U32.to_nat(j) == 2n+String.length(Header.block(name, file, ct)) : Nat}, sized: {U32.is_lt(Mp.MAX_HEAD(), j) == False{} : Bool},
    no_cr: First.CTypeNoCR(ct), hn: Disp.NameSafe(name), hf: Disp.FileSafe(file), hc: Header.CTypeSafe(ct)) ->
    {Mp.step(Mp.Heads{}, delim, dlen, Bytes.wire(v), out) ==
      Mp.More{Mp.Content{}, Bytes.wire(Slice.drop(v, U32.add(j, 4))), Con{Mp.Head{name, file, ct}, out}} : Mp.Step}:
  +raw = Header.block(name, file, ct)
  found = Find.hit(v, "\r\n\r\n", j, bound, canonical, room, wide, nf, indexed(v, j, name, file, ct, body, source, len, no_cr))
  parsed : {Mp.head.parse(Step.text_of(v, 2, U32.sub(U32.max(j, 2), 2))) == Done{Mp.Head{name, file, ct}} : Result<&1, &1, String, Mp.Item>} = (
    %Equal.sym(String, Step.text_of(v, 2, U32.sub(U32.max(j, 2), 2)), raw, block_text(v, j, raw, "\r\n\r\n" ++ body, source, len)) :
      {Mp.head.parse(_) == Done{Mp.Head{name, file, ct}} : Result<&1, &1, String, Mp.Item>}
    Header.parse(ct, name, file, hn, hf, hc))
  Frame.head(v, delim, dlen, j, out, bound, Mp.Head{name, file, ct}, canonical, room, wide, found, sized, parsed)

def header_index(+raw: String) -> U32:
  U32.from_nat(2n+String.length(raw))

def header_index_nat(+v: Bytes.View, +raw: String, +after: String, +bound: Nat,
    source: {Bytes.observe(v) == "\r\n" ++ (raw ++ after) : String},
    valid: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n))) ->
    {U32.to_nat(header_index(raw)) == 2n+String.length(raw) : Nat}:
  +p = "\r\n" ++ raw
  +k = String.length(p)
  L.u32_to_from_nat(k, N.lt_of_lt_of_le(k, bound, L.pow2(32n),
    Window.append_bound(v, p, after, bound, source, Bytes.visible_length(v, bound, valid, fit, wide), fit), wide))

def cap_ok(+cap: U32, +j: U32, +raw: String, actual: {Mp.MAX_HEAD() == cap : U32},
    len: {U32.to_nat(j) == 2n+String.length(raw) : Nat}, within: N.le(2n+String.length(raw), U32.to_nat(cap))) ->
    {U32.is_lt(Mp.MAX_HEAD(), j) == False{} : Bool}:
  %Equal.sym(U32, Mp.MAX_HEAD(), cap, actual) : {U32.is_lt(_, j) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(cap, j), Nat.is_lt(U32.to_nat(cap), U32.to_nat(j)), L.u32_is_lt_nat(cap, j)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(j), 2n+String.length(raw), len) : {Nat.is_lt(U32.to_nat(cap), _) == False{} : Bool}
  N.not_lt_of_le(2n+String.length(raw), U32.to_nat(cap), within)

def remainder(+v: Bytes.View, +raw: String, +body: String, +bound: Nat, +valid: Bytes.Canonical(v),
    +fit: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    +source: {Bytes.observe(v) == "\r\n" ++ (raw ++ ("\r\n\r\n" ++ body)) : String}, +len: {U32.to_nat(header_index(raw)) == 2n+String.length(raw) : Nat}) ->
    Window.Rest(v, U32.add(header_index(raw), 4), body, bound):
  +p = "\r\n" ++ raw
  +left = p ++ "\r\n\r\n"
  +j = header_index(raw)
  +seen : {Bytes.observe(v) == left ++ body : String} =
    (%Equal.sym(String, left ++ body, p ++ ("\r\n\r\n" ++ body), Packed.append_assoc(p, "\r\n\r\n", body)) : {Bytes.observe(v) == _ : String}; source)
  +pos = Window.add_position(v, j, 4, p, "\r\n\r\n", body, bound, seen, Bytes.visible_length(v, bound, valid, fit, wide), fit, wide, len, {==})
  Window.suffix(v, U32.add(j, 4), left, body, bound, valid, fit, wide, seen, pos)
