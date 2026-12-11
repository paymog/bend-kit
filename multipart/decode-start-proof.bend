import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/bytes.bend as Local
import ../bytes/decimal-proof.bend as Decimal
import ../bytes/search-proof.bend as Search
import ../bytes/search-prefix-proof.bend as Prefix
import ../bytes/search-hit-proof.bend as Hit
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-search-extend-proof.bend as Find
import ./search-frame-proof.bend as SearchFrame
import ./encode-frame-proof.bend as Enc
import ./decode-run-proof.bend as Run
import ./decode-frame-step-proof.bend as Frame
import ./wire-frame-proof.bend as Wire
import ./frame-window-proof.bend as Window

def count(+d: String, +bound: Nat, wide: N.le(bound, L.pow2(32n)), fit: N.lt(String.length(d), bound)) ->
    {U32.to_nat(B.count(d, 0)) == String.length(d) : Nat}:
  +n = String.length(d)
  %Hub.count(d, 0) : {U32.to_nat(_) == n : Nat}
  %N.add_zero(n) : {U32.to_nat(Local.count(d, 0)) == _ : Nat}
  Packed.count_nat(d, 0, bound, wide, (%Equal.sym(Nat, Nat.add(n, 0n), n, N.add_zero(n)) : N.lt(_, bound); fit))

def hit(+v: Bytes.View, +d: String, +tail: String, +bound: Nat, +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(d), bound), source: {Bytes.observe(v) == d ++ tail : String}) ->
    {B.find(Bytes.wire(v), d) == (Bytes.wire(v), Some{0}) : B.Bytes & Maybe<&2, U32>}:
  +n = String.length(d)
  +s = d ++ tail
  +fit : N.le(n, String.length(s)) = (
    %Equal.sym(Nat, String.length(s), Nat.add(n, String.length(tail)), Packed.length_append(d, tail)) : N.le(n, _)
    N.le_add_right(n, String.length(tail)))
  +f = Nat.sub(String.length(s), n)
  e : {Search.seek(Bytes.observe(v), d, 0n) == Some{0n} : Maybe<&2, Nat>} = (
    %Equal.sym(String, Bytes.observe(v), s, source) : {Search.seek(_, d, 0n) == Some{0n} : Maybe<&2, Nat>}
    %Equal.sym(Maybe<&2, Nat>, Search.seek(s, d, 0n), Search.first(f, Search.window(d, s, 0n), d, s, 0n), Prefix.seek_zero(s, d, fit)) : {_ == Some{0n} : Maybe<&2, Nat>}
    %Equal.sym(Bool, Search.window(d, s, 0n), True{}, SearchFrame.starts(d, tail)) : {Search.first(f, _, d, s, 0n) == Some{0n} : Maybe<&2, Nat>}
    Hit.first_true(f, d, s, 0n))
  Find.hit(v, d, 0, bound, valid, room, wide, nf, e)

def pos(+d: String, +dlen: U32, len: {U32.to_nat(dlen) == String.length(d) : Nat}) ->
    {U32.to_nat(U32.add(0, dlen)) == String.length(d) : Nat}:
  %Equal.sym(U32, U32.add(0, dlen), dlen, Decimal.add_zero(dlen)) : {U32.to_nat(_) == String.length(d) : Nat}
  len

def start(+ps: List<&2, Enc.Part>, +extra: Nat, +v: Bytes.View, +b: String, +dlen: U32, +bound: Nat, +cap: U32,
    +wide: N.le(bound, L.pow2(32n)), +cap_actual: {Mp.MAX_HEAD() == cap : U32},
    +nf: N.lt(String.length(Wire.delimiter(b)), bound), nf4: N.lt(4n, bound), +dlen_nat: {U32.to_nat(dlen) == String.length(Wire.delimiter(b)) : Nat},
    allowed: Enc.Allowed(ps, Wire.delimiter(b), bound), lossless: Wire.Lossless(ps, b), capped: Run.Capped(ps, cap),
    +text: {Bytes.observe(v) == Wire.delimiter(b) ++ Wire.following(ps, b) : String}, +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound)) ->
    {Mp.go(1n+Nat.add(Run.need(ps), extra), Wire.delimiter(b), dlen, Mp.More{Mp.Pre{}, Bytes.wire(v), Nil{}}) ==
      Run.done(Wire.delimiter(b), dlen, Run.items_rev(ps, Nil{})) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}:
  +d = Wire.delimiter(b)
  +tail = Wire.following(ps, b)
  +at = U32.add(0, dlen)
  +next = Slice.drop(v, at)
  +offset = pos(d, dlen, dlen_nat)
  full = Run.next_suffix(ps, v, 0, dlen, b, bound, valid, room, wide, Window.strip(v, at, d, tail, text, offset))
  first = Frame.pre_open(v, d, dlen, 0, Nil{}, hit(v, d, tail, bound, valid, room, wide, nf, text), full)
  %Equal.sym(Mp.Step, Mp.step(Mp.Pre{}, d, dlen, Bytes.wire(v), Nil{}), Mp.More{Mp.After{}, Bytes.wire(next), Nil{}}, first) :
    {Mp.go(Nat.add(Run.need(ps), extra), d, dlen, _) == Run.done(d, dlen, Run.items_rev(ps, Nil{})) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}
  Window.use_rest({Mp.go(Nat.add(Run.need(ps), extra), d, dlen, Mp.More{Mp.After{}, Bytes.wire(next), Nil{}}) ==
    Run.done(d, dlen, Run.items_rev(ps, Nil{})) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}, v, at, tail, bound,
    Window.suffix(v, at, d, tail, bound, valid, room, wide, text, offset),
    seen => clean => fit => Run.after(ps, extra, next, b, dlen, Nil{}, bound, cap, wide, cap_actual, nf, nf4, dlen_nat, allowed, lossless, capped, seen, clean, fit))
