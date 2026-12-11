import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as Packed
import ../bytes/search-proof.bend as Search
import ../bytes/search-prefix-proof.bend as Prefix
import ../bytes/search-hit-proof.bend as Hit
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-search-extend-proof.bend as Find
import ./parser-step-proof.bend as Step
import ./decode-frame-step-proof.bend as Frame
import ./suffix-proof.bend as Suffix

def suffix(+v: Bytes.View, +i: U32, +dlen: U32, +line: String, +rest: String, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    text: {String.drop(Bytes.observe(v), U32.to_nat(U32.add(i, dlen))) == line ++ rest : String},
    short: N.le(String.length(line), 64n), +recognized: {Mp.suffix(line, True{}) == 0 : U32}) ->
    {Mp.suffix.at(Bytes.wire(v), i, dlen) == (Bytes.wire(v), 0) : B.Bytes & U32}:
  +j = U32.add(i, dlen)
  +k = Mp.suffix(line, True{})
  +raw = String.drop(Bytes.observe(v), U32.to_nat(j))
  +known : Suffix.Decided(k) = (%Equal.sym(U32, k, 0, recognized) : Suffix.Decided(_); {==})
  %Equal.sym(B.Bytes & U32, Mp.suffix.at(Bytes.wire(v), i, dlen), (Bytes.wire(v), Mp.suffix.win(String.take(raw, 64n))), Step.suffix(v, i, dlen, bound, valid, room, wide)) :
    {_ == (Bytes.wire(v), 0) : B.Bytes & U32}
  %Equal.sym(String, raw, line ++ rest, text) : {(Bytes.wire(v), Mp.suffix.win(String.take(_, 64n))) == (Bytes.wire(v), 0) : B.Bytes & U32}
  %Equal.sym(U32, Mp.suffix.win(String.take(line ++ rest, 64n)), Mp.suffix.win(line), Suffix.window_ext(line, rest, short, known)) :
    {(Bytes.wire(v), _) == (Bytes.wire(v), 0) : B.Bytes & U32}
  %Equal.sym(U32, Mp.suffix.win(line), k, Suffix.window_of_decided(line, known)) : {(Bytes.wire(v), _) == (Bytes.wire(v), 0) : B.Bytes & U32}
  %Equal.sym(U32, k, 0, recognized) : {(Bytes.wire(v), _) == (Bytes.wire(v), 0) : B.Bytes & U32}
  {==}

def has_two(+v: Bytes.View, +prefix: String, +rest: String, len: {String.length(Bytes.observe(v)) == Bytes.count(v) : Nat},
    +size: {String.length(prefix) == 2n : Nat}, text: {Bytes.observe(v) == prefix ++ rest : String}) -> N.le(2n, Bytes.count(v)):
  %len : N.le(2n, _)
  %Equal.sym(String, Bytes.observe(v), prefix ++ rest, text) : N.le(2n, String.length(_))
  %Equal.sym(Nat, String.length(prefix ++ rest), Nat.add(String.length(prefix), String.length(rest)), Packed.length_append(prefix, rest)) : N.le(2n, _)
  %Equal.sym(Nat, String.length(prefix), 2n, size) : N.le(2n, Nat.add(_, String.length(rest)))
  N.le_add_right(2n, String.length(rest))

def prefix_bound(+v: Bytes.View, +bound: Nat, fit: N.le(2n, Bytes.count(v)), room: Bytes.room(Bytes.count(v), bound)) -> N.lt(2n, bound):
  N.lt_of_le_of_lt(2n, Nat.add(Bytes.count(v), 3n), bound, N.le_trans(2n, Bytes.count(v), Nat.add(Bytes.count(v), 3n), fit, N.le_add_right(Bytes.count(v), 3n)), room)

def marker_dash(+v: Bytes.View, +rest: String, +bound: Nat, +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n)), +text: {Bytes.observe(v) == "--" ++ rest : String}) ->
    {B.starts_with(Bytes.wire(v), "--") == (Bytes.wire(v), True{}) : B.Bytes & Bool}:
  +fit = has_two(v, "--", rest, Bytes.visible_length(v, bound, valid, room, wide), {==}, text)
  %Equal.sym(B.Bytes & Bool, B.starts_with(Bytes.wire(v), "--"), (Bytes.wire(v), Search.window("--", Bytes.observe(v), 0n)),
      Find.starts(v, "--", bound, valid, room, wide, prefix_bound(v, bound, fit, room), fit)) : {_ == (Bytes.wire(v), True{}) : B.Bytes & Bool}
  %Equal.sym(String, Bytes.observe(v), "--" ++ rest, text) : {(Bytes.wire(v), Search.window("--", _, 0n)) == (Bytes.wire(v), True{}) : B.Bytes & Bool}
  {==}

def marker_line(+v: Bytes.View, +rest: String, +bound: Nat, +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound),
    +wide: N.le(bound, L.pow2(32n)), +text: {Bytes.observe(v) == "\r\n" ++ rest : String}) ->
    {B.starts_with(Bytes.wire(v), "--") == (Bytes.wire(v), False{}) : B.Bytes & Bool} &
    {B.find(Bytes.wire(v), "\r\n") == (Bytes.wire(v), Some{0}) : B.Bytes & Maybe<&2, U32>}:
  +fit = has_two(v, "\r\n", rest, Bytes.visible_length(v, bound, valid, room, wide), {==}, text)
  +nf = prefix_bound(v, bound, fit, room)
  +s = Bytes.observe(v)
  +sfit : N.le(2n, String.length(s)) =
    (%Equal.sym(Nat, String.length(s), Bytes.count(v), Bytes.visible_length(v, bound, valid, room, wide)) : N.le(2n, _); fit)
  +f = Nat.sub(String.length(s), 2n)
  ((%Equal.sym(B.Bytes & Bool, B.starts_with(Bytes.wire(v), "--"), (Bytes.wire(v), Search.window("--", s, 0n)),
      Find.starts(v, "--", bound, valid, room, wide, nf, fit)) : {_ == (Bytes.wire(v), False{}) : B.Bytes & Bool}
  %Equal.sym(String, s, "\r\n" ++ rest, text) : {(Bytes.wire(v), Search.window("--", _, 0n)) == (Bytes.wire(v), False{}) : B.Bytes & Bool}
  {==}), Find.hit(v, "\r\n", 0, bound, valid, room, wide, nf,
    (%Equal.sym(Maybe<&2, Nat>, Search.seek(s, "\r\n", 0n), Search.first(f, Search.window("\r\n", s, 0n), "\r\n", s, 0n), Prefix.seek_zero(s, "\r\n", sfit)) : {_ == Some{0n} : Maybe<&2, Nat>}
    %Equal.sym(String, s, "\r\n" ++ rest, text) : {Search.first(f, Search.window("\r\n", _, 0n), "\r\n", _, 0n) == Some{0n} : Maybe<&2, Nat>}
    Hit.first_true(f, "\r\n", "\r\n" ++ rest, 0n))))

def open_step(+v: Bytes.View, +delim: String, +dlen: U32, -out: List<&1, Mp.Item>,
    same: {Bytes.wire(Slice.drop(v, 0)) == Bytes.wire(v) : B.Bytes},
    marker: {B.starts_with(Bytes.wire(v), "--") == (Bytes.wire(v), False{}) : B.Bytes & Bool} &
      {B.find(Bytes.wire(v), "\r\n") == (Bytes.wire(v), Some{0}) : B.Bytes & Maybe<&2, U32>}) ->
    {Mp.step(Mp.After{}, delim, dlen, Bytes.wire(v), out) == Mp.More{Mp.Heads{}, Bytes.wire(v), out} : Mp.Step}:
  (dash, line) = marker
  %same : {Mp.step(Mp.After{}, delim, dlen, Bytes.wire(v), out) == Mp.More{Mp.Heads{}, _, out} : Mp.Step}
  Frame.after_open(v, delim, dlen, 0, out, dash, line)
