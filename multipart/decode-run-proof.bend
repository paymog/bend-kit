import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as Packed
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./encode-frame-proof.bend as Enc
import ./wire-frame-proof.bend as Wire
import ./header-roundtrip-proof.bend as Header
import ./header-frame-proof.bend as Heads
import ./boundary-frame-proof.bend as Boundary
import ./decode-frame-step-proof.bend as Frame
import ./body-frame-proof.bend as Body
import ./frame-window-proof.bend as Window

def need(ps: List<&2, Enc.Part>) -> Nat:
  match ps:
    case Nil{}: 2n
    case Con{p, t}: 3n+need(t)

def header(p: Enc.Part) -> String:
  Enc.Part{n, f, c, body} = p
  Header.block(n, f, c)

def item(p: Enc.Part) -> Mp.Item:
  Enc.Part{n, f, c, body} = p
  Mp.Head{n, f, c}

def payload(p: Enc.Part) -> Bytes.View:
  Enc.Part{n, f, c, body} = p
  body

def add_items(p: Enc.Part, out: List<&1, Mp.Item>) -> List<&1, Mp.Item>:
  Enc.Part{n, f, c, +body} = p
  Con{Mp.Tail{}, Mp.emit(U32.is_eq(Slice.width_of(body), 0), Bytes.wire(body), Con{Mp.Head{n, f, c}, out})}

def items_rev(ps: List<&2, Enc.Part>, out: List<&1, Mp.Item>) -> List<&1, Mp.Item>:
  match ps:
    case Nil{}: out
    case Con{p, t}: items_rev(t, add_items(p, out))

def Capped(+ps: List<&2, Enc.Part>, +cap: U32) -> Type:
  match ps:
    case Nil{}: Unit
    case Con{p, t}: N.le(2n+String.length(header(p)), U32.to_nat(cap)) & Capped(t, cap)

def body_view(v: Bytes.View, +p: Enc.Part) -> Bytes.View:
  Slice.drop(v, U32.add(Heads.header_index(header(p)), 4))

def next_view(v: Bytes.View, +p: Enc.Part, +dlen: U32) -> Bytes.View:
  Slice.drop(body_view(v, p), U32.add(Slice.width_of(payload(p)), dlen))

def done(+delim: String, +dlen: U32, out: List<&1, Mp.Item>) -> Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>:
  Done{(Mp.Dec{delim, dlen, Mp.End{}, B.new(0)}, List.reverse(&1, Mp.Item, out))}

def paused(fuel: Nat, +delim: String, +dlen: U32, -out: List<&1, Mp.Item>) ->
    {Mp.go(fuel, delim, dlen, Mp.Pause{Mp.End{}, B.new(0), out}) == done(delim, dlen, out) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}:
  match fuel:
    case 0n: {==}
    case 1n+p: {==}

def close(+fuel: Nat, +v: Bytes.View, +delim: String, +dlen: U32, -out: List<&1, Mp.Item>,
    marker: {B.starts_with(Bytes.wire(v), "--") == (Bytes.wire(v), True{}) : B.Bytes & Bool}) ->
    {Mp.go(2n+fuel, delim, dlen, Mp.More{Mp.After{}, Bytes.wire(v), out}) == done(delim, dlen, out) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}:
  %Equal.sym(Mp.Step, Mp.step(Mp.After{}, delim, dlen, Bytes.wire(v), out), Mp.More{Mp.End{}, B.new(0), out}, Frame.after_close(v, delim, dlen, out, marker)) :
    {Mp.go(1n+fuel, delim, dlen, _) == done(delim, dlen, out) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}
  paused(fuel, delim, dlen, out)

def three(+fuel: Nat, +v: Bytes.View, +part: Enc.Part, +delim: String, +dlen: U32, -out: List<&1, Mp.Item>,
    advance: {Mp.step(Mp.After{}, delim, dlen, Bytes.wire(v), out) == Mp.More{Mp.Heads{}, Bytes.wire(v), out} : Mp.Step},
    headers: {Mp.step(Mp.Heads{}, delim, dlen, Bytes.wire(v), out) == Mp.More{Mp.Content{}, Bytes.wire(body_view(v, part)), Con{item(part), out}} : Mp.Step},
    content: {Mp.step(Mp.Content{}, delim, dlen, Bytes.wire(body_view(v, part)), Con{item(part), out}) ==
      Mp.More{Mp.After{}, Bytes.wire(next_view(v, part, dlen)), add_items(part, out)} : Mp.Step}) ->
    {Mp.go(3n+fuel, delim, dlen, Mp.More{Mp.After{}, Bytes.wire(v), out}) ==
      Mp.go(fuel, delim, dlen, Mp.More{Mp.After{}, Bytes.wire(next_view(v, part, dlen)), add_items(part, out)}) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}:
  +p = body_view(v, part)
  +n = next_view(v, part, dlen)
  -next : Mp.Step = Mp.More{Mp.After{}, Bytes.wire(n), add_items(part, out)}
  %Equal.sym(Mp.Step, Mp.step(Mp.After{}, delim, dlen, Bytes.wire(v), out), Mp.More{Mp.Heads{}, Bytes.wire(v), out}, advance) :
    {Mp.go(2n+fuel, delim, dlen, _) == Mp.go(fuel, delim, dlen, next) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}
  %Equal.sym(Mp.Step, Mp.step(Mp.Heads{}, delim, dlen, Bytes.wire(v), out), Mp.More{Mp.Content{}, Bytes.wire(p), Con{item(part), out}}, headers) :
    {Mp.go(1n+fuel, delim, dlen, _) == Mp.go(fuel, delim, dlen, next) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}
  %content : {Mp.go(fuel, delim, dlen, Mp.step(Mp.Content{}, delim, dlen, Bytes.wire(p), Con{item(part), out})) == Mp.go(fuel, delim, dlen, _) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}
  {==}

def next_suffix(+ps: List<&2, Enc.Part>, +v: Bytes.View, +i: U32, +dlen: U32, +b: String, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    text: {String.drop(Bytes.observe(v), U32.to_nat(U32.add(i, dlen))) == Wire.following(ps, b) : String}) ->
    {Mp.suffix.at(Bytes.wire(v), i, dlen) == (Bytes.wire(v), 0) : B.Bytes & U32}:
  match ps:
    case Nil{}:
      Boundary.suffix(v, i, dlen, "--", "\r\n", bound, valid, room, wide, text, {==}, {==})
    case Con{Enc.Part{+n, +f, +c, +p}, +t}:
      +r = Header.block(n, f, c) ++ ("\r\n\r\n" ++ (Bytes.observe(p) ++ ("\r\n" ++ Wire.text(t, b))))
      Boundary.suffix(v, i, dlen, "\r\n", r, bound, valid, room, wide, text, {==}, {==})
