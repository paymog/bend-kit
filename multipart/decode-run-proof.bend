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
import ./search-frame-proof.bend as Search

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

def resume_text(+v: Bytes.View, +p: Bytes.View, +rest: List<&2, Enc.Part>, +b: String,
    text: {Bytes.observe(v) == Bytes.observe(p) ++ ("\r\n" ++ Wire.text(rest, b)) : String}) ->
    {Bytes.observe(v) == Bytes.observe(p) ++ (Wire.delimiter(b) ++ Wire.following(rest, b)) : String}:
  %Wire.prefixed(rest, b) : {Bytes.observe(v) == Bytes.observe(p) ++ _ : String}
  text

def Advanced(+fuel: Nat, +v: Bytes.View, +p: Enc.Part, +b: String, +dlen: U32, -out: List<&1, Mp.Item>, +rest: List<&2, Enc.Part>, +bound: Nat) -> Type:
  {Mp.go(3n+fuel, Wire.delimiter(b), dlen, Mp.More{Mp.After{}, Bytes.wire(v), out}) ==
    Mp.go(fuel, Wire.delimiter(b), dlen, Mp.More{Mp.After{}, Bytes.wire(next_view(v, p, dlen)), add_items(p, out)}) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>} &
  Window.Rest(body_view(v, p), U32.add(Slice.width_of(payload(p)), dlen), Wire.following(rest, b), bound)

def advance_part(+fuel: Nat, +v: Bytes.View, +part: Enc.Part, +b: String, +dlen: U32, -out: List<&1, Mp.Item>, +rest: List<&2, Enc.Part>, +bound: Nat,
    +wide: N.le(bound, L.pow2(32n)), +clean: Bytes.Canonical(payload(part)), +fit: Bytes.room(Bytes.count(payload(part)), bound),
    nf: N.lt(String.length(Wire.delimiter(b)), bound), dlen_nat: {U32.to_nat(dlen) == String.length(Wire.delimiter(b)) : Nat},
    clear: Search.NoWindow(Wire.delimiter(b), Bytes.observe(payload(part)), Wire.delimiter(b) ++ Wire.following(rest, b)),
    open: {Mp.step(Mp.After{}, Wire.delimiter(b), dlen, Bytes.wire(v), out) == Mp.More{Mp.Heads{}, Bytes.wire(v), out} : Mp.Step},
    head: {Mp.step(Mp.Heads{}, Wire.delimiter(b), dlen, Bytes.wire(v), out) == Mp.More{Mp.Content{}, Bytes.wire(body_view(v, part)), Con{item(part), out}} : Mp.Step},
    +text: {Bytes.observe(body_view(v, part)) == Bytes.observe(payload(part)) ++ ("\r\n" ++ Wire.text(rest, b)) : String},
    +valid: Bytes.Canonical(body_view(v, part)), +room: Bytes.room(Bytes.count(body_view(v, part)), bound)) ->
    Advanced(fuel, v, part, b, dlen, out, rest, bound):
  Enc.Part{+name, +file, +ct, +p} = part
  +part0 : Enc.Part = Enc.Part{name, file, ct, p}
  +body = body_view(v, part0)
  +d = Wire.delimiter(b)
  +s = Wire.following(rest, b)
  +i = Slice.width_of(p)
  +j = U32.add(i, dlen)
  +source = resume_text(body, p, rest, b, text)
  +pos = Body.suffix_pos(body, p, d, dlen, s, bound, valid, room, clean, fit, wide, source, dlen_nat)
  +eq : {Bytes.observe(body) == (Bytes.observe(p) ++ d) ++ s : String} =
    (%Equal.sym(String, (Bytes.observe(p) ++ d) ++ s, Bytes.observe(p) ++ (d ++ s), Packed.append_assoc(Bytes.observe(p), d, s)) :
      {Bytes.observe(body) == _ : String}; source)
  decision = next_suffix(rest, body, i, dlen, b, bound, valid, room, wide, Window.strip(body, j, Bytes.observe(p) ++ d, s, eq, pos))
  (three(fuel, v, part0, d, dlen, out, open, head,
    Body.body(body, p, d, dlen, s, Con{item(part0), out}, bound, valid, room, clean, fit, wide, nf, source, clear, decision)),
    Body.remainder(body, p, d, dlen, s, bound, valid, room, wide, source, pos))

def unpack_step(+fuel: Nat, +v: Bytes.View, +p: Enc.Part, +b: String, +dlen: U32, -out: List<&1, Mp.Item>, +rest: List<&2, Enc.Part>, +bound: Nat,
    step: Advanced(fuel, v, p, b, dlen, out, rest, bound),
    again: {Bytes.observe(next_view(v, p, dlen)) == Wire.following(rest, b) : String} -> Bytes.Canonical(next_view(v, p, dlen)) ->
      Bytes.room(Bytes.count(next_view(v, p, dlen)), bound) ->
      {Mp.go(fuel, Wire.delimiter(b), dlen, Mp.More{Mp.After{}, Bytes.wire(next_view(v, p, dlen)), add_items(p, out)}) ==
        done(Wire.delimiter(b), dlen, items_rev(rest, add_items(p, out))) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}) ->
    {Mp.go(3n+fuel, Wire.delimiter(b), dlen, Mp.More{Mp.After{}, Bytes.wire(v), out}) ==
      done(Wire.delimiter(b), dlen, items_rev(rest, add_items(p, out))) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}:
  (eq, facts) = step
  %Equal.sym(Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>, Mp.go(3n+fuel, Wire.delimiter(b), dlen, Mp.More{Mp.After{}, Bytes.wire(v), out}),
      Mp.go(fuel, Wire.delimiter(b), dlen, Mp.More{Mp.After{}, Bytes.wire(next_view(v, p, dlen)), add_items(p, out)}), eq) :
    {_ == done(Wire.delimiter(b), dlen, items_rev(rest, add_items(p, out))) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}
  Window.use_rest({Mp.go(fuel, Wire.delimiter(b), dlen, Mp.More{Mp.After{}, Bytes.wire(next_view(v, p, dlen)), add_items(p, out)}) ==
    done(Wire.delimiter(b), dlen, items_rev(rest, add_items(p, out))) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>},
    body_view(v, p), U32.add(Slice.width_of(payload(p)), dlen), Wire.following(rest, b), bound, facts, again)

def after(+ps: List<&2, Enc.Part>, +extra: Nat, +v: Bytes.View, +b: String, +dlen: U32, -out: List<&1, Mp.Item>, +bound: Nat, +cap: U32,
    +wide: N.le(bound, L.pow2(32n)), +cap_actual: {Mp.MAX_HEAD() == cap : U32},
    +nf: N.lt(String.length(Wire.delimiter(b)), bound), +nf4: N.lt(4n, bound), +dlen_nat: {U32.to_nat(dlen) == String.length(Wire.delimiter(b)) : Nat},
    allowed: Enc.Allowed(ps, Wire.delimiter(b), bound), lossless: Wire.Lossless(ps, b), capped: Capped(ps, cap),
    +text: {Bytes.observe(v) == Wire.following(ps, b) : String}, +valid: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound)) ->
    {Mp.go(Nat.add(need(ps), extra), Wire.delimiter(b), dlen, Mp.More{Mp.After{}, Bytes.wire(v), out}) ==
      done(Wire.delimiter(b), dlen, items_rev(ps, out)) : Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>}:
  match ps allowed lossless capped:
    case Nil{} Unit{} Unit{} Unit{}:
      close(extra, v, Wire.delimiter(b), dlen, out, Boundary.marker_dash(v, "\r\n", bound, valid, room, wide, text))
    case Con{Enc.Part{+n, +f, +c, +p}, +rest} Tuple{ct_ok, Tuple{miss, Tuple{clean, Tuple{fit, tail_allow}}}} Tuple{hn, Tuple{hf, Tuple{hc, Tuple{no_cr, Tuple{clear, tail_lossless}}}}} Tuple{within, tail_cap}:
      +part : Enc.Part = Enc.Part{n, f, c, p}
      +raw = header(part)
      +d = Wire.delimiter(b)
      +body = Bytes.observe(p) ++ ("\r\n" ++ Wire.text(rest, b))
      +tail = "\r\n\r\n" ++ body
      +fuel = Nat.add(need(rest), extra)
      +j = Heads.header_index(raw)
      +len = Heads.header_index_nat(v, raw, tail, bound, text, valid, room, wide)
      ok_head = Heads.head(v, j, d, dlen, n, f, c, body, out, bound, valid, room, wide, nf4, text, len, Heads.cap_ok(cap, j, raw, cap_actual, len, within), no_cr, hn, hf, hc)
      ok_after = Boundary.open_step(v, d, dlen, out, Slice.drop_zero(v, bound, valid, room, wide), Boundary.marker_line(v, raw ++ tail, bound, valid, room, wide, text))
      unpack_step(fuel, v, part, b, dlen, out, rest, bound,
        Window.use_rest(Advanced(fuel, v, part, b, dlen, out, rest, bound), v, U32.add(j, 4), body, bound,
          Heads.remainder(v, raw, body, bound, valid, room, wide, text, len),
          seen => clean_body => fits_body =>
            advance_part(fuel, v, part, b, dlen, out, rest, bound, wide, clean, fit, nf, dlen_nat, clear, ok_after, ok_head, seen, clean_body, fits_body)),
        rem => safe => fits =>
          after(rest, extra, next_view(v, part, dlen), b, dlen, add_items(part, out), bound, cap, wide, cap_actual,
            nf, nf4, dlen_nat, tail_allow, tail_lossless, tail_cap, rem, safe, fits))
