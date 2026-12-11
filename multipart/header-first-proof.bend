import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as Packed
import ../bytes/search-proof.bend as Search
import ./multipart.bend as Mp
import ./header-text-proof.bend as Text
import ./header-roundtrip-proof.bend as Header
import ./search-frame-proof.bend as Frame

def escaped_cr.pick(q: Bool, r: Bool, l: Bool, +c: U32, h: {U32.is_eq(c, 13) == r : Bool}) ->
    Text.NoByte(Bool.pick(String, q, "%22", Bool.pick(String, r, "%0D", Bool.pick(String, l, "%0A", SCon{Chr{c}, SNil{}}))), 13):
  match q r l:
    case True{} _ _: ({==}, ({==}, ({==}, Unit{})))
    case False{} True{} _: ({==}, ({==}, ({==}, Unit{})))
    case False{} False{} True{}: ({==}, ({==}, ({==}, Unit{})))
    case False{} False{} False{}: (h, Unit{})

def escaped_cr(s: String) -> Text.NoByte(Mp.esc(s), 13):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c}, +t}:
      Text.no_byte_append(Mp.esc.one(c), Mp.esc(t), 13, escaped_cr.pick(U32.is_eq(c, 34), U32.is_eq(c, 13), U32.is_eq(c, 10), c, {==}), escaped_cr(t))

def disposition(f: Maybe<&2, String>, +n: String) -> Text.NoByte(Header.block(n, f, None{}), 13):
  match f:
    case None{}:
      +p : String = "Content-Disposition: form-data; name=\""
      +q : String = "\""
      Text.no_byte_append(p, Mp.esc(n) ++ q, 13, Text.no_byte_lit(p, 13, {==}),
        Text.no_byte_append(Mp.esc(n), q, 13, escaped_cr(n), Text.no_byte_lit(q, 13, {==})))
    case Some{+filename}:
      +p : String = "Content-Disposition: form-data; name=\""
      +m : String = "\"; filename=\""
      +q : String = "\""
      +end = Mp.esc(filename) ++ q
      Text.no_byte_append(p, Mp.esc(n) ++ (m ++ end), 13, Text.no_byte_lit(p, 13, {==}),
        Text.no_byte_append(Mp.esc(n), m ++ end, 13, escaped_cr(n),
          Text.no_byte_append(m, end, 13, Text.no_byte_lit(m, 13, {==}),
            Text.no_byte_append(Mp.esc(filename), q, 13, escaped_cr(filename), Text.no_byte_lit(q, 13, {==})))))

def sep(+tail: String) -> Frame.NoWindow("\r\n\r\n", "\r\n", SCon{Chr{67}, tail}):
  ({==}, ({==}, Unit{}))

def line(+s: String, +suffix: String, no_cr: Text.NoByte(s, 13)) -> Frame.NoWindow("\r\n\r\n", s, suffix):
  Frame.absent_head(s, suffix, 13, "\n\r\n", no_cr)

def ctype_line(+c: String, +suffix: String, no_cr: Text.NoByte(c, 13)) ->
    Frame.NoWindow("\r\n\r\n", "\r\nContent-Type: " ++ c, suffix):
  +p : String = "Content-Type: "
  +s = p ++ c
  Frame.clear_append("\r\n", s, suffix, "\r\n\r\n", sep("ontent-Type: " ++ (c ++ suffix)),
    line(s, suffix, Text.no_byte_append(p, c, 13, Text.no_byte_lit(p, 13, {==}), no_cr)))

def CTypeNoCR(c: Maybe<&2, String>) -> Type:
  match c:
    case None{}: Unit
    case Some{s}: Text.NoByte(s, 13)

def block(c: Maybe<&2, String>, +n: String, +f: Maybe<&2, String>, +suffix: String, safe: CTypeNoCR(c)) ->
    Frame.NoWindow("\r\n\r\n", Header.block(n, f, c), suffix):
  match c:
    case None{}:
      line(Header.block(n, f, None{}), suffix, disposition(f, n))
    case Some{+s}:
      +p : String = "Content-Disposition: "
      +v = Header.value(n, f)
      +mid = "\r\nContent-Type: " ++ s
      %Packed.append_assoc(p, v, mid) : Frame.NoWindow("\r\n\r\n", _, suffix)
      Frame.clear_append(p ++ v, mid, suffix, "\r\n\r\n", line(p ++ v, mid ++ suffix, disposition(f, n)), ctype_line(s, suffix, safe))

def opening_sep(c: Maybe<&2, String>, +n: String, +f: Maybe<&2, String>, +s: String) ->
    Frame.NoWindow("\r\n\r\n", "\r\n", Header.block(n, f, c) ++ s):
  match c:
    case None{}: sep(String.drop(Header.block(n, f, None{}) ++ s, 1n))
    case Some{+ct}: sep(String.drop(Header.block(n, f, Some{ct}) ++ s, 1n))

def first(+n: String, +f: Maybe<&2, String>, +c: Maybe<&2, String>, +body: String, safe: CTypeNoCR(c)) ->
    {Search.seek(("\r\n" ++ Header.block(n, f, c)) ++ ("\r\n\r\n" ++ body), "\r\n\r\n", 0n) == Some{String.length("\r\n" ++ Header.block(n, f, c))} : Maybe<&2, Nat>}:
  +p = Header.block(n, f, c)
  +s = "\r\n\r\n" ++ body
  Frame.first_match("\r\n" ++ p, s, "\r\n\r\n", N.le_add_right(4n, String.length(body)),
    Frame.clear_append("\r\n", p, s, "\r\n\r\n", opening_sep(c, n, f, s), block(c, n, f, s, safe)), {==})
