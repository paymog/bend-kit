import Base
import ./pure.bend as Http
import bend-kit-url@0.4.2.0/url.bend as Url
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import ./request-proof.bend as Request
import ./head-proof.bend as Head
import ./chunk-proof.bend as Chunk
import ./close-driver-proof.bend as Reads
import ./packed-input-proof.bend as Input
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# The response, including malformed and incomplete results, is independent
# of read boundaries when the joined input fits the packed buffer.
law res_frame_split:
  for +xs: List<&2, String>
  for +closed: Bool
  for +head: Bool
  for bound: Input.TextBound(Reads.flatten(xs), Lemmas.pow2(32n))
  {Http.res.frame(xs, closed, head) == Http.res.frame(Con{Reads.flatten(xs), Nil{}}, closed, head) : Http.Frame}

# Read boundaries do not change the request body or the complete unread
# remainder. The packed byte buffer requires total byte length + 3 < 2^32.
# This includes the caps used by serve.frame, which calls serve.frame.with.
# The default-specific statement hits the checker limit in bendlang/bend#1071.
law serve_frame_with_split:
  for +xs: List<&2, String>
  for +max: Nat
  for +cap: U32
  for bound: Input.TextBound(Reads.flatten(xs), Lemmas.pow2(32n))
  {Http.serve.frame.with(xs, max, cap) == Http.serve.frame.with(Con{Reads.flatten(xs), Nil{}}, max, cap) : Maybe<&1, String & String>}

# Every octet body survives a round trip when its encoded head is representable:
# the first blank line ends the head, the request line and fields are valid,
# and the framing fields declare the input's exact byte count.
law req_roundtrip:
  for +method: String
  for +target: String
  for +host: String
  for +headers: Request.Headers
  for +body: String
  for +limit: Nat
  for bound: MNat.lt(Nat.add(Nat.add(String.length(Request.wire_head(method, target, host, headers, body)), String.length(body)), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  for octets: {Packed.mask(body) == body : String}
  for boundary: {Head.ends(Packed.mask(Request.wire_head(method, target, host, headers, body)), 0, False{}) == True{} : Bool}
  for valid: Request.header_ok(Packed.mask(Request.wire_head(method, target, host, headers, body)), Bytes.count(body, 0))
  {Request.body_of(Http.parse(Bytes.to_string(Http.encode_req(method, target, host, headers, Bytes.from_string(body))))) ==
    Some{Bytes.from_string(body)} : Maybe<&1, Bytes.Bytes>}

# A representable chunk size consumes exactly its data, even when data contains
# CRLF, hex digits, or a last-chunk marker.
law chunk_roundtrip:
  for +body: String
  for length: {U32.to_nat(Bytes.count(body, 0)) == String.length(body) : Nat}
  for header: Chunk.header_ok(body)
  {Http.chunk.decode(Http.chunk.encode(body)) == Some{body} : Maybe<&2, String>}

# Header names are case-insensitive, including names in a directly constructed Hop.
def credential_free(h: Map<&2, List<&2, String>>) -> Bool:
  match h:
    case MTip{}:
      True{}
    case MLeaf{k, vs}:
      +lower = String.to_lower(k)
      Bool.not(Bool.or(String.eq(lower, "authorization"), Bool.or(String.eq(lower, "cookie"), String.eq(lower, "proxy-authorization"))))
    case MNode{pos, lo, hi}:
      Bool.and(credential_free(lo), credential_free(hi))

def redirect_safe(+from: Url.Abs, next: Maybe<&1, Http.Hop>) -> Bool:
  match next:
    case None{}:
      True{}
    case Some{Http.Hop{method, to, headers, body}}:
      Bool.or(String.eq(Http.redirect.origin(from), Http.redirect.origin(to)), credential_free(headers))

# A followed redirect can carry existing credentials only within its own origin.
# Destination-specific cookie-jar selection is separate from forwarded headers.
law redirect_cross_origin_drops_creds:
  for +status: U32
  for +response: Map<&2, List<&2, String>>
  for method: String
  for +from: Url.Abs
  for headers: Map<&2, List<&2, String>>
  for body: Bytes.Bytes
  {redirect_safe(from, Http.redirect(status, response, Http.Hop{method, from, headers, body})) == True{} : Bool}

# The chunk decoder preserves body, status, and remainder at every read boundary.
law chunk_decoder_feed_split:
  for +prefix: String
  for +tail: String
  for +state: Http.Dc
  for +acc: String
  {Http.dc.feed(prefix ++ tail, state, acc) == Chunk.resume(Http.dc.feed(prefix, state, acc), tail) : Http.Dco}

# A self-delimited response stays complete when later reads or EOF arrive.
law response_completed_prefix:
  for +prefix: List<&2, String>
  for +tail: List<&2, String>
  for +closed: Bool
  for +head: Bool
  for -res: Http.Res
  for done: {Http.res.frame(prefix, False{}, head) == Http.FrameDone{res} : Http.Frame}
  {Http.res.frame(List.append(&2, String, prefix, tail), closed, head) == Http.FrameDone{res} : Http.Frame}

# After a complete first request, any unread pieces belong entirely to its remainder.
law serve_tail_remainder:
  for +prefix: List<&2, String>
  for +tail: List<&2, String>
  for +max: Nat
  for +cap: U32
  for +body: String
  for +rest: String
  for done: {Http.serve.frame.with(prefix, max, cap) == Some{(body, rest)} : Maybe<&1, String & String>}
  {Http.serve.frame.with(List.append(&2, String, prefix, tail), max, cap) ==
    Some{(body, rest ++ Http.sv.frame.unread(tail))} : Maybe<&1, String & String>}

# LAW: the body is a suffix of the text.
law body_suffix:
  for +s: String
  exs p: String
  {p ++ Http.body(s) == s : String}

def body_of(f: Http.Frame) -> Maybe<&1, Bytes.Bytes>:
  match f:
    case Http.FrameDone{r}:
      Some{Http.res_body(Some{r})}
    case Http.FrameBad{}:
      None{}
    case Http.FrameMore{}:
      None{}

# RFC 9112 §6.3 (1): a HEAD response has no body, whatever Content-Length says.
law frame_head_request:
  for b: String
  {body_of(Http.frame("HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\n" ++ b, False{}, True{})) == Some{Bytes.from_string("")} : Maybe<&1, Bytes.Bytes>}
