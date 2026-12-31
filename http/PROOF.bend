import Base
import ./pure.bend as Http
import ./LAWS.bend as Laws
import bend-kit-url@0.4.3.0/url.bend as Url
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import ./request-proof.bend as Request
import ./chunk-proof.bend as Chunk
import ./serve-proof.bend as Serve
import ./response-proof.bend as Response
import ./chunk-refinement-proof.bend as ChunkRefinement
import ./chunk-compose-proof.bend as ChunkCompose
import ./scan-proof.bend as Scan
import ./scan-word-proof.bend as Scalar
import ./head-append-proof.bend as HeadAppend
import ./head-driver-proof.bend as HeadDriver
import ./head-cut-proof.bend as HeadCut
import ./driver-cut-proof.bend as DriverCut
import ./packed-input-proof.bend as PackedInput
import ./body-concat-proof.bend as BodyConcat
import ./close-driver-proof.bend as CloseDriver
import ./body-copy-proof.bend as BodyCopy
import ./fixed-copy-compose-proof.bend as FixedCopyCompose
import ./response-len-proof.bend as ResponseLen
import ./fixed-feed-proof.bend as FixedFeed
import ./chunk-response-run-proof.bend as ChunkResponseRun
import ./chunk-server-run-proof.bend as ChunkServerRun
import ./fixed-server-proof.bend as FixedServer
import ./serve-head-cap-proof.bend as ServeHeadCap
import ../bytes/search-hit-proof.bend as SearchHit
import ./serve-driver-proof.bend as ServeDriver
import ./response-driver-proof.bend as ResponseDriver
import ./response-body-driver-proof.bend as ResponseBodyDriver
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def head_packed(+n: U32, a: Array<U32>, +ws: Http.Block, ok: {U32.is_lt(0, n) == True{} : Bool}) ->
    {Http.head.packed(n, (a, ws)) == Http.head.unique(Http.head.scanned(ws,
      Scalar.scan(U32.to_nat(n), False{}, Bytes.peek(a, U32.sub(n, 1)), U32.sub(n, 1), 0, n, n, 0, 0, 0, 0, False{}, Http.HEnd{}))) : Http.Head}:
  %Scan.same(n, a, ok) : {Http.head.packed(n, (a, ws)) == Http.head.unique(Http.head.scanned(ws, _)) : Http.Head}
  {==}

def head_room(+k: Nat, h: MNat.lt(2n, k)) -> MNat.lt(String.length(Http.head.blank()), Lemmas.pow2(k)):
  Field.pow2_lt(2n, k, h)

def Laws.res_frame_split(xs, closed, head, bound):
  ResponseDriver.collapse(xs, closed, head, Lemmas.pow2(32n), bound,
    MNat.le_refl(Lemmas.pow2(32n)), head_room(32n, {==}), ResponseBodyDriver.cap_room())

def Laws.serve_frame_with_split(xs, max, cap, bound):
  ServeDriver.collapse(xs, max, cap, Lemmas.pow2(32n), bound,
    MNat.le_refl(Lemmas.pow2(32n)), head_room(32n, {==}))

def Laws.response_completed_prefix(prefix, tail, closed, head, res, done):
  Response.stable(prefix, tail, closed, head, res, done)

def Laws.serve_tail_remainder(prefix, tail, max, cap, body, rest, done):
  Serve.tail_remainder(prefix, tail, max, cap, body, rest, done)

def Laws.req_roundtrip(method, target, host, headers, body, limit, bound, fits, octets, boundary, valid):
  Request.roundtrip(method, target, host, headers, body, limit, bound, fits, octets, boundary, valid)

def Headers() -> Data:
  Http.Headers

def strip_and(+a: Bool, +b: Bool, l: {a == True{} : Bool}, r: {b == True{} : Bool}) ->
    {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, l) : {Bool.and(_, b) == True{} : Bool}
  %Equal.sym(Bool, b, True{}, r) : {Bool.and(True{}, _) == True{} : Bool}
  {==}

def strip_own(d: Bool, +tag: U32, +name: String, +value: String, +t: Headers,
    e: {d == Http.redirect.credential(String.to_lower(name)) : Bool}, ih: {Laws.credential_free(Http.list(t)) == True{} : Bool}) ->
    {Laws.credential_free(Http.list(Http.redirect.own(d, tag, name, value, t))) == True{} : Bool}:
  match d:
    case True{}:
      ih
    case False{}:
      strip_and(Bool.not(Http.redirect.credential(String.to_lower(name))), Laws.credential_free(Http.list(t)),
        (%e : {Bool.not(_) == True{} : Bool}; {==}), ih)

def strip_raw(d: Bool, +tag: U32, +src: Http.Block, +at: U32, +n: U32, +val: U32, +vlen: U32, +t: Headers,
    e: {d == Http.redirect.credential(String.to_lower(Http.block.text(src, at, n))) : Bool}, ih: {Laws.credential_free(Http.list(t)) == True{} : Bool}) ->
    {Laws.credential_free(Http.list(Http.redirect.raw(d, tag, src, at, n, val, vlen, t))) == True{} : Bool}:
  match d:
    case True{}:
      ih
    case False{}:
      strip_and(Bool.not(Http.redirect.credential(String.to_lower(Http.block.text(src, at, n)))), Laws.credential_free(Http.list(t)),
        (%e : {Bool.not(_) == True{} : Bool}; {==}), ih)

def strip_safe(+h: Headers) -> {Laws.credential_free(Http.list(Http.redirect.strip(h))) == True{} : Bool}:
  match h:
    case Http.HEnd{}:
      {==}
    case Http.HOwn{tag, +name, value, t}:
      strip_own(Http.redirect.credential(String.to_lower(name)), tag, name, value, Http.redirect.strip(t), {==}, strip_safe(t))
    case Http.HRaw{tag, +src, +at, +n, val, vlen, t}:
      strip_raw(Http.redirect.credential(String.to_lower(Http.block.text(src, at, n))), tag, src, at, n, val, vlen, Http.redirect.strip(t), {==}, strip_safe(t))

def redirect_origin(same: Bool, +h: Headers) ->
    {Bool.or(same, Laws.credential_free(Http.list(Http.redirect.cross(Bool.not(same), h)))) == True{} : Bool}:
  match same:
    case True{}:
      {==}
    case False{}:
      strip_safe(h)

def redirect_to(+next: Maybe<&2, Url.Abs>, +status: U32, +method: String, +from: Url.Abs, +h: Headers, body: Bytes.Bytes) ->
    {Laws.redirect_safe(from, Http.redirect.to(status, method, from, h, body, next)) == True{} : Bool}:
  match next:
    case None{}:
      {==}
    case Some{to}:
      drop = Bool.or(Bool.and(U32.is_eq(status, 303), Bool.not(String.eq(method, "HEAD"))), Bool.and(Bool.or(U32.is_eq(status, 301), U32.is_eq(status, 302)), String.eq(method, "POST")))
      redirect_origin(String.eq(Http.redirect.origin(from), Http.redirect.origin(to)), Bool.pick(Headers, drop, Http.redirect.del(["content-type", "content-encoding", "content-language", "content-location"], h), h))

def redirect_if(ok: Bool, status: U32, loc: String, method: String, +from: Url.Abs, h: Headers, body: Bytes.Bytes) ->
    {Laws.redirect_safe(from, Http.redirect.if(status, Http.Hop{method, from, h, body}, loc, ok)) == True{} : Bool}:
  match ok:
    case False{}:
      {==}
    case True{}:
      redirect_to(Url.resolve(from, loc), status, method, from, h, body)

def Laws.redirect_cross_origin_drops_creds(status, response, method, from, headers, body):
  redirect_if(Bool.and(Http.redirect.code(status), Http.has_header(response, "location")), status,
    Http.header(response, "location"), method, from, headers, body)

def Laws.chunk_decoder_feed_split(prefix, tail, state, acc):
  Chunk.split_feed(prefix, tail, state, acc)

def suffix_step(
  a: U32, -t: String, -e: Bool, -w: U32, -acc: String,
  ih: (&p: String -> {p ++ Http.body.of(Http.split_at_blank.go(t, e, w, acc)) == t : String})
) -> (&p: String -> {p ++ Http.body.of(Http.split_at_blank.go(t, e, w, acc)) == SCon{Chr{a}, t} : String}):
  (p, pf) = ih
  (SCon{Chr{a}, p}, Equal.cong(String, String, x => SCon{Chr{a}, x}, p ++ Http.body.of(Http.split_at_blank.go(t, e, w, acc)), t, pf))

def suffix_go(s: String, e: Bool, w: U32, acc: String) ->
  (&p: String -> {p ++ Http.body.of(Http.split_at_blank.go(s, e, w, acc)) == s : String}):
  match s:
    case SNil{}:
      ("", {==})
    case SCon{Chr{+a}, +t}:
      match e:
        case True{}:
          ("", {==})
        case False{}:
          +w2 = (w * 256 + a : U32)
          suffix_step(a, t, U32.is_eq(w2, 218762506), w2, SCon{Chr{a}, acc}, suffix_go(t, U32.is_eq(w2, 218762506), w2, SCon{Chr{a}, acc}))

def Laws.body_suffix(s):
  suffix_go(s, False{}, 0, SNil{})

def Laws.frame_head_request(b):
  match b:
    case SNil{}:
      {==}
    case SCon{Chr{a}, t}:
      {==}

def Laws.chunk_roundtrip(body, length, header):
  match body:
    case SNil{}:
      {==}
    case SCon{h, t}:
      +k = Bytes.count(body, 0)
      +head = Http.chunk.head(k)
      +tail = body ++ ("\r\n" ++ Http.chunk.end())
      +lead = Http.dc.feed(head, Http.dc.start(), "")
      %Equal.sym(Http.Dco, Http.dc.feed(head ++ tail, Http.dc.start(), ""), Chunk.resume(lead, tail),
          Laws.chunk_decoder_feed_split(head, tail, Http.dc.start(), "")) :
        {Http.chunk.decode.hold(Http.chunk.hold(_)) == Some{body} : Maybe<&2, String>}
      %Equal.sym(Http.Dco, lead, Http.Dco{Http.DcData{k}, "", ""}, header) :
        {Http.chunk.decode.hold(Http.chunk.hold(Chunk.resume(_, tail))) == Some{body} : Maybe<&2, String>}
      Chunk.exact_last(body, k, length)
