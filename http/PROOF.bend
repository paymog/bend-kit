import Base
import ./pure.bend as Http
import ./LAWS.bend as Laws
import bend-kit-url@0.4.1.0/url.bend as Url
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./request-proof.bend as Request
import ./chunk-proof.bend as Chunk
import ./serve-proof.bend as Serve
import ./response-proof.bend as Response
import ./chunk-refinement-proof.bend as ChunkRefinement
import ./head-append-proof.bend as HeadAppend

def Laws.response_completed_prefix(prefix, tail, closed, head, res, done):
  Response.stable(prefix, tail, closed, head, res, done)

def Laws.serve_tail_remainder(prefix, tail, max, cap, body, rest, done):
  Serve.tail_remainder(prefix, tail, max, cap, body, rest, done)

def Laws.req_roundtrip(method, target, host, headers, body, limit, bound, fits, octets, boundary, valid):
  Request.roundtrip(method, target, host, headers, body, limit, bound, fits, octets, boundary, valid)

def Headers() -> Data:
  Map<&2, List<&2, String>>

def strip_and(+a: Bool, +b: Bool, l: {a == True{} : Bool}, r: {b == True{} : Bool}) ->
    {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, l) : {Bool.and(_, b) == True{} : Bool}
  %Equal.sym(Bool, b, True{}, r) : {Bool.and(True{}, _) == True{} : Bool}
  {==}

def strip_join(+lo: Headers, +hi: Headers, +pos: Nat,
    l: {Laws.credential_free(lo) == True{} : Bool},
    r: {Laws.credential_free(hi) == True{} : Bool}) ->
    {Laws.credential_free(Http.redirect.join(lo, hi, pos)) == True{} : Bool}:
  match lo hi:
    case MTip{} MTip{}:
      {==}
    case MTip{} MLeaf{k, vs}:
      r
    case MTip{} MNode{p, a, b}:
      r
    case MLeaf{k, vs} MTip{}:
      l
    case MNode{p, a, b} MTip{}:
      l
    case MLeaf{k, vs} MLeaf{k2, vs2}:
      strip_and(Laws.credential_free(lo), Laws.credential_free(hi), l, r)
    case MLeaf{k, vs} MNode{p, a, b}:
      strip_and(Laws.credential_free(lo), Laws.credential_free(hi), l, r)
    case MNode{p, a, b} MLeaf{k, vs}:
      strip_and(Laws.credential_free(lo), Laws.credential_free(hi), l, r)
    case MNode{p, a, b} MNode{q, c, d}:
      strip_and(Laws.credential_free(lo), Laws.credential_free(hi), l, r)

def strip_leaf(d: Bool, +k: String, +vs: List<&2, String>, e: {d == Http.redirect.credential(k) : Bool}) ->
    {Laws.credential_free(Http.redirect.leaf(d, k, vs)) == True{} : Bool}:
  match d:
    case True{}:
      {==}
    case False{}:
      %e : {Bool.not(_) == True{} : Bool}
      {==}

def strip_safe(+h: Headers) -> {Laws.credential_free(Http.redirect.strip(h)) == True{} : Bool}:
  match h:
    case MTip{}:
      {==}
    case MLeaf{k, vs}:
      strip_leaf(Http.redirect.credential(k), k, vs, {==})
    case MNode{pos, lo, hi}:
      strip_join(Http.redirect.strip(lo), Http.redirect.strip(hi), pos, strip_safe(lo), strip_safe(hi))

def redirect_origin(same: Bool, +h: Headers) ->
    {Bool.or(same, Laws.credential_free(Http.redirect.cross(Bool.not(same), h))) == True{} : Bool}:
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

def chunk_split_empty(+tail: String, +state: Http.Dc, +acc: String) ->
    {Http.dc.feed(tail, state, acc) == Laws.chunk_resume(Http.Dco{state, acc, ""}, tail) : Http.Dco}:
  match tail state:
    case SNil{} Http.DcDone{}:
      {==}
    case SNil{} Http.DcBad{}:
      {==}
    case SCon{h, t} Http.DcDone{}:
      {==}
    case SCon{h, t} Http.DcBad{}:
      {==}
    case _ Http.DcSize{n, seen}:
      {==}
    case _ Http.DcExt{n}:
      {==}
    case _ Http.DcSizeLf{n}:
      {==}
    case _ Http.DcData{k}:
      {==}
    case _ Http.DcDataCr{}:
      {==}
    case _ Http.DcDataLf{}:
      {==}
    case _ Http.DcTr{j}:
      {==}

def Laws.chunk_decoder_feed_split(prefix, tail, state, acc):
  match prefix:
    case SNil{}:
      chunk_split_empty(tail, state, acc)
    case SCon{h, t}:
      match state:
        case Http.DcDone{}:
          {==}
        case Http.DcBad{}:
          {==}
        case Http.DcData{k}:
          Laws.chunk_decoder_feed_split(t, tail, Http.dc.data(k, 1), SCon{h, acc})
        case Http.DcSize{n, seen}:
          Laws.chunk_decoder_feed_split(t, tail, Http.dc.step(Http.DcSize{n, seen}, Http.dc.byte(h)), acc)
        case Http.DcExt{n}:
          Laws.chunk_decoder_feed_split(t, tail, Http.dc.step(Http.DcExt{n}, Http.dc.byte(h)), acc)
        case Http.DcSizeLf{n}:
          Laws.chunk_decoder_feed_split(t, tail, Http.dc.step(Http.DcSizeLf{n}, Http.dc.byte(h)), acc)
        case Http.DcDataCr{}:
          Laws.chunk_decoder_feed_split(t, tail, Http.dc.step(Http.DcDataCr{}, Http.dc.byte(h)), acc)
        case Http.DcDataLf{}:
          Laws.chunk_decoder_feed_split(t, tail, Http.dc.step(Http.DcDataLf{}, Http.dc.byte(h)), acc)
        case Http.DcTr{j}:
          Laws.chunk_decoder_feed_split(t, tail, Http.dc.step(Http.DcTr{j}, Http.dc.byte(h)), acc)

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

def Laws.parse_res_body():
  {==}

def Laws.cl_short_rejects():
  {==}

def Laws.chunk_hello():
  {==}

def Laws.chunk_many():
  {==}

def Laws.chunk_hex_case():
  {==}

def Laws.chunk_ext_ignored():
  {==}

def Laws.chunk_trailer():
  {==}

def Laws.chunk_short_rejects():
  {==}

def Laws.chunk_no_crlf_after_data_rejects():
  {==}

def Laws.chunk_unterminated_rejects():
  {==}

def Laws.chunk_bare_lf_rejects():
  {==}

def Laws.chunk_overflow_rejects():
  {==}

def Laws.parse_chunked_req():
  {==}

def Laws.frame_head_more():
  {==}

def Laws.frame_head_cut_bad():
  {==}

def Laws.frame_cl_more():
  {==}

def Laws.frame_cl_cut_bad():
  {==}

def Laws.frame_chunked_more():
  {==}

def Laws.frame_chunked_done():
  {==}

def Laws.frame_head_request(b):
  match b:
    case SNil{}:
      {==}
    case SCon{Chr{a}, t}:
      {==}

def Laws.frame_204():
  {==}

def Laws.frame_304():
  {==}

def Laws.frame_bad_status():
  {==}

def Laws.frame_chunk_bad_size():
  {==}

def Laws.frame_chunk_bad_data():
  {==}

def Laws.frame_chunk_bare_lf():
  {==}

def Laws.frame_chunk_size_more():
  {==}

def Laws.frame_cl_and_te():
  {==}

def Laws.frame_bad_length():
  {==}

def Laws.frame_te_gzip_more():
  {==}

def Laws.frame_te_gzip_close():
  {==}

def Laws.text_utf8():
  {==}

def Laws.json_flag():
  {==}

def Laws.json_utf8():
  {==}

def Laws.json_bad_utf8_none():
  {==}

def Laws.frame_100_waits():
  {==}

def Laws.frame_100_cut():
  {==}

def Laws.frame_100_then_ok():
  {==}

def Laws.frame_103_then_ok():
  {==}

def Laws.frame_101_final():
  {==}

def Laws.frame_interim_cap():
  {==}

def Laws.frame_interim_eight():
  {==}


def Laws.after_cl():
  {==}

def Laws.after_chunk():
  {==}

def Laws.after_close_none():
  {==}

def Laws.after_204():
  {==}
def Laws.req_post_guarded():
  {==}

def Laws.redirect_301_post_to_get():
  {==}

def Laws.redirect_302_get_kept():
  {==}

def Laws.redirect_303_put_to_get():
  {==}

def Laws.redirect_303_head_kept():
  {==}

def Laws.redirect_307_keeps_post():
  {==}

def Laws.redirect_308_keeps_put():
  {==}

def Laws.redirect_same_origin_keeps_creds():
  {==}

def Laws.redirect_200_none():
  {==}

def Laws.redirect_no_location_none():
  {==}

def Laws.redirect_other_scheme_none():
  {==}

def Laws.set_cookie_kept():
  {==}

def Laws.set_cookie_not_joined():
  {==}

def Laws.vary_kept():
  {==}

def Laws.req_head_more():
  {==}

def Laws.req_cl_more():
  {==}

def Laws.req_chunk_more():
  {==}

def Laws.req_chunk_bad():
  {==}

def Laws.req_te_other_bad():
  {==}

def Laws.req_http2_bad():
  {==}

def Laws.req_http10_no_host():
  {==}

def Laws.encode_204_nobody():
  {==}

def Laws.encode_head():
  {==}

def Laws.req_after_content_length():
  {==}

def Laws.req_after_chunked():
  {==}

def Laws.req_hint_complete():
  {==}

def Laws.chunk_feed_split():
  {==}

def Laws.chunk_feed_split_size():
  {==}

def Laws.chunk_suffix_pipelined():
  {==}

def Laws.decoded_gzip():
  {==}

def Laws.decoded_order():
  {==}

def Laws.decoded_unknown():
  {==}

def Laws.decoded_corrupt():
  {==}

def Laws.decoded_empty():
  {==}

def Laws.accept_enc_default():
  {==}

def Laws.accept_enc_caller():
  {==}

def Laws.serve_head_split():
  {==}

def Laws.serve_cl_pieces():
  {==}

def Laws.serve_chunk_run():
  {==}

def Laws.serve_cl_short():
  {==}

def Laws.loop_head_more_whole():
  {==}

def Laws.loop_head_cut_bad_whole():
  {==}

def Laws.loop_head_cut_bad_bytes():
  {==}

def Laws.loop_cl_more_whole():
  {==}

def Laws.loop_cl_more_bytes():
  {==}

def Laws.loop_cl_cut_bad_whole():
  {==}

def Laws.loop_cl_done_whole():
  {==}

def Laws.loop_cl_done_bytes():
  {==}

def Laws.loop_open_more_whole():
  {==}

def Laws.loop_open_close_whole():
  {==}

def Laws.loop_open_close_bytes():
  {==}

def Laws.loop_chunked_more_whole():
  {==}

def Laws.loop_chunked_more_bytes():
  {==}

def Laws.loop_chunked_done_whole():
  {==}

def Laws.loop_chunked_done_bytes():
  {==}

def Laws.loop_head_request_whole():
  {==}

def Laws.loop_head_request_bytes():
  {==}

def Laws.loop_304_whole():
  {==}

def Laws.loop_bad_status_whole():
  {==}

def Laws.loop_chunk_bad_size_whole():
  {==}

def Laws.loop_chunk_bad_data_whole():
  {==}

def Laws.loop_chunk_bad_data_bytes():
  {==}

def Laws.loop_chunk_cut_whole():
  {==}

def Laws.loop_chunk_cut_bytes():
  {==}

def Laws.loop_cl_and_te_whole():
  {==}

def Laws.loop_bad_length_whole():
  {==}

def Laws.loop_te_gzip_close_whole():
  {==}

def Laws.loop_te_gzip_close_bytes():
  {==}

def Laws.loop_100_then_ok_whole():
  {==}

def Laws.loop_100_then_ok_bytes():
  {==}

def Laws.loop_100_cut_whole():
  {==}

def Laws.loop_101_final_whole():
  {==}

def Laws.loop_interim_cap_whole():
  {==}

def Laws.loop_interim_eight_whole():
  {==}

def Laws.loop_cookies_whole():
  {==}

def Laws.loop_cookies_bytes():
  {==}

def Laws.loop_close_rest():
  {==}

def Laws.loop_cl_rest():
  {==}

def Laws.stream_len_split():
  {==}

def Laws.stream_len_more():
  {==}

def Laws.stream_chunk_piece():
  {==}

def Laws.stream_chunk_end():
  {==}

def Laws.stream_len_cut():
  {==}

def Laws.decoded_plain():
  {==}

def Laws.retry_connect():
  {==}

def Laws.retry_timeout():
  {==}

def Laws.retry_dns_stops():
  {==}

def Laws.retry_503():
  {==}

def Laws.retry_429_backoff():
  {==}

def Laws.retry_200_stops():
  {==}

def Laws.retry_post_stops():
  {==}

def Laws.retry_post_connect_stops():
  {==}

def Laws.retry_backoff():
  {==}

def Laws.retry_after_secs():
  {==}

def Laws.retry_after_date():
  {==}

def Laws.retry_after_bad():
  {==}

def Laws.retry_delay():
  {==}

def Laws.proxy_no_exact():
  {==}

def Laws.proxy_no_subdomain():
  {==}

def Laws.proxy_no_boundary():
  {==}

def Laws.proxy_no_port():
  {==}

def Laws.proxy_no_list():
  {==}

def Laws.proxy_no_wildcard():
  {==}

def Laws.proxy_no_ipv6():
  {==}

def Laws.proxy_absolute_request():
  {==}

def Laws.cookie_domain_match():
  {==}

def Laws.cookie_domain_scope():
  {==}

def Laws.cookie_path_match():
  {==}

def Laws.cookie_default_path():
  {==}

def Laws.cookie_path_scope():
  {==}

def Laws.cookie_date():
  {==}

def Laws.cookie_expiry():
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
      %Equal.sym(Http.Dco, Http.dc.feed(head ++ tail, Http.dc.start(), ""), Laws.chunk_resume(lead, tail),
          Laws.chunk_decoder_feed_split(head, tail, Http.dc.start(), "")) :
        {Http.chunk.decode.hold(Http.chunk.hold(_)) == Some{body} : Maybe<&2, String>}
      %Equal.sym(Http.Dco, lead, Http.Dco{Http.DcData{k}, "", ""}, header) :
        {Http.chunk.decode.hold(Http.chunk.hold(Laws.chunk_resume(_, tail))) == Some{body} : Maybe<&2, String>}
      Chunk.exact_last(body, k, length)
