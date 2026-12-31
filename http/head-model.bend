# The head rules read one lookup at a time. Http.sv.split agrees with parsed, and Http.hs.split with res.parsed.
import Base
import ./pure.bend as Http
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes

def frame(+max: Nat, req: Http.Req, +v11: Bool, rest: Bytes.Bytes, te: Bool) -> Http.Turn:
  Http.Req{method, path, +headers, body} = req
  match te:
    case True{}:
      Http.sv.chunk(max, Http.Req{method, path, headers, body}, v11, 0, Http.dc.start(), Nil{}, rest)
    case False{}:
      Http.sv.cl(max, Http.Req{method, path, headers, body}, v11, rest, Http.parse_u32(Http.header(headers, "content-length")))

def expects(+v11: Bool, +headers: Http.Headers) -> Bool:
  Bool.and(v11, String.eq(String.to_lower(Http.header(headers, "expect")), "100-continue"))

def head(+max: Nat, +v11: Bool, rest: Bytes.Bytes, req: Http.Req) -> Http.Turn:
  Http.Req{method, path, +headers, body} = req
  Http.sv.cont(expects(v11, headers), frame(max, Http.Req{method, path, headers, body}, v11, rest, Http.has_header(headers, "transfer-encoding")))

def parsed(+max: Nat, +v11: Bool, rest: Bytes.Bytes, g: Http.Got) -> Http.Turn:
  match g:
    case Http.GotBad{}:
      Http.TurnFail{400}
    case Http.GotMore{}:
      Http.TurnFail{400}
    case Http.GotReq{req}:
      Http.TurnReq{req, rest, v11}
    case Http.GotHead{req}:
      head(max, v11, rest, req)

def rb.te(+h: Http.Headers, cl: Bool) -> Maybe<&2, Http.Rb>:
  match cl:
    case True{}:
      None{}
    case False{}:
      Some{Bool.pick(Http.Rb, String.eq(String.to_lower(Http.header.last(h, "transfer-encoding")), "chunked"), Http.RbChunk{Http.dc.start()}, Http.RbClose{})}

def rb.len(+h: Http.Headers, te: Bool) -> Maybe<&2, Http.Rb>:
  match te:
    case True{}:
      rb.te(h, Http.has_header(h, "content-length"))
    case False{}:
      Bool.pick(Maybe<&2, Http.Rb>, Http.has_header(h, "content-length"), Http.rb.cl(Http.parse_u32(Http.header(h, "content-length"))), Some{Http.RbClose{}})

# RFC 9112 §6.3: how the body of this response ends. None: it cannot be framed.
def rb.of(+h: Http.Headers, nobody: Bool) -> Maybe<&2, Http.Rb>:
  match nobody:
    case True{}:
      Some{Http.RbDone{}}
    case False{}:
      rb.len(h, Http.has_header(h, "transfer-encoding"))

def res.pick(interim: Bool, +head: Bool, +k: U32, +status: U32, +h: Http.Headers, rest: Bytes.Bytes) -> Http.Hs:
  match interim:
    case True{}:
      Http.hs.skip(U32.is_lt(k, 8), k, rest)
    case False{}:
      Http.hs.final(status, h, rest, rb.of(h, Http.frame.nobody(status, head)))

def res.done(+head: Bool, +k: U32, rest: Bytes.Bytes, res: Http.Res) -> Http.Hs:
  Http.Res{+status, +h, body} = res
  res.pick(Http.frame.interim(status), head, k, status, h, rest)

# The head alone, framed as a HEAD response so it stops at the blank line.
def res.whole(h: Http.Head) -> Http.Frame:
  Http.parse.res.lines(h, SNil{}, False{}, True{})

def res.parsed(+head: Bool, +k: U32, rest: Bytes.Bytes, f: Http.Frame) -> Http.Hs:
  match f:
    case Http.FrameDone{res}:
      res.done(head, k, rest, res)
    case Http.FrameBad{}:
      Http.HsBad{}
    case Http.FrameMore{}:
      Http.HsBad{}
