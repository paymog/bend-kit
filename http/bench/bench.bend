# HTTP codec benchmark: parse and encode one fixed request and response (see README.md).
import Base
import ../../time/time.bend as Time
import ../http.bend as Http
import ../pure.bend as Pure
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes

def iters() -> Nat:
  20000n

def req_raw() -> String:
  "POST /api/v1/items?page=2&sort=name HTTP/1.1\r\nHost: example.com\r\nUser-Agent: Mozilla/5.0 (Macintosh; Intel Mac OS X 14_0) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0 Safari/537.36\r\nAccept: application/json, text/plain, */*\r\nAccept-Language: en-US,en;q=0.9\r\nAccept-Encoding: gzip, deflate, br\r\nContent-Type: application/json\r\nCookie: session=0123456789abcdef; theme=dark\r\nConnection: keep-alive\r\nContent-Length: 26\r\n\r\n{\"name\":\"widget\",\"qty\":12}"

def res_raw() -> String:
  "HTTP/1.1 200 OK\r\nDate: Fri, 25 Sep 2026 12:00:00 GMT\r\nServer: bend-kit\r\nContent-Type: application/json; charset=utf-8\r\nCache-Control: no-store\r\nX-Request-Id: 7f3c2a10-5b6e-4d8f-9a1b-2c3d4e5f6a7b\r\nContent-Length: 34\r\n\r\n{\"id\":42,\"name\":\"widget\",\"qty\":12}"

def len(s: String, n: U32) -> U32:
  match s:
    case SNil{}:
      n
    case SCon{h, t}:
      len(t, (n + 1 : U32))

# Checksum: the sum over lines of h = h*31 + c (u32), so header order does not count.
def hash(s: String, +h: U32, +acc: U32) -> U32:
  match s:
    case SNil{}:
      (acc + h : U32)
    case SCon{Chr{+c}, t}:
      +nl = U32.is_eq(c, 10)
      hash(t, Bool.pick(U32, nl, 0, (h * 31 + c : U32)), Bool.pick(U32, nl, (acc + h : U32), acc))

def blen(p: Bytes.Bytes & U32) -> U32:
  (b, n) = p
  n

# Per field line: name length + value length + 1.
def fields(xs: List<&2, Pure.Field>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{Pure.Field{name, value}, t}:
      fields(t, (acc + len(name, 0) + len(value, 0) + 1 : U32))

# fields, from the packed lengths, as the other parsers count.
def sizes(h: Pure.Headers, acc: U32) -> U32:
  match h:
    case Pure.HEnd{}:
      acc
    case Pure.HOwn{tag, name, value, t}:
      sizes(t, (acc + len(name, 0) + len(value, 0) + 1 : U32))
    case Pure.HRaw{tag, src, at, klen, val, vlen, t}:
      sizes(t, (acc + klen + vlen + 1 : U32))

def score.req(m: Maybe<&1, Pure.Req>) -> U32:
  match m:
    case None{}:
      0
    case Some{r}:
      Pure.Req{method, path, headers, body} = r
      (len(method, 0) + len(path, 0) + fields(Pure.list(headers), 0) + blen(Pure.length(body)) : U32)

def score.res(m: Maybe<&1, Pure.Res>) -> U32:
  match m:
    case None{}:
      0
    case Some{r}:
      Pure.Res{status, headers, body} = r
      (status + fields(Pure.list(headers), 0) + blen(Pure.length(body)) : U32)

def enc.req() -> Bytes.Bytes:
  Pure.encode_req("POST", "/api/v1/items?page=2&sort=name", "example.com",
    Pure.set(Pure.set(Pure.set(Pure.empty(), "user-agent", "bend-kit-bench/1.0"), "accept", "application/json"), "content-type", "application/json"),
    Pure.from_string("{\"name\":\"widget\",\"qty\":12}"))

def enc.res() -> Bytes.Bytes:
  Pure.encode(Pure.Res{200,
    Pure.set(Pure.set(Pure.set(Pure.set(Pure.empty(), "date", "Fri, 25 Sep 2026 12:00:00 GMT"), "server", "bend-kit"), "content-type", "application/json; charset=utf-8"), "cache-control", "no-store"),
    Pure.from_string("{\"id\":42,\"name\":\"widget\",\"qty\":12}")})

def loop.parse_req(n: Nat, +raw: String, acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      loop.parse_req(p, raw, (acc + score.req(Pure.parse(raw)) : U32))

# The server's own path: a socket piece in, a request out.
def score.turn(t: Pure.Turn) -> U32:
  match t:
    case Pure.TurnReq{Pure.Req{method, path, headers, body}, rest, v11}:
      (len(method, 0) + len(path, 0) + sizes(headers, 0) + blen(Pure.length(body)) : U32)
    case _:
      0

def loop.serve_req(n: Nat, r: Bytes.Bytes & Bytes.Bytes, acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      (raw, piece) = r
      loop.serve_req(p, Bytes.clone(raw), (acc + score.turn(Pure.sv.step(False{}, 1048576n, 65536, Pure.sv.none(), piece)) : U32))

# The client's own path: a socket piece in, a response out.
def score.rt(t: Pure.Rt) -> U32:
  match t:
    case Pure.RtDone{Pure.Res{status, headers, body}, rest}:
      (status + sizes(headers, 0) + blen(Pure.length(body)) : U32)
    case _:
      0

def loop.fetch_res(n: Nat, r: Bytes.Bytes & Bytes.Bytes, acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      (raw, piece) = r
      loop.fetch_res(p, Bytes.clone(raw), (acc + score.rt(Pure.rv.step(False{}, False{}, Pure.rv.start(), piece)) : U32))

def loop.parse_res(n: Nat, +raw: String, acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      loop.parse_res(p, raw, (acc + score.res(Pure.parse_res(raw)) : U32))

# Encode checksums: the total output length plus the hash of one output.
def loop.encode_req(n: Nat, acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      loop.encode_req(p, (acc + blen(Pure.length(enc.req())) : U32))

def loop.encode_res(n: Nat, acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      loop.encode_res(p, (acc + blen(Pure.length(enc.res())) : U32))

# Bend evaluates strictly: the sum is built before t1 is read.
def stop(+name: String, t0: Time.Duration, sum: U32, extra: U32) -> IO(Unit):
  do IO<Unit>:
    t1 : Time.Duration <- Time.mono()
    IO.print(name ++ "\t" ++ Time.Duration.show_ms(Time.Duration.sub(t1, t0)) ++ "\t" ++ U32.show((sum + extra : U32)))

# The output hash is built by the caller, before t0.
def op.encode_res(extra: U32) -> IO(Unit):
  do IO<Unit>:
    t0 : Time.Duration <- Time.mono()
    stop("encode_res", t0, loop.encode_res(iters(), 0), extra)

def op.encode_req(extra: U32) -> IO(Unit):
  do IO<Unit>:
    t0 : Time.Duration <- Time.mono()
    stop("encode_req", t0, loop.encode_req(iters(), 0), extra)

def op.parse_res(+raw: String) -> IO(Unit):
  do IO<Unit>:
    t0 : Time.Duration <- Time.mono()
    stop("parse_res", t0, loop.parse_res(iters(), raw, 0), 0)

def op.fetch_res(raw: Bytes.Bytes) -> IO(Unit):
  do IO<Unit>:
    t0 : Time.Duration <- Time.mono()
    stop("fetch_res", t0, loop.fetch_res(iters(), Bytes.clone(raw), 0), 0)

def op.parse_req(+raw: String) -> IO(Unit):
  do IO<Unit>:
    t0 : Time.Duration <- Time.mono()
    stop("parse_req", t0, loop.parse_req(iters(), raw, 0), 0)

def op.serve_req(raw: Bytes.Bytes) -> IO(Unit):
  do IO<Unit>:
    t0 : Time.Duration <- Time.mono()
    stop("serve_req", t0, loop.serve_req(iters(), Bytes.clone(raw), 0), 0)

def timed(serve_req: Bool, parse_req: Bool, fetch_res: Bool, parse_res: Bool, encode_req: Bool, encode_res: Bool) -> IO(Unit):
  match serve_req parse_req fetch_res parse_res encode_req encode_res:
    case True{} _ _ _ _ _:
      op.serve_req(Bytes.from_string(req_raw()))
    case False{} True{} _ _ _ _:
      op.parse_req(req_raw())
    case False{} False{} True{} _ _ _:
      op.fetch_res(Bytes.from_string(res_raw()))
    case False{} False{} False{} True{} _ _:
      op.parse_res(res_raw())
    case False{} False{} False{} False{} True{} _:
      op.encode_req(hash(Pure.to_string(enc.req()), 0, 0))
    case False{} False{} False{} False{} False{} True{}:
      op.encode_res(hash(Pure.to_string(enc.res()), 0, 0))
    case False{} False{} False{} False{} False{} False{}:
      IO.print("unknown operation")

def select(args: List<&1, String>) -> IO(Unit):
  match args:
    case Nil{}:
      IO.print("expected operation")
    case Con{+op, rest}:
      timed(String.eq(op, "serve_req"), String.eq(op, "parse_req"), String.eq(op, "fetch_res"), String.eq(op, "parse_res"), String.eq(op, "encode_req"), String.eq(op, "encode_res"))

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<&1, String> <- IO.args()
    select(List.tail(&1, String, args))
