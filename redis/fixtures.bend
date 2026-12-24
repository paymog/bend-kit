# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./pure.bend as R
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def b(+s: String) -> Bytes.Bytes:
  Bytes.from_string(s)

def dec.end(ok: Bool, v: R.Val) -> Maybe<&1, R.Val>:
  match ok:
    case True{}:
      Some{v}
    case False{}:
      None{}

def dec.of(r: Bytes.Bytes & R.Step) -> Maybe<&1, R.Val>:
  (buf, s) = r
  Bytes.Bytes{+len, a} = buf
  match s:
    case R.Reply{v, +i}:
      dec.end(U32.is_eq(i, len), v)
    case R.More{}:
      None{}
    case R.Bad{}:
      None{}

# One whole reply that fills the bytes.
def dec(+s: String) -> Maybe<&1, R.Val>:
  dec.of(R.decode(b(s), 0))

def hexed(m: Maybe<&1, Bytes.Bytes>) -> Maybe<&2, String>:
  match m:
    case Some{x}:
      Some{Bytes.to_string(x)}
    case None{}:
      None{}

def enc(v: R.Val) -> Maybe<&2, String>:
  hexed(R.encode(v))

def step.of(r: Bytes.Bytes & R.Step) -> R.Step:
  (x, s) = r
  s

def step(+s: String, +i: U32) -> R.Step:
  step.of(R.decode(b(s), i))

def int(+hi: U32, +lo: U32) -> R.Val:
  R.Int{hi, lo}

# ---- fixtures

def nested() -> String:
  "|1\r\n+ttl\r\n:3600\r\n%2\r\n$1\r\nk\r\n*4\r\n:-7\r\n_\r\n#t\r\n$4\r\nv\r\n1\r\n+s\r\n~2\r\n,1.5\r\n=8\r\ntxt:a\r\nb\r\n"

def resp2() -> String:
  "*3\r\n$3\r\nGET\r\n$-1\r\n*-1\r\n"

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t1(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.str(x) ++ "}"

def show.t4(v: Bytes.Bytes) -> String:
  Bytes.to_hex(v)

def show.t6(m: Maybe<&1, Bytes.Bytes>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t4(x) ++ "}"

def show.t3(v: R.Val) -> String:
  show.t6(R.encode(v))

def show.t2(m: Maybe<&1, R.Val>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t3(x) ++ "}"

def show.t7(v: R.Step) -> String:
  match v:
    case R.Reply{x0, x1}:
      "Reply{" ++ show.t3(x0) ++ ", " ++ U32.show(x1) ++ "}"
    case R.More{}:
      "More"
    case R.Bad{}:
      "Bad"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # ---- the wire form
    fx("enc_nested", show.t1(enc(R.Attr{[R.Simple{b("ttl")}, int(0, 3600), R.Dict{[R.Bulk{b("k")}, R.Arr{[int(4294967295, 4294967289), R.Null{}, R.Boolean{True{}}, R.Bulk{b("v\r\n1")}]}, R.Simple{b("s")}, R.Set{[R.Double{b("1.5")}, R.Verbatim{b("txt"), b("a\r\nb")}]}]}]})), show.t1(Some{nested()}))
    fx("enc_command", Bytes.to_string(R.encode.command(R.args(["SET", "k", "v"]))), "*3\r\n$3\r\nSET\r\n$1\r\nk\r\n$1\r\nv\r\n")
    # ---- RESP2 replies and malformed input
    fx("dec_resp2_nulls", show.t2(dec(resp2())), show.t2(Some{R.Arr{[R.Bulk{b("GET")}, R.Null{}, R.Null{}]}}))
    fx("dec_int_overflow", show.t2(dec(":9223372036854775808\r\n")), show.t2(None{}))
    fx("dec_int_min", show.t2(dec(":-9223372036854775808\r\n")), show.t2(Some{int(2147483648, 0)}))
    fx("dec_next", show.t7(step("+a\r\n:1\r\n", 4)), show.t7(R.Reply{int(0, 1), 8}))
    fx("dec_bad_type", show.t7(step("?\r\n", 0)), show.t7(R.Bad{}))
    fx("dec_bad_length", show.t7(step("$3\r\nabcd\r\n", 0)), show.t7(R.Bad{}))
    fx("dec_bad_digit", show.t7(step("*1x\r\n", 0)), show.t7(R.Bad{}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 9 fixtures")
