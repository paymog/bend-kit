# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./codec.bend as C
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

def unhex(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case Some{x}:
      x
    case None{}:
      Bytes.new(0)

# Hex fixtures, as a capture tool prints them.
def x(+h: String) -> Bytes.Bytes:
  unhex(Bytes.from_hex(h))

def hex(m: C.Front) -> String:
  Bytes.to_hex(C.encode(m))

def hex.back(m: C.Back) -> String:
  Bytes.to_hex(C.encode.back(m))

def got.end(m: C.Back, r: C.Reader & U32) -> Maybe<&1, C.Back>:
  (rd, +k) = r
  Bool.pick(Maybe<&1, C.Back>, U32.is_eq(k, 0), Some{m}, None{})

# One message that uses up every byte read.
def got(r: C.Reader & C.Next) -> Maybe<&1, C.Back>:
  (rd, n) = r
  match n:
    case C.Got{m}:
      got.end(m, C.pending(rd))
    case C.Want{}:
      None{}
    case C.Bad{}:
      None{}

def step.of(r: C.Reader & C.Next) -> C.Next:
  (rd, n) = r
  n

def step(+h: String) -> C.Next:
  step.of(C.next(C.feed(C.reader(), x(h))))

# ---- fixtures

def id.field() -> C.Field:
  C.Field{b("id"), 16384, 1, 23, 4, 4294967295, 0}

def rfc.first() -> Bytes.Bytes:
  b("n,,n=user,r=rOprNGfwEbeRWgbNEkqO")

def missing() -> List<&1, C.Notice>:
  [C.Notice{83, b("ERROR")}, C.Notice{67, b("42P01")}, C.Notice{77, b("relation \"x\" does not exist")}]

def show.t5(v: Bytes.Bytes) -> String:
  Bytes.to_hex(v)

def show.t4(v: C.Param) -> String:
  match v:
    case C.Param{x0, x1}:
      "Param{" ++ show.t5(x0) ++ ", " ++ show.t5(x1) ++ "}"

def show.t3.go(xs: List<&1, C.Param>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.t4(h) ++ " " ++ show.t3.go(t)

def show.t3(xs: List<&1, C.Param>) -> String:
  "[" ++ show.t3.go(xs)

def show.t6.go(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      U32.show(h) ++ " " ++ show.t6.go(t)

def show.t6(xs: List<&2, U32>) -> String:
  "[" ++ show.t6.go(xs)

def show.t8(m: Maybe<&1, Bytes.Bytes>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t5(x) ++ "}"

def show.t7.go(xs: List<&1, Maybe<&1, Bytes.Bytes>>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.t8(h) ++ " " ++ show.t7.go(t)

def show.t7(xs: List<&1, Maybe<&1, Bytes.Bytes>>) -> String:
  "[" ++ show.t7.go(xs)

def show.t2(v: C.Front) -> String:
  match v:
    case C.Startup{x0}:
      "Startup{" ++ show.t3(x0) ++ "}"
    case C.SSLRequest{}:
      "SSLRequest"
    case C.Password{x0}:
      "Password{" ++ show.t5(x0) ++ "}"
    case C.SASLInitial{x0, x1}:
      "SASLInitial{" ++ show.t5(x0) ++ ", " ++ show.t5(x1) ++ "}"
    case C.SASLResponse{x0}:
      "SASLResponse{" ++ show.t5(x0) ++ "}"
    case C.Parse{x0, x1, x2}:
      "Parse{" ++ show.t5(x0) ++ ", " ++ show.t5(x1) ++ ", " ++ show.t6(x2) ++ "}"
    case C.Bind{x0, x1, x2, x3, x4}:
      "Bind{" ++ show.t5(x0) ++ ", " ++ show.t5(x1) ++ ", " ++ show.t6(x2) ++ ", " ++ show.t7(x3) ++ ", " ++ show.t6(x4) ++ "}"
    case C.Describe{x0, x1}:
      "Describe{" ++ U32.show(x0) ++ ", " ++ show.t5(x1) ++ "}"
    case C.Execute{x0, x1}:
      "Execute{" ++ show.t5(x0) ++ ", " ++ U32.show(x1) ++ "}"
    case C.Sync{}:
      "Sync"
    case C.CloseMsg{x0, x1}:
      "CloseMsg{" ++ U32.show(x0) ++ ", " ++ show.t5(x1) ++ "}"
    case C.Terminate{}:
      "Terminate"

def show.t1(m: Maybe<&1, C.Front>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t2(x) ++ "}"

def show.t11.go(xs: List<&1, Bytes.Bytes>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.t5(h) ++ " " ++ show.t11.go(t)

def show.t11(xs: List<&1, Bytes.Bytes>) -> String:
  "[" ++ show.t11.go(xs)

def show.t13(v: C.Field) -> String:
  match v:
    case C.Field{x0, x1, x2, x3, x4, x5, x6}:
      "Field{" ++ show.t5(x0) ++ ", " ++ U32.show(x1) ++ ", " ++ U32.show(x2) ++ ", " ++ U32.show(x3) ++ ", " ++ U32.show(x4) ++ ", " ++ U32.show(x5) ++ ", " ++ U32.show(x6) ++ "}"

def show.t12.go(xs: List<&1, C.Field>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.t13(h) ++ " " ++ show.t12.go(t)

def show.t12(xs: List<&1, C.Field>) -> String:
  "[" ++ show.t12.go(xs)

def show.t15(v: C.Notice) -> String:
  match v:
    case C.Notice{x0, x1}:
      "Notice{" ++ U32.show(x0) ++ ", " ++ show.t5(x1) ++ "}"

def show.t14.go(xs: List<&1, C.Notice>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.t15(h) ++ " " ++ show.t14.go(t)

def show.t14(xs: List<&1, C.Notice>) -> String:
  "[" ++ show.t14.go(xs)

def show.t10(v: C.Back) -> String:
  match v:
    case C.AuthOk{}:
      "AuthOk"
    case C.AuthCleartext{}:
      "AuthCleartext"
    case C.AuthSASL{x0}:
      "AuthSASL{" ++ show.t11(x0) ++ "}"
    case C.AuthSASLContinue{x0}:
      "AuthSASLContinue{" ++ show.t5(x0) ++ "}"
    case C.AuthSASLFinal{x0}:
      "AuthSASLFinal{" ++ show.t5(x0) ++ "}"
    case C.AuthOther{x0, x1}:
      "AuthOther{" ++ U32.show(x0) ++ ", " ++ show.t5(x1) ++ "}"
    case C.ParameterStatus{x0, x1}:
      "ParameterStatus{" ++ show.t5(x0) ++ ", " ++ show.t5(x1) ++ "}"
    case C.BackendKeyData{x0, x1}:
      "BackendKeyData{" ++ U32.show(x0) ++ ", " ++ U32.show(x1) ++ "}"
    case C.ReadyForQuery{x0}:
      "ReadyForQuery{" ++ U32.show(x0) ++ "}"
    case C.RowDescription{x0}:
      "RowDescription{" ++ show.t12(x0) ++ "}"
    case C.DataRow{x0}:
      "DataRow{" ++ show.t7(x0) ++ "}"
    case C.CommandComplete{x0}:
      "CommandComplete{" ++ show.t5(x0) ++ "}"
    case C.ErrorResponse{x0}:
      "ErrorResponse{" ++ show.t14(x0) ++ "}"
    case C.NoticeResponse{x0}:
      "NoticeResponse{" ++ show.t14(x0) ++ "}"
    case C.ParseComplete{}:
      "ParseComplete"
    case C.BindComplete{}:
      "BindComplete"
    case C.CloseComplete{}:
      "CloseComplete"
    case C.NoData{}:
      "NoData"
    case C.EmptyQuery{}:
      "EmptyQuery"
    case C.PortalSuspended{}:
      "PortalSuspended"
    case C.Other{x0, x1}:
      "Other{" ++ U32.show(x0) ++ ", " ++ show.t5(x1) ++ "}"

def show.t9(m: Maybe<&1, C.Back>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t10(x) ++ "}"

def show.t16(v: C.Next) -> String:
  match v:
    case C.Got{x0}:
      "Got{" ++ show.t10(x0) ++ "}"
    case C.Want{}:
      "Want"
    case C.Bad{}:
      "Bad"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # ---- frontend wire bytes
    fx("enc_startup", hex(C.Startup{[C.Param{b("user"), b("alice")}, C.Param{b("database"), b("app")}]}), "00000021000300007573657200616c696365006461746162617365006170700000")
    fx("enc_ssl_request", hex(C.SSLRequest{}), "0000000804d2162f")
    fx("enc_password", hex(C.Password{b("secret")}), "700000000b73656372657400")
    fx("enc_sasl_initial", hex(C.SASLInitial{b("SCRAM-SHA-256"), rfc.first()}), "7000000036534352414d2d5348412d32353600000000206e2c2c6e3d757365722c723d724f70724e476677456265525767624e456b714f")
    fx("enc_sasl_response", hex(C.SASLResponse{b("c=biws,r=x")}), "700000000e633d626977732c723d78")
    fx("enc_parse", hex(C.Parse{b(""), b("SELECT $1::int"), [23]}), "500000001a0053454c4543542024313a3a696e7400000100000017")
    fx("enc_bind", hex(C.Bind{b(""), b(""), [], [Some{b("42")}, None{}], []}), "4200000016000000000002000000023432ffffffff0000")
    fx("enc_describe", hex(C.Describe{80, b("")}), "44000000065000")
    fx("enc_execute", hex(C.Execute{b(""), 0}), "45000000090000000000")
    fx("enc_sync", hex(C.Sync{}), "5300000004")
    fx("enc_close", hex(C.CloseMsg{83, b("s1")}), "430000000853733100")
    fx("enc_terminate", hex(C.Terminate{}), "5800000004")
    fx("dec_front_trailing", show.t1(C.decode.front(1, x("530000000400"))), show.t1(None{}))
    fx("dec_front_bad_kind", show.t1(C.decode.front(1, x("44000000065800"))), show.t1(None{}))
    # ---- backend wire bytes
    fx("enc_auth_ok", hex.back(C.AuthOk{}), "520000000800000000")
    fx("enc_auth_sasl", hex.back(C.AuthSASL{[b("SCRAM-SHA-256")]}), "52000000170000000a534352414d2d5348412d3235360000")
    fx("enc_row_description", hex.back(C.RowDescription{[id.field()]}), "540000001b0001696400000040000001000000170004ffffffff0000")
    fx("enc_data_row", hex.back(C.DataRow{[Some{b("42")}, None{}, Some{b("")}]}), "44000000140003000000023432ffffffff00000000")
    fx("enc_error", hex.back(C.ErrorResponse{missing()}), "4500000030534552524f5200433432503031004d72656c6174696f6e2022782220646f6573206e6f742065786973740000")
    # MD5 (code 5) is out of scope: it arrives typed, with its salt.
    fx("dec_auth_md5", show.t9(got(C.next(C.feed(C.reader(), x("520000000c0000000501020304"))))), show.t9(Some{C.AuthOther{5, x("01020304")}}))
    # ---- framing and malformed bodies
    fx("dec_short_length", show.t16(step("5a00000003")), show.t16(C.Bad{}))
    fx("dec_huge_length", show.t16(step("447fffffff")), show.t16(C.Bad{}))
    fx("dec_bad_status", show.t16(step("5a0000000558")), show.t16(C.Bad{}))
    fx("dec_no_nul", show.t16(step("430000000541")), show.t16(C.Bad{}))
    fx("dec_trailing", show.t16(step("520000000c0000000000000000")), show.t16(C.Bad{}))
    fx("dec_col_overrun", show.t16(step("440000000b00010000000541")), show.t16(C.Bad{}))
    fx("dec_col_negative", show.t16(step("440000000b0001fffffffe41")), show.t16(C.Bad{}))
    fx("dec_notice_unterminated", show.t16(step("450000000b534552524f5200")), show.t16(C.Bad{}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 28 fixtures")
