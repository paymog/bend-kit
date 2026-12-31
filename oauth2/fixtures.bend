# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./pure.bend as O
import bend-kit-time@0.6.4.0/pure.bend as Time
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import bend-kit-int@0.3.3.0/int.bend as T9

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def octs(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{x, t}:
      SCon{Chr{x}, octs(t)}

def of(+xs: List<&2, U32>) -> Bytes.Bytes:
  Bytes.from_string(octs(xs))

def at(+s: U32) -> Time.Instant:
  Time.Instant.of_unix(Time.i64(s))

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t2(v: O.Err) -> String:
  match v:
    case O.ErrOAuth{x0, x1, x2}:
      "ErrOAuth{" ++ U32.show(x0) ++ ", " ++ show.str(x1) ++ ", " ++ show.str(x2) ++ "}"
    case O.ErrReply{x0, x1}:
      "ErrReply{" ++ U32.show(x0) ++ ", " ++ show.str(x1) ++ "}"
    case O.ErrState{}:
      "ErrState"

def show.t1(r: Result<&1, &1, O.Err, String>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.t2(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.str(v) ++ "}"

def show.t7(v: T9.I64) -> String:
  T9.I64.show(v)

def show.t6(v: Time.Instant) -> String:
  match v:
    case Time.Instant{x0, x1}:
      "Instant{" ++ show.t7(x0) ++ ", " ++ U32.show(x1) ++ "}"

def show.t5(m: Maybe<&2, Time.Instant>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t6(x) ++ "}"

def show.t4(v: O.Token) -> String:
  match v:
    case O.Token{x0, x1, x2, x3, x4}:
      "Token{" ++ show.str(Bytes.to_string(x0)) ++ ", " ++ show.str(x1) ++ ", " ++ show.str(x2) ++ ", " ++ show.str(x3) ++ ", " ++ show.t5(x4) ++ "}"

def show.t3(r: Result<&1, &1, O.Err, O.Token>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.t2(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.t4(v) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # RFC 7636 Appendix B: the 32 random octets encode to the verifier.
    fx("pkce_verifier_rfc7636", O.b64url(of([116, 24, 223, 180, 151, 153, 224, 37, 79, 250, 96, 125, 216, 173, 187, 186, 22, 212, 37, 77, 105, 214, 191, 240, 91, 88, 5, 88, 83, 132, 141, 121])), "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk")
    # RFC 7636 Appendix B: SHA-256 of that verifier encodes to the S256 challenge.
    fx("pkce_challenge_rfc7636", O.b64url(of([19, 211, 30, 150, 26, 26, 216, 236, 47, 22, 177, 12, 76, 152, 46, 8, 118, 168, 120, 173, 109, 241, 68, 86, 110, 225, 137, 74, 203, 112, 249, 195])), "E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM")
    # RFC 6749 §4.1.3 example credentials, as HTTP Basic.
    fx("basic_rfc6749", O.basic("s6BhdRkqt3", "gX1fBat3bV"), "Basic czZCaGRSa3F0MzpnWDFmQmF0M2JW")
    fx("callback_error", show.t1(O.callback("https://app.example/cb?error=access_denied&error_description=no&state=xyz", "xyz")), show.t1(Fail{O.ErrOAuth{0, "access_denied", "no"}}))
    # RFC 6749 §5.1.
    fx("parse_token", show.t3(O.parse(200, "", at(0), Bytes.from_string("{\"access_token\":\"2YotnFZFEjr1zCsicMWpAA\",\"token_type\":\"Bearer\",\"refresh_token\":\"tGzv3JOkF0XG5Qx2TlKWIA\",\"scope\":\"read\"}"))), show.t3(Done{O.Token{Bytes.from_string("2YotnFZFEjr1zCsicMWpAA"), "Bearer", "tGzv3JOkF0XG5Qx2TlKWIA", "read", None{}}}))
    # §6: a refresh reply without refresh_token keeps the old one.
    fx("parse_keeps_refresh", show.t3(O.parse(200, "old", at(0), Bytes.from_string("{\"access_token\":\"new\",\"token_type\":\"bearer\"}"))), show.t3(Done{O.Token{Bytes.from_string("new"), "bearer", "old", "", None{}}}))
    # expires_in counts from when the request was made; a string number counts too.
    fx("parse_expires", show.t3(O.parse(200, "", at(1000), Bytes.from_string("{\"access_token\":\"a\",\"token_type\":\"Bearer\",\"expires_in\":3600}"))), show.t3(Done{O.Token{Bytes.from_string("a"), "Bearer", "", "", Some{at(4600)}}}))
    fx("parse_expires_string", show.t3(O.parse(200, "", at(0), Bytes.from_string("{\"access_token\":\"a\",\"token_type\":\"BEARER\",\"expires_in\":\"60\"}"))), show.t3(Done{O.Token{Bytes.from_string("a"), "BEARER", "", "", Some{at(60)}}}))
    fx("parse_last_access", show.t3(O.parse(200, "", at(0), Bytes.from_string("{\"access_token\":\"old\",\"token_type\":\"Bearer\",\"access_token\":\"n\\u00e9w\"}"))), show.t3(Done{O.Token{of([110, 195, 169, 119]), "Bearer", "", "", None{}}}))
    fx("parse_empty_last_access", show.t3(O.parse(200, "", at(0), Bytes.from_string("{\"access_token\":\"a\",\"token_type\":\"Bearer\",\"access_token\":\"\"}"))), show.t3(Fail{O.ErrReply{200, "{\"access_token\":\"a\",\"token_type\":\"Bearer\",\"access_token\":\"\"}"}}))
    # §5.2.
    fx("parse_error", show.t3(O.parse(400, "", at(0), Bytes.from_string("{\"error\":\"invalid_grant\",\"error_description\":\"bad code\"}"))), show.t3(Fail{O.ErrOAuth{400, "invalid_grant", "bad code"}}))
    fx("parse_not_json", show.t3(O.parse(502, "", at(0), Bytes.from_string("<html>"))), show.t3(Fail{O.ErrReply{502, "<html>"}}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 12 fixtures")
