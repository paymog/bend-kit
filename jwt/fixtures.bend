# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./pure.bend as Jwt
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

def show.err(e: Jwt.Err) -> String:
  match e:
    case Jwt.Malformed{}:
      "Malformed"
    case Jwt.AlgMismatch{}:
      "AlgMismatch"
    case Jwt.Crit{}:
      "Crit"
    case Jwt.KeyType{}:
      "KeyType"
    case Jwt.WeakKey{}:
      "WeakKey"
    case Jwt.BadSig{}:
      "BadSig"
    case Jwt.BadClaim{}:
      "BadClaim"
    case Jwt.Expired{}:
      "Expired"
    case Jwt.NotYet{}:
      "NotYet"
    case Jwt.Future{}:
      "Future"
    case Jwt.BadIss{}:
      "BadIss"
    case Jwt.BadAud{}:
      "BadAud"
    case Jwt.NoKey{}:
      "NoKey"
    case Jwt.Crypto{c, w}:
      "Crypto " ++ U32.show(c) ++ " " ++ w

def show.res(r: Result<&1, &1, Jwt.Err, Unit>) -> String:
  match r:
    case Fail{e}:
      show.err(e)
    case Done{u}:
      "Done"

def show.u32(m: Maybe<&2, U32>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some " ++ U32.show(x)

def show.str(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "None"
    case Some{s}:
      "Some " ++ s

def show.jwk(m: Maybe<&2, Jwt.Jwk>) -> String:
  match m:
    case None{}:
      "None"
    case Some{Jwt.Jwk{kid, rsa, alg, a, b}}:
      "Jwk " ++ kid ++ " " ++ Bool.show(rsa) ++ " " ++ alg ++ " " ++ a ++ " " ++ b

# Pure halves: base64url, NumericDate, header and claim checks, and JWKS key choice.
# check.bend verifies the RFC 7515 signatures and signs round trips, which need libcrypto.

def bytes(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{h, t}:
      SCon{Chr{h}, bytes(t)}

def of(+s: String) -> Bytes.Bytes:
  Bytes.from_string(s)

def dec(m: Maybe<&1, Bytes.Bytes>) -> Maybe<&2, String>:
  match m:
    case None{}:
      None{}
    case Some{b}:
      Some{Bytes.to_string(b)}

# RFC 7515 A.1: the HS256 JWS of the RFC 7519 §3.1 claims.
def rfc() -> String:
  "eyJ0eXAiOiJKV1QiLA0KICJhbGciOiJIUzI1NiJ9.eyJpc3MiOiJqb2UiLA0KICJleHAiOjEzMDA4MTkzODAsDQogImh0dHA6Ly9leGFtcGxlLmNvbS9pc19yb290Ijp0cnVlfQ.dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk"

def hs() -> Jwt.Policy:
  Jwt.policy(Jwt.HS256{})

def keyset() -> List<&2, Jwt.Jwk>:
  Maybe.default(&2, List<&2, Jwt.Jwk>, Jwt.jwks.parse(of("{\"keys\":[{\"kty\":\"RSA\",\"kid\":\"k1\",\"use\":\"enc\",\"n\":\"AA\",\"e\":\"AQAB\"},{\"kty\":\"RSA\",\"kid\":\"k1\",\"alg\":\"RS256\",\"n\":\"nn\",\"e\":\"AQAB\"},{\"kty\":\"EC\",\"kid\":\"e1\",\"crv\":\"P-384\",\"x\":\"AA\",\"y\":\"AA\"},{\"kty\":\"EC\",\"kid\":\"e1\",\"crv\":\"P-256\",\"x\":\"xx\",\"y\":\"yy\"},{\"kty\":\"oct\",\"kid\":\"h1\",\"k\":\"AA\"}]}")), Nil{})

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # base64url (RFC 4648 §5), as RFC 7515 §2 uses it: RFC 7515 A.1's header and signature.
    fx("b64u_rfc_header", show.str(dec(Jwt.unb64u("eyJ0eXAiOiJKV1QiLA0KICJhbGciOiJIUzI1NiJ9"))), show.str(Some{"{\"typ\":\"JWT\",\r\n \"alg\":\"HS256\"}"}))
    fx("b64u_rfc_signature", Jwt.b64u(of(bytes([116, 24, 223, 180, 151, 153, 224, 37, 79, 250, 96, 125, 216, 173, 187, 186, 22, 212, 37, 77, 105, 214, 191, 240, 91, 88, 5, 88, 83, 132, 141, 121]))), "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk")
    # RFC 4648 §3.5: pad bits must be 0, so "Zh" is not the canonical text of "f".
    fx("b64u_rejects_pad_bits", show.str(dec(Jwt.unb64u("Zh"))), show.str(None{}))
    fx("b64u_rejects_one_char_group", show.str(dec(Jwt.unb64u("Zm9vY"))), show.str(None{}))
    # NumericDate (RFC 7519 §2): whole seconds, fractions rounded up, the U32 top as a cap.
    fx("secs_whole", show.u32(Jwt.secs("1300819380")), show.u32(Some{1300819380}))
    fx("secs_fraction_up", show.u32(Jwt.secs("1300819380.25")), show.u32(Some{1300819381}))
    fx("secs_zero_fraction", show.u32(Jwt.secs("1300819380.000")), show.u32(Some{1300819380}))
    fx("secs_cap", show.u32(Jwt.secs("99999999999")), show.u32(Some{4294967295}))
    fx("secs_negative", show.u32(Jwt.secs("-1")), show.u32(None{}))
    fx("secs_exponent", show.u32(Jwt.secs("1e3")), show.u32(None{}))
    # RFC 7519 §3.1 claims under RFC 7515 A.1's header: exp is 1300819380 and iss is "joe".
    fx("rfc_before_exp", show.res(Jwt.inspect(hs(), rfc(), 1300819379)), show.res(Done{Unit{}}))
    fx("rfc_at_exp", show.res(Jwt.inspect(hs(), rfc(), 1300819380)), show.res(Fail{Jwt.Expired{}}))
    fx("rfc_leeway", show.res(Jwt.inspect(Jwt.leeway(hs(), 60), rfc(), 1300819439)), show.res(Done{Unit{}}))
    fx("rfc_past_leeway", show.res(Jwt.inspect(Jwt.leeway(hs(), 60), rfc(), 1300819440)), show.res(Fail{Jwt.Expired{}}))
    fx("rfc_iss", show.res(Jwt.inspect(Jwt.iss(hs(), "joe"), rfc(), 1300819000)), show.res(Done{Unit{}}))
    fx("rfc_wrong_iss", show.res(Jwt.inspect(Jwt.iss(hs(), "bob"), rfc(), 1300819000)), show.res(Fail{Jwt.BadIss{}}))
    # RFC 7519 §4.1.3: wanting an audience the token lacks fails.
    fx("rfc_missing_aud", show.res(Jwt.inspect(Jwt.aud(hs(), "a"), rfc(), 1300819000)), show.res(Fail{Jwt.BadAud{}}))
    # {"typ":"JWT"}: no alg at all.
    fx("alg_missing", show.res(Jwt.inspect(hs(), "eyJ0eXAiOiJKV1QifQ.e30.c2ln", 0)), show.res(Fail{Jwt.Malformed{}}))
    # {"alg":"HS256","alg":"none"}: a repeated name fails, rather than trusting either one.
    fx("header_dup", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiIsImFsZyI6Im5vbmUifQ.e30.c2ln", 0)), show.res(Fail{Jwt.Malformed{}}))
    fx("header_crit", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiIsImNyaXQiOlsiZXhwIl0sImV4cCI6MX0.e30.c2ln", 0)), show.res(Fail{Jwt.Crit{}}))
    fx("header_b64", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiIsImI2NCI6ZmFsc2V9.e30.c2ln", 0)), show.res(Fail{Jwt.Crit{}}))
    # {"aud":["a","b"],"exp":2000}
    fx("aud_in_array", show.res(Jwt.inspect(Jwt.aud(hs(), "b"), "eyJhbGciOiJIUzI1NiJ9.eyJhdWQiOlsiYSIsImIiXSwiZXhwIjoyMDAwfQ.c2ln", 1000)), show.res(Done{Unit{}}))
    fx("aud_wrong", show.res(Jwt.inspect(Jwt.aud(hs(), "c"), "eyJhbGciOiJIUzI1NiJ9.eyJhdWQiOlsiYSIsImIiXSwiZXhwIjoyMDAwfQ.c2ln", 1000)), show.res(Fail{Jwt.BadAud{}}))
    # A token for some audience, checked by a verifier that names none.
    fx("aud_unwanted", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJhdWQiOlsiYSIsImIiXSwiZXhwIjoyMDAwfQ.c2ln", 1000)), show.res(Fail{Jwt.BadAud{}}))
    # {"aud":"a"}
    fx("aud_string", show.res(Jwt.inspect(Jwt.aud(hs(), "a"), "eyJhbGciOiJIUzI1NiJ9.eyJhdWQiOiJhIn0.c2ln", 0)), show.res(Done{Unit{}}))
    # {"nbf":1000,"iat":900}
    fx("nbf_early", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJuYmYiOjEwMDAsImlhdCI6OTAwfQ.c2ln", 999)), show.res(Fail{Jwt.NotYet{}}))
    fx("nbf_reached", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJuYmYiOjEwMDAsImlhdCI6OTAwfQ.c2ln", 1000)), show.res(Done{Unit{}}))
    fx("nbf_leeway", show.res(Jwt.inspect(Jwt.leeway(hs(), 5), "eyJhbGciOiJIUzI1NiJ9.eyJuYmYiOjEwMDAsImlhdCI6OTAwfQ.c2ln", 995)), show.res(Done{Unit{}}))
    # {"iat":1100}: issued in the future.
    fx("iat_future", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJpYXQiOjExMDB9.c2ln", 1000)), show.res(Fail{Jwt.Future{}}))
    # {"exp":1000.5}: valid at 1000, expired at 1001.
    fx("exp_fraction_valid", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJleHAiOjEwMDAuNX0.c2ln", 1000)), show.res(Done{Unit{}}))
    fx("exp_fraction_expired", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJleHAiOjEwMDAuNX0.c2ln", 1001)), show.res(Fail{Jwt.Expired{}}))
    # {"exp":"1000"} and {"exp":1e3}: a time that is not a plain number fails.
    fx("exp_string", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJleHAiOiIxMDAwIn0.c2ln", 0)), show.res(Fail{Jwt.BadClaim{}}))
    fx("exp_exponent", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJleHAiOjFlM30.c2ln", 0)), show.res(Fail{Jwt.BadClaim{}}))
    # Claims that are [1], not an object.
    fx("claims_not_object", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.WzFd.c2ln", 0)), show.res(Fail{Jwt.Malformed{}}))
    fx("two_segments", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.e30", 0)), show.res(Fail{Jwt.Malformed{}}))
    # U+0165 is 'e' in its low octet.
    fx("every_url_char", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.e30.ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_", 0)), show.res(Done{Unit{}}))
    fx("wide_char", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.\u{165}30.c2ln", 0)), show.res(Fail{Jwt.Malformed{}}))
    fx("padded_segment", show.res(Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.e30=.c2ln", 0)), show.res(Fail{Jwt.Malformed{}}))
    # JWKS: an enc key and a P-384 key under the same kids are skipped; oct keys are never used.
    fx("jwks_rsa_sig_key", show.jwk(Jwt.jwk.pick(keyset(), "k1", Jwt.RS256{})), show.jwk(Some{Jwt.Jwk{"k1", True{}, "RS256", "nn", "AQAB"}}))
    fx("jwks_ec_p256", show.jwk(Jwt.jwk.pick(keyset(), "e1", Jwt.ES256{})), show.jwk(Some{Jwt.Jwk{"e1", False{}, "", "xx", "yy"}}))
    fx("jwks_kty_mismatch", show.jwk(Jwt.jwk.pick(keyset(), "k1", Jwt.ES256{})), show.jwk(None{}))
    fx("jwks_no_oct", show.jwk(Jwt.jwk.pick(keyset(), "h1", Jwt.HS256{})), show.jwk(None{}))

def run.part1() -> IO(Unit):
  do IO<Unit>:
    fx("jwks_unknown_kid", show.jwk(Jwt.jwk.pick(keyset(), "k2", Jwt.RS256{})), show.jwk(None{}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    run.part1()
    IO.print("PASS 43 fixtures")
