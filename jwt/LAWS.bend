import Base
import ./pure.bend as Jwt
import bend-kit-json@0.7.3.2/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ../bytes/bytes.bend as LB

def done(r: Result<&1, &1, Jwt.Err, Unit>) -> Bool:
  Result.is_done(&1, &1, Jwt.Err, Unit, r)

# The header's alg member as text, when the token parses.
def header_alg(r: Result<&1, &1, Jwt.Err, Jwt.Parts>) -> Maybe<&2, String>:
  match r:
    case Fail{e}:
      None{}
    case Done{Jwt.Parts{h, f, v, input, sig}}:
      Jwt.str(Jwt.field(h, "alg"))

# The spec of inspect: the header names exactly the pinned alg and no extension, and every registered claim
# has its type and holds at now. Times compare as naturals, so no U32 sum wraps.
def alg.ok(+want: String, m: Maybe<&2, Jwt.Lit>) -> Bool:
  match m:
    case Some{Jwt.LStr{s}}:
      String.eq(s, want)
    case _:
      False{}

def head.ok(+a: Jwt.Alg, +h: List<&2, Jwt.Field>) -> Bool:
  Bool.and(alg.ok(Jwt.alg.name(a), Jwt.field(h, "alg")), Bool.not(Bool.or(Jwt.has(h, "crit"), Jwt.has(h, "b64"))))

# exp (RFC 7519 §4.1.4): now is before exp plus leeway.
def exp.ok(+now: Nat, +lw: Nat, m: Maybe<&2, Jwt.Lit>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{Jwt.LNum{Some{t}}}:
      Nat.is_lt(now, Nat.add(U32.to_nat(t), lw))
    case Some{_}:
      False{}

# nbf and iat (RFC 7519 §4.1.5, §4.1.6): at most leeway seconds after now.
def since.ok(+now: Nat, +lw: Nat, m: Maybe<&2, Jwt.Lit>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{Jwt.LNum{Some{t}}}:
      Nat.is_le(U32.to_nat(t), Nat.add(now, lw))
    case Some{_}:
      False{}

# iss (RFC 7519 §4.1.1): a string, and the wanted one when the policy names one.
def iss.ok(want: Maybe<&2, String>, m: Maybe<&2, Jwt.Lit>) -> Bool:
  match want m:
    case None{} None{}:
      True{}
    case None{} Some{Jwt.LStr{s}}:
      True{}
    case Some{w} Some{Jwt.LStr{s}}:
      String.eq(Jwt.octets(w), s)
    case _ _:
      False{}

# aud (RFC 7519 §4.1.3): absent when the policy wants none; else one string or an array of them naming it.
def aud.ok(want: Maybe<&2, String>, m: Maybe<&2, Jwt.Lit>) -> Bool:
  match want m:
    case None{} None{}:
      True{}
    case Some{w} Some{Jwt.LStr{s}}:
      String.eq(s, Jwt.octets(w))
    case Some{w} Some{Jwt.LStrs{Some{xs}}}:
      Jwt.aud.has(xs, Jwt.octets(w))
    case _ _:
      False{}

def claims.ok(p: Jwt.Policy, +now: U32, +c: List<&2, Jwt.Field>) -> Bool:
  Jwt.Policy{a, +wi, +wa, +lw} = p
  +n = U32.to_nat(now)
  +l = U32.to_nat(lw)
  Bool.and(exp.ok(n, l, Jwt.field(c, "exp")), Bool.and(since.ok(n, l, Jwt.field(c, "nbf")),
    Bool.and(since.ok(n, l, Jwt.field(c, "iat")), Bool.and(iss.ok(wi, Jwt.field(c, "iss")), aud.ok(wa, Jwt.field(c, "aud"))))))

def accepts(+p: Jwt.Policy, r: Result<&1, &1, Jwt.Err, Jwt.Parts>, +now: U32) -> Bool:
  match r:
    case Fail{e}:
      False{}
    case Done{Jwt.Parts{+h, +f, v, input, sig}}:
      Bool.and(head.ok(Jwt.policy.alg(p), h), claims.ok(p, now, f))

# Alg confusion: inspect passes only a token whose header names the pinned alg. No alg.name is "none", so an
# unsigned token never passes, whatever its claims.
law alg_pinned:
  for +p: Jwt.Policy
  for +tok: String
  for +now: U32
  for ok: {Jwt.inspect(p, tok, now) == Done{Unit{}} : Result<&1, &1, Jwt.Err, Unit>}
  {header_alg(Jwt.parse(tok)) == Some{Jwt.alg.name(Jwt.policy.alg(p))} : Maybe<&2, String>}

# inspect passes exactly the tokens that parse and meet the spec above.
law inspect_spec:
  for +p: Jwt.Policy
  for +tok: String
  for +now: U32
  {done(Jwt.inspect(p, tok, now)) == accepts(p, Jwt.parse(tok), now) : Bool}

# unb64u accepts only canonical text: what it decodes encodes back to the same text, so two texts never
# decode to the same octets.
law b64u_canonical:
  for +s: String
  for b: Bytes.Bytes
  for h: {Jwt.unb64u(s) == Some{b} : Maybe<&1, Bytes.Bytes>}
  {Jwt.b64u(b) == s : String}

def url_digit(+c: U32) -> Bool:
  Bool.or(Bool.and(U32.is_le(65, c), U32.is_le(c, 90)),
    Bool.or(Bool.and(U32.is_le(97, c), U32.is_le(c, 122)),
      Bool.or(Bool.and(U32.is_le(48, c), U32.is_le(c, 57)),
        Bool.or(U32.is_eq(c, 45), U32.is_eq(c, 95)))))

def url_alphabet(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, t}:
      Bool.and(url_digit(c), url_alphabet(t))

# b64u writes only the RFC 4648 §5 alphabet, with no '=' padding. With b64u_canonical, unb64u refuses padded
# or standard-alphabet text.
law b64u_alphabet:
  for b: Bytes.Bytes
  {url_alphabet(Jwt.b64u(b)) == True{} : Bool}

# unb64u decodes what b64u makes, for every canonical buffer while its base64 length fits a U32.
# canonical is the bytes checkout's: the pinned hub bytes predates it.
law b64u_roundtrip:
  for +len: U32
  for buf: Array<U32>
  for valid: {LB.canonical(LB.Bytes{len, buf}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {Jwt.unb64u(Jwt.b64u(Bytes.Bytes{len, buf})) == Some{Bytes.Bytes{len, buf}} : Maybe<&1, Bytes.Bytes>}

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

# base64url (RFC 4648 §5), as RFC 7515 §2 uses it: RFC 7515 A.1's header and signature.
law b64u_rfc_header:
  {dec(Jwt.unb64u("eyJ0eXAiOiJKV1QiLA0KICJhbGciOiJIUzI1NiJ9")) == Some{"{\"typ\":\"JWT\",\r\n \"alg\":\"HS256\"}"} : Maybe<&2, String>}

law b64u_rfc_signature:
  {Jwt.b64u(of(bytes([116, 24, 223, 180, 151, 153, 224, 37, 79, 250, 96, 125, 216, 173, 187, 186, 22, 212, 37, 77, 105, 214, 191, 240, 91, 88, 5, 88, 83, 132, 141, 121]))) == "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk" : String}

# RFC 4648 §3.5: pad bits must be 0, so "Zh" is not the canonical text of "f".
law b64u_rejects_pad_bits:
  {dec(Jwt.unb64u("Zh")) == None{} : Maybe<&2, String>}

law b64u_rejects_one_char_group:
  {dec(Jwt.unb64u("Zm9vY")) == None{} : Maybe<&2, String>}

# NumericDate (RFC 7519 §2): whole seconds, fractions rounded up, the U32 top as a cap.
law secs_whole:
  {Jwt.secs("1300819380") == Some{1300819380} : Maybe<&2, U32>}

law secs_fraction_up:
  {Jwt.secs("1300819380.25") == Some{1300819381} : Maybe<&2, U32>}

law secs_zero_fraction:
  {Jwt.secs("1300819380.000") == Some{1300819380} : Maybe<&2, U32>}

law secs_cap:
  {Jwt.secs("99999999999") == Some{4294967295} : Maybe<&2, U32>}

law secs_negative:
  {Jwt.secs("-1") == None{} : Maybe<&2, U32>}

law secs_exponent:
  {Jwt.secs("1e3") == None{} : Maybe<&2, U32>}

# RFC 7519 §3.1 claims under RFC 7515 A.1's header: exp is 1300819380 and iss is "joe".
law rfc_before_exp:
  {Jwt.inspect(hs(), rfc(), 1300819379) == Done{Unit{}} : Result<&1, &1, Jwt.Err, Unit>}

law rfc_at_exp:
  {Jwt.inspect(hs(), rfc(), 1300819380) == Fail{Jwt.Expired{}} : Result<&1, &1, Jwt.Err, Unit>}

law rfc_leeway:
  {Jwt.inspect(Jwt.leeway(hs(), 60), rfc(), 1300819439) == Done{Unit{}} : Result<&1, &1, Jwt.Err, Unit>}

law rfc_past_leeway:
  {Jwt.inspect(Jwt.leeway(hs(), 60), rfc(), 1300819440) == Fail{Jwt.Expired{}} : Result<&1, &1, Jwt.Err, Unit>}

law rfc_iss:
  {Jwt.inspect(Jwt.iss(hs(), "joe"), rfc(), 1300819000) == Done{Unit{}} : Result<&1, &1, Jwt.Err, Unit>}

law rfc_wrong_iss:
  {Jwt.inspect(Jwt.iss(hs(), "bob"), rfc(), 1300819000) == Fail{Jwt.BadIss{}} : Result<&1, &1, Jwt.Err, Unit>}

# RFC 7519 §4.1.3: wanting an audience the token lacks fails.
law rfc_missing_aud:
  {Jwt.inspect(Jwt.aud(hs(), "a"), rfc(), 1300819000) == Fail{Jwt.BadAud{}} : Result<&1, &1, Jwt.Err, Unit>}

# {"typ":"JWT"}: no alg at all.
law alg_missing:
  {Jwt.inspect(hs(), "eyJ0eXAiOiJKV1QifQ.e30.c2ln", 0) == Fail{Jwt.Malformed{}} : Result<&1, &1, Jwt.Err, Unit>}

# {"alg":"HS256","alg":"none"}: a repeated name fails, rather than trusting either one.
law header_dup:
  {Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiIsImFsZyI6Im5vbmUifQ.e30.c2ln", 0) == Fail{Jwt.Malformed{}} : Result<&1, &1, Jwt.Err, Unit>}

law header_crit:
  {Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiIsImNyaXQiOlsiZXhwIl0sImV4cCI6MX0.e30.c2ln", 0) == Fail{Jwt.Crit{}} : Result<&1, &1, Jwt.Err, Unit>}

law header_b64:
  {Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiIsImI2NCI6ZmFsc2V9.e30.c2ln", 0) == Fail{Jwt.Crit{}} : Result<&1, &1, Jwt.Err, Unit>}

# {"aud":["a","b"],"exp":2000}
law aud_in_array:
  {Jwt.inspect(Jwt.aud(hs(), "b"), "eyJhbGciOiJIUzI1NiJ9.eyJhdWQiOlsiYSIsImIiXSwiZXhwIjoyMDAwfQ.c2ln", 1000) == Done{Unit{}} : Result<&1, &1, Jwt.Err, Unit>}

law aud_wrong:
  {Jwt.inspect(Jwt.aud(hs(), "c"), "eyJhbGciOiJIUzI1NiJ9.eyJhdWQiOlsiYSIsImIiXSwiZXhwIjoyMDAwfQ.c2ln", 1000) == Fail{Jwt.BadAud{}} : Result<&1, &1, Jwt.Err, Unit>}

# A token for some audience, checked by a verifier that names none.
law aud_unwanted:
  {Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJhdWQiOlsiYSIsImIiXSwiZXhwIjoyMDAwfQ.c2ln", 1000) == Fail{Jwt.BadAud{}} : Result<&1, &1, Jwt.Err, Unit>}

# {"aud":"a"}
law aud_string:
  {Jwt.inspect(Jwt.aud(hs(), "a"), "eyJhbGciOiJIUzI1NiJ9.eyJhdWQiOiJhIn0.c2ln", 0) == Done{Unit{}} : Result<&1, &1, Jwt.Err, Unit>}

# {"nbf":1000,"iat":900}
law nbf_early:
  {Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJuYmYiOjEwMDAsImlhdCI6OTAwfQ.c2ln", 999) == Fail{Jwt.NotYet{}} : Result<&1, &1, Jwt.Err, Unit>}

law nbf_reached:
  {Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJuYmYiOjEwMDAsImlhdCI6OTAwfQ.c2ln", 1000) == Done{Unit{}} : Result<&1, &1, Jwt.Err, Unit>}

law nbf_leeway:
  {Jwt.inspect(Jwt.leeway(hs(), 5), "eyJhbGciOiJIUzI1NiJ9.eyJuYmYiOjEwMDAsImlhdCI6OTAwfQ.c2ln", 995) == Done{Unit{}} : Result<&1, &1, Jwt.Err, Unit>}

# {"iat":1100}: issued in the future.
law iat_future:
  {Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJpYXQiOjExMDB9.c2ln", 1000) == Fail{Jwt.Future{}} : Result<&1, &1, Jwt.Err, Unit>}

# {"exp":1000.5}: valid at 1000, expired at 1001.
law exp_fraction_valid:
  {Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJleHAiOjEwMDAuNX0.c2ln", 1000) == Done{Unit{}} : Result<&1, &1, Jwt.Err, Unit>}

law exp_fraction_expired:
  {Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJleHAiOjEwMDAuNX0.c2ln", 1001) == Fail{Jwt.Expired{}} : Result<&1, &1, Jwt.Err, Unit>}

# {"exp":"1000"} and {"exp":1e3}: a time that is not a plain number fails.
law exp_string:
  {Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJleHAiOiIxMDAwIn0.c2ln", 0) == Fail{Jwt.BadClaim{}} : Result<&1, &1, Jwt.Err, Unit>}

law exp_exponent:
  {Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.eyJleHAiOjFlM30.c2ln", 0) == Fail{Jwt.BadClaim{}} : Result<&1, &1, Jwt.Err, Unit>}

# Claims that are [1], not an object.
law claims_not_object:
  {Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.WzFd.c2ln", 0) == Fail{Jwt.Malformed{}} : Result<&1, &1, Jwt.Err, Unit>}

law two_segments:
  {Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.e30", 0) == Fail{Jwt.Malformed{}} : Result<&1, &1, Jwt.Err, Unit>}

law padded_segment:
  {Jwt.inspect(hs(), "eyJhbGciOiJIUzI1NiJ9.e30=.c2ln", 0) == Fail{Jwt.Malformed{}} : Result<&1, &1, Jwt.Err, Unit>}

# JWKS: an enc key and a P-384 key under the same kids are skipped; oct keys are never used.
law jwks_rsa_sig_key:
  {Jwt.jwk.pick(keyset(), "k1", Jwt.RS256{}) == Some{Jwt.Jwk{"k1", True{}, "RS256", "nn", "AQAB"}} : Maybe<&2, Jwt.Jwk>}

law jwks_ec_p256:
  {Jwt.jwk.pick(keyset(), "e1", Jwt.ES256{}) == Some{Jwt.Jwk{"e1", False{}, "", "xx", "yy"}} : Maybe<&2, Jwt.Jwk>}

law jwks_kty_mismatch:
  {Jwt.jwk.pick(keyset(), "k1", Jwt.ES256{}) == None{} : Maybe<&2, Jwt.Jwk>}

law jwks_no_oct:
  {Jwt.jwk.pick(keyset(), "h1", Jwt.HS256{}) == None{} : Maybe<&2, Jwt.Jwk>}

law jwks_unknown_kid:
  {Jwt.jwk.pick(keyset(), "k2", Jwt.RS256{}) == None{} : Maybe<&2, Jwt.Jwk>}
