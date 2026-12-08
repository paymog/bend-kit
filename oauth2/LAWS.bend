import Base
import ./pure.bend as O
import bend-kit-time@0.3.0.6/pure.bend as Time
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-url@0.4.1.0/url.bend as Url
import bend-kit-json@0.7.3.2/json.bend as Json
import bend-kit-encoding@0.5.0.3/encoding.bend as Enc
import ../bytes/bytes.bend as LB
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas

def callback.ok(r: Result<&1, &1, O.Err, String>) -> Bool:
  match r:
    case Done{code}:
      True{}
    case Fail{err}:
      False{}

def query.pair(r: String & String) -> Maybe<&2, Url.Url>:
  (path, query) = r
  Url.parse("/?" ++ query)

def query.prefix(r: String & String) -> Maybe<&2, Url.Url>:
  (before_fragment, fragment) = r
  query.pair(Url.take_to(before_fragment, 63))

def callback.query(url: String) -> Maybe<&2, Url.Url>:
  query.prefix(Url.take_to(url, 35))

def callback.want(+state: String, m: Maybe<&2, Url.Url>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{Url.Url{path, +q}}:
      Bool.and(O.state.matches(O.state.param(q), state),
        Bool.and(String.is_empty(O.param(q, "error")), Bool.not(String.is_empty(O.param(q, "code")))))

# A callback succeeds exactly with matching, present query state, a code, and no provider error.
law callback_acceptance:
  for +url: String
  for state: String
  {callback.ok(O.callback(url, state)) == callback.want(state, callback.query(url)) : Bool}

def query_state(m: Maybe<&2, Url.Url>) -> Maybe<&2, String>:
  match m:
    case None{}:
      None{}
    case Some{Url.Url{p, q}}:
      O.state.value(Map.pop(&2, String, q, "state"))

law callback_state:
  for +url: String
  for +expected: String
  for code: String
  for accepted: {O.callback(url, expected) == Done{code} : Result<&1, &1, O.Err, String>}
  {query_state(callback.query(url)) == Some{expected} : Maybe<&2, String>}

def parse.ok(r: Result<&1, &1, O.Err, O.Token>) -> Bool:
  match r:
    case Done{tok}:
      True{}
    case Fail{err}:
      False{}

type ReplyFields is Data:
  ReplyFields{access: String, kind: String}

def parse.want(+status: U32, fields: Maybe<&2, ReplyFields>) -> Bool:
  match fields:
    case None{}:
      False{}
    case Some{ReplyFields{access, kind}}:
      Bool.and(Bool.and(U32.is_le(200, status), U32.is_lt(status, 300)),
        Bool.and(Bool.not(String.is_empty(access)), String.eq(String.to_lower(kind), "bearer")))

def fields.put(fields: ReplyFields, +key: String, +value: String) -> ReplyFields:
  ReplyFields{access, kind} = fields
  ReplyFields{Bool.pick(String, String.eq(key, "access_token"), value, access),
    Bool.pick(String, String.eq(key, "token_type"), value, kind)}

def fields.scan(entries: List<&1, Bytes.Bytes & Json.Val>, fields: ReplyFields) -> ReplyFields:
  match entries:
    case Nil{}:
      fields
    case Con{(k, v), tail}:
      fields.scan(tail, fields.put(fields, Bytes.to_string(k), O.got.text(v)))

def fields.object(v: Json.Val) -> Maybe<&2, ReplyFields>:
  match v:
    case Json.Obj{entries}:
      Some{fields.scan(entries, ReplyFields{"", ""})}
    case other:
      None{}

def fields.json(v: Maybe<&1, Json.Val>) -> Maybe<&2, ReplyFields>:
  match v:
    case None{}:
      None{}
    case Some{obj}:
      fields.object(obj)

def parse.fields(r: Bytes.Bytes & Bytes.Bytes) -> Maybe<&2, ReplyFields>:
  (unused, body) = r
  fields.json(Json.parse.bytes(body))

# An actual token reply must be a 2xx JSON object with a nonempty access token and Bearer type.
law parse_acceptance:
  for status: U32
  for old: String
  for now: Time.Instant
  for body: Bytes.Bytes
  {parse.ok(O.parse(status, old, now, body)) == parse.want(status, parse.fields(Bytes.slice(body, 0, 4294967295))) : Bool}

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

# The whole unpadded encoding uses only the RFC 4648 §5 alphabet.
law b64url_uses_url_alphabet:
  for body: Bytes.Bytes
  {url_alphabet(O.b64url(body)) == True{} : Bool}

# RFC 4648 §5 text back to §4: '-' and '_' become '+' and '/'.
def std_digit(+c: U32) -> U32:
  match c:
    case 45:
      43
    case 95:
      47
    case _:
      c

def unurl(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{Chr{+c}, t}:
      SCon{Chr{std_digit(c)}, unurl(t)}

# '=' padding up to a whole group of four chars.
def pad(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{a, s1}:
      match s1:
        case SNil{}:
          SCon{a, "==="}
        case SCon{b, s2}:
          match s2:
            case SNil{}:
              SCon{a, SCon{b, "=="}}
            case SCon{c, s3}:
              match s3:
                case SNil{}:
                  SCon{a, SCon{b, SCon{c, "="}}}
                case SCon{d, s4}:
                  SCon{a, SCon{b, SCon{c, SCon{d, pad(s4)}}}}

def restore(s: String) -> String:
  pad(unurl(s))

# Restoring the §4 alphabet and padding decodes b64url's text to the same canonical buffer,
# while the base64 length fits a U32. canonical is the bytes checkout's: the pinned hub bytes predates it.
law b64url_roundtrip:
  for +len: U32
  for buf: Array<U32>
  for valid: {LB.canonical(LB.Bytes{len, buf}) == True{} : Bool}
  for +limit: Nat
  for bound: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {Bytes.from_base64(restore(O.b64url(Bytes.Bytes{len, buf}))) == Some{Bytes.Bytes{len, buf}} : Maybe<&1, Bytes.Bytes>}

# user-id ":" password, each with the OAuth form escaping from RFC 6749 §2.3.1.
def credentials(id: String, secret: String) -> String:
  Url.pct.encode_q(Bytes.to_string(Enc.utf8.encode(id))) ++ ":" ++ Url.pct.encode_q(Bytes.to_string(Enc.utf8.encode(secret)))

# RFC 7617's padded base64 of the credentials.
law basic_credentials:
  for id: String
  for secret: String
  {O.basic(id, secret) == "Basic " ++ Bytes.to_base64(Bytes.from_string(credentials(id, secret))) : String}

# The Basic token decodes back to exactly the credential octets, while its base64 length fits a U32.
law basic_roundtrip:
  for +id: String
  for +secret: String
  for +limit: Nat
  for bound: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(String.length(credentials(id, secret)), 2n), 3n), 4n), 3n), limit)
  for fits: MNat.le(limit, Lemmas.pow2(32n))
  {Bytes.from_base64(String.drop(O.basic(id, secret), 6n)) == Some{Bytes.from_string(credentials(id, secret))} : Maybe<&1, Bytes.Bytes>}

def due(expires: Maybe<&2, Time.Instant>, now: Time.Instant, +skew: U32) -> Bool:
  match expires:
    case None{}:
      False{}
    case Some{at}:
      Cmp.is_ge(Time.Instant.cmp(Time.Instant.add(now, Time.Duration.of_secs(Time.i64(skew))), at))

def expires_of(tok: O.Token) -> Maybe<&2, Time.Instant>:
  O.Token{a, k, r, s, e} = tok
  e

# No expiry means never due; otherwise the threshold is inclusive.
law expiring_threshold:
  for tok: O.Token
  for now: Time.Instant
  for skew: U32
  {O.expiring(tok, now, skew) == due(expires_of(tok), now, skew) : Bool}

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

# RFC 7636 Appendix B: the 32 random octets encode to the verifier.
law pkce_verifier_rfc7636:
  {O.b64url(of([116, 24, 223, 180, 151, 153, 224, 37, 79, 250, 96, 125, 216, 173, 187, 186, 22, 212, 37, 77, 105, 214, 191, 240, 91, 88, 5, 88, 83, 132, 141, 121]))
    == "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk" : String}

# RFC 7636 Appendix B: SHA-256 of that verifier encodes to the S256 challenge.
law pkce_challenge_rfc7636:
  {O.b64url(of([19, 211, 30, 150, 26, 26, 216, 236, 47, 22, 177, 12, 76, 152, 46, 8, 118, 168, 120, 173, 109, 241, 68, 86, 110, 225, 137, 74, 203, 112, 249, 195]))
    == "E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM" : String}

# RFC 6749 §4.1.3 example credentials, as HTTP Basic.
law basic_rfc6749:
  {O.basic("s6BhdRkqt3", "gX1fBat3bV") == "Basic czZCaGRSa3F0MzpnWDFmQmF0M2JW" : String}

law callback_error:
  {O.callback("https://app.example/cb?error=access_denied&error_description=no&state=xyz", "xyz")
    == Fail{O.ErrOAuth{0, "access_denied", "no"}} : Result<&1, &1, O.Err, String>}

# RFC 6749 §5.1.
law parse_token:
  {O.parse(200, "", at(0), Bytes.from_string("{\"access_token\":\"2YotnFZFEjr1zCsicMWpAA\",\"token_type\":\"Bearer\",\"refresh_token\":\"tGzv3JOkF0XG5Qx2TlKWIA\",\"scope\":\"read\"}"))
    == Done{O.Token{"2YotnFZFEjr1zCsicMWpAA", "Bearer", "tGzv3JOkF0XG5Qx2TlKWIA", "read", None{}}} : Result<&1, &1, O.Err, O.Token>}

# §6: a refresh reply without refresh_token keeps the old one.
law parse_keeps_refresh:
  {O.parse(200, "old", at(0), Bytes.from_string("{\"access_token\":\"new\",\"token_type\":\"bearer\"}"))
    == Done{O.Token{"new", "bearer", "old", "", None{}}} : Result<&1, &1, O.Err, O.Token>}

# expires_in counts from when the request was made; a string number counts too.
law parse_expires:
  {O.parse(200, "", at(1000), Bytes.from_string("{\"access_token\":\"a\",\"token_type\":\"Bearer\",\"expires_in\":3600}"))
    == Done{O.Token{"a", "Bearer", "", "", Some{at(4600)}}} : Result<&1, &1, O.Err, O.Token>}

law parse_expires_string:
  {O.parse(200, "", at(0), Bytes.from_string("{\"access_token\":\"a\",\"token_type\":\"BEARER\",\"expires_in\":\"60\"}"))
    == Done{O.Token{"a", "BEARER", "", "", Some{at(60)}}} : Result<&1, &1, O.Err, O.Token>}

# §5.2.
law parse_error:
  {O.parse(400, "", at(0), Bytes.from_string("{\"error\":\"invalid_grant\",\"error_description\":\"bad code\"}"))
    == Fail{O.ErrOAuth{400, "invalid_grant", "bad code"}} : Result<&1, &1, O.Err, O.Token>}

law parse_not_json:
  {O.parse(502, "", at(0), Bytes.from_string("<html>")) == Fail{O.ErrReply{502, "<html>"}} : Result<&1, &1, O.Err, O.Token>}

