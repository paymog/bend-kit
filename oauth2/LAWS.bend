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

def at(+s: U32) -> Time.Instant:
  Time.Instant.of_unix(Time.i64(s))
