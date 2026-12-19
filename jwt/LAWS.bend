import Base
import ./pure.bend as Jwt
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
