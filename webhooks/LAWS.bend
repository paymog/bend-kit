import Base
import ./pure.bend as W
import bend-kit-time@0.3.0.6/pure.bend as Time
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# The signing reader and writer agree throughout the admitted Unix-second range.
law timestamp_decimal_roundtrip:
  for +w: Word(64n)
  for nonnegative: {Int.I64.is_neg(Int.I64{w}) == False{} : Bool}
  for representable: N.lt(Word.to_nat(64n,w),Nat.pow(10n,18n))
  {W.ts.read(Int.I64.show(Int.I64{w})) == Done{Int.I64{w}} : Result<&1,&1,W.Err,Int.I64>}

def verified_frame(r: Result<&1,&1,W.Err,String & String & List<&2,String>>, body: Bytes.Bytes) -> Result<&1,&1,W.Err,Bytes.Bytes>:
  match r:
    case Fail{e}: Fail{e}
    case Done{(id,prefix,sigs)}: Done{W.verify.frame(prefix,body)}

# Under the header and freshness checks, the signer and verifier MAC the same octets.
# No assumption about the body or the MAC value is needed.
law sign_verify_frame:
  for +id: String
  for +ts: String
  for +sig: String
  for +t: Int.I64
  for +now: Time.Instant
  for +tol: U32
  for body: Bytes.Bytes
  for good_id: {W.id.check(id) == Done{Unit{}} : Result<&1,&1,W.Err,Unit>}
  for readback: {W.ts.read(ts) == Done{t} : Result<&1,&1,W.Err,Int.I64>}
  for fresh: {W.window(tol,now,t) == Done{Unit{}} : Result<&1,&1,W.Err,Unit>}
  {verified_frame(W.std.check(tol,now,W.sign.headers(id,ts,sig)),body) ==
    Done{W.sign.frame(id,ts,body)} : Result<&1,&1,W.Err,Bytes.Bytes>}

def AsciiDigits(s: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{Chr{+c},tail}:
      {U32.is_le(48,c) == True{} : Bool} & {U32.is_le(c,57) == True{} : Bool} & AsciiDigits(tail)

law timestamp_syntax:
  for +s: String
  for t: Int.I64
  for accepted: {W.ts.read(s) == Done{t} : Result<&1,&1,W.Err,Int.I64>}
  N.lt(0n,String.length(s)) & N.le(String.length(s),18n) & AsciiDigits(s)

law window_saturates_both_directions:
  {W.window(1,Time.Instant{Int.I64.MAX(),0},Int.I64.MIN()) == Fail{W.TooOld{}} : Result<&1,&1,W.Err,Unit>} &
  {W.window(1,Time.Instant{Int.I64.MIN(),0},Int.I64.MAX()) == Fail{W.TooNew{}} : Result<&1,&1,W.Err,Unit>}

# Pure framing and freshness only. HMAC and the constant-time compare are foreign code; check.bend runs them.

def at(+s: U32) -> Time.Instant:
  Time.Instant.of_unix(Time.i64(s))

def hs() -> Map<&2, List<&2, String>>:
  Map.new(&2, List<&2, String>)

def one(+k: String, +v: String) -> Map<&2, List<&2, String>>:
  W.put(hs(), k, v)

# The Standard Webhooks reference delivery's headers.
def std.h(+ts: String) -> Map<&2, List<&2, String>>:
  W.put(W.put(one("webhook-id", "msg_p5jXN8AQM9LWM0D4loKWxJek"), "webhook-timestamp", ts), "webhook-signature",
    "v1,g0hM9SsE+OTPJTGt/tmIKtSyZlE3uFJELVlNIOLJ1OE=")

# ---- timestamps: unix seconds, 1 to 18 ASCII digits

law ts_read:
  {W.ts.read("1614265330") == Done{Time.i64(1614265330)} : Result<&1, &1, W.Err, Int.I64>}

law ts_read_zero:
  {W.ts.read("0") == Done{Time.i64(0)} : Result<&1, &1, W.Err, Int.I64>}

law ts_read_empty:
  {W.ts.read("") == Fail{W.BadTimestamp{}} : Result<&1, &1, W.Err, Int.I64>}

law ts_read_sign:
  {W.ts.read("-1") == Fail{W.BadTimestamp{}} : Result<&1, &1, W.Err, Int.I64>}

law ts_read_plus:
  {W.ts.read("+1") == Fail{W.BadTimestamp{}} : Result<&1, &1, W.Err, Int.I64>}

law ts_read_letter:
  {W.ts.read("16142653x0") == Fail{W.BadTimestamp{}} : Result<&1, &1, W.Err, Int.I64>}

law ts_read_space:
  {W.ts.read(" 1614265330") == Fail{W.BadTimestamp{}} : Result<&1, &1, W.Err, Int.I64>}

# 19 digits could overflow an I64, so they are refused.
law ts_read_19_digits:
  {W.ts.read("1000000000000000000") == Fail{W.BadTimestamp{}} : Result<&1, &1, W.Err, Int.I64>}

# ---- freshness: within tol seconds of now, either way, bounds included

law window_equal:
  {W.window(300, at(1614265330), Time.i64(1614265330)) == Done{Unit{}} : Result<&1, &1, W.Err, Unit>}

law window_old_edge:
  {W.window(300, at(1614265630), Time.i64(1614265330)) == Done{Unit{}} : Result<&1, &1, W.Err, Unit>}

law window_too_old:
  {W.window(300, at(1614265631), Time.i64(1614265330)) == Fail{W.TooOld{}} : Result<&1, &1, W.Err, Unit>}

law window_new_edge:
  {W.window(300, at(1614265030), Time.i64(1614265330)) == Done{Unit{}} : Result<&1, &1, W.Err, Unit>}

law window_too_new:
  {W.window(300, at(1614265029), Time.i64(1614265330)) == Fail{W.TooNew{}} : Result<&1, &1, W.Err, Unit>}

law window_zero_tol:
  {W.window(0, at(1614265331), Time.i64(1614265330)) == Fail{W.TooOld{}} : Result<&1, &1, W.Err, Unit>}

# ---- ids: not empty, no '.', so id.timestamp.body frames one way

law id_empty:
  {W.id.check("") == Fail{W.BadId{}} : Result<&1, &1, W.Err, Unit>}

law id_dot:
  {W.id.check("msg.1") == Fail{W.BadId{}} : Result<&1, &1, W.Err, Unit>}

# ---- Standard Webhooks framing

# Only v1 entries are candidates; other versions are skipped, order kept.
law std_sigs:
  {W.std.sigs(["v1,a", "v2,b", "v1a", "v1,c"]) == ["a", "c"] : List<&2, String>}

# The reference delivery signs "id.timestamp." then the body.
law std_frame_reference:
  {W.std.check(300, at(1614265330), std.h("1614265330"))
    == Done{("msg_p5jXN8AQM9LWM0D4loKWxJek", "msg_p5jXN8AQM9LWM0D4loKWxJek.1614265330.", ["g0hM9SsE+OTPJTGt/tmIKtSyZlE3uFJELVlNIOLJ1OE="])}
    : Result<&1, &1, W.Err, String & String & List<&2, String>>}

# A rotated sender sends several space-separated signatures.
law std_frame_rotated:
  {W.std.check(300, at(1614265330), W.put(W.put(one("webhook-id", "m"), "webhook-timestamp", "1614265330"), "webhook-signature", "v1,aa v2,bb v1,cc"))
    == Done{("m", "m.1614265330.", ["aa", "cc"])} : Result<&1, &1, W.Err, String & String & List<&2, String>>}

law std_missing_id:
  {W.std.check(300, at(1614265330), W.put(one("webhook-timestamp", "1614265330"), "webhook-signature", "v1,aa"))
    == Fail{W.Missing{"webhook-id"}} : Result<&1, &1, W.Err, String & String & List<&2, String>>}

law std_missing_signature:
  {W.std.check(300, at(1614265330), W.put(one("webhook-id", "m"), "webhook-timestamp", "1614265330"))
    == Fail{W.Missing{"webhook-signature"}} : Result<&1, &1, W.Err, String & String & List<&2, String>>}

law std_bad_id:
  {W.std.check(300, at(1614265330), W.put(W.put(one("webhook-id", "a.b"), "webhook-timestamp", "1614265330"), "webhook-signature", "v1,aa"))
    == Fail{W.BadId{}} : Result<&1, &1, W.Err, String & String & List<&2, String>>}

law std_bad_timestamp:
  {W.std.check(300, at(1614265330), std.h("1614265330.0"))
    == Fail{W.BadTimestamp{}} : Result<&1, &1, W.Err, String & String & List<&2, String>>}

law std_too_old:
  {W.std.check(300, at(1614265631), std.h("1614265330"))
    == Fail{W.TooOld{}} : Result<&1, &1, W.Err, String & String & List<&2, String>>}

law std_too_new:
  {W.std.check(300, at(1614265029), std.h("1614265330"))
    == Fail{W.TooNew{}} : Result<&1, &1, W.Err, String & String & List<&2, String>>}

# The timestamp sign writes is the decimal it frames.
law sign_check:
  {W.sign.check("m", Time.i64(1614265330)) == Done{("m", "1614265330")} : Result<&1, &1, W.Err, String & String>}

law sign_check_negative:
  {W.sign.check("m", Int.I64.neg(Time.i64(1))) == Fail{W.BadTimestamp{}} : Result<&1, &1, W.Err, String & String>}

law sign_rejects_out_of_range_timestamp:
  {W.sign.check("m", Int.I64.MAX()) == Fail{W.BadTimestamp{}} : Result<&1, &1, W.Err, String & String>}

law sign_check_bad_id:
  {W.sign.check("", Time.i64(1)) == Fail{W.BadId{}} : Result<&1, &1, W.Err, String & String>}

# ---- Stripe framing: t=<ts>,v1=<hex>,...; signs "t." then the body

law stripe_frame:
  {W.stripe.check(300, at(1614265330), one("stripe-signature", "t=1614265330,v1=aa,v0=bb,v1=cc"))
    == Done{(Unit{}, "1614265330.", ["aa", "cc"])} : Result<&1, &1, W.Err, Unit & String & List<&2, String>>}

law stripe_no_t:
  {W.stripe.check(300, at(1614265330), one("stripe-signature", "v1=aa"))
    == Fail{W.BadTimestamp{}} : Result<&1, &1, W.Err, Unit & String & List<&2, String>>}

# Two t= would leave the signed timestamp ambiguous.
law stripe_two_t:
  {W.stripe.check(300, at(1614265330), one("stripe-signature", "t=1614265330,t=1614265331,v1=aa"))
    == Fail{W.BadTimestamp{}} : Result<&1, &1, W.Err, Unit & String & List<&2, String>>}

law stripe_too_old:
  {W.stripe.check(300, at(1614265631), one("stripe-signature", "t=1614265330,v1=aa"))
    == Fail{W.TooOld{}} : Result<&1, &1, W.Err, Unit & String & List<&2, String>>}

law stripe_too_new:
  {W.stripe.check(300, at(1614265029), one("stripe-signature", "t=1614265330,v1=aa"))
    == Fail{W.TooNew{}} : Result<&1, &1, W.Err, Unit & String & List<&2, String>>}

law stripe_missing:
  {W.stripe.check(300, at(1614265330), hs())
    == Fail{W.Missing{"stripe-signature"}} : Result<&1, &1, W.Err, Unit & String & List<&2, String>>}

# ---- GitHub framing: sha256=<hex> over the body alone

law github_frame:
  {W.github.check(one("x-hub-signature-256", "sha256=757107ea0eb2509fc211221cce984b8a37570b6d7586c22c46f4379c8b043e17"))
    == Done{(Unit{}, "", ["757107ea0eb2509fc211221cce984b8a37570b6d7586c22c46f4379c8b043e17"])}
    : Result<&1, &1, W.Err, Unit & String & List<&2, String>>}

# Without the sha256= prefix there is no candidate, so nothing can match.
law github_no_prefix:
  {W.github.check(one("x-hub-signature-256", "757107ea"))
    == Done{(Unit{}, "", [])} : Result<&1, &1, W.Err, Unit & String & List<&2, String>>}

law github_missing:
  {W.github.check(hs())
    == Fail{W.Missing{"x-hub-signature-256"}} : Result<&1, &1, W.Err, Unit & String & List<&2, String>>}
