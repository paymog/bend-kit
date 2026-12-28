# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import bend-kit-http@0.50.2.0/pure.bend as HttpPure
import ./pure.bend as W
import bend-kit-time@0.6.1.0/pure.bend as Time
import bend-kit-int@0.3.1.0/int.bend as Int

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

# Pure framing and freshness only. HMAC and the constant-time compare are foreign code; check.bend runs them.

def at(+s: U32) -> Time.Instant:
  Time.Instant.of_unix(Time.i64(s))

def hs() -> HttpPure.Headers:
  HttpPure.empty()

def one(+k: String, +v: String) -> HttpPure.Headers:
  HttpPure.set(hs(), k, v)

# The Standard Webhooks reference delivery's headers.
def std.h(+ts: String) -> HttpPure.Headers:
  HttpPure.set(HttpPure.set(one("webhook-id", "msg_p5jXN8AQM9LWM0D4loKWxJek"), "webhook-timestamp", ts), "webhook-signature",
    "v1,g0hM9SsE+OTPJTGt/tmIKtSyZlE3uFJELVlNIOLJ1OE=")

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.unit(u: Unit) -> String:
  "()"

def show.t2(v: W.Err) -> String:
  match v:
    case W.Missing{x0}:
      "Missing{" ++ show.str(x0) ++ "}"
    case W.BadSecret{}:
      "BadSecret"
    case W.BadId{}:
      "BadId"
    case W.BadTimestamp{}:
      "BadTimestamp"
    case W.TooOld{}:
      "TooOld"
    case W.TooNew{}:
      "TooNew"
    case W.NoMatch{}:
      "NoMatch"
    case W.CryptoErr{x0, x1}:
      "CryptoErr{" ++ U32.show(x0) ++ ", " ++ show.str(x1) ++ "}"

def show.t1(r: Result<&1, &1, W.Err, Unit>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.t2(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.unit(v) ++ "}"

def show.t3.go(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.str(h) ++ " " ++ show.t3.go(t)

def show.t3(xs: List<&2, String>) -> String:
  "[" ++ show.t3.go(xs)

def show.t6(p: String & List<&2, String>) -> String:
  (a, b) = p
  "(" ++ show.str(a) ++ ", " ++ show.t3(b) ++ ")"

def show.t5(p: String & String & List<&2, String>) -> String:
  (a, b) = p
  "(" ++ show.str(a) ++ ", " ++ show.t6(b) ++ ")"

def show.t4(r: Result<&1, &1, W.Err, String & String & List<&2, String>>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.t2(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.t5(v) ++ "}"

def show.t8(p: String & String) -> String:
  (a, b) = p
  "(" ++ show.str(a) ++ ", " ++ show.str(b) ++ ")"

def show.t7(r: Result<&1, &1, W.Err, String & String>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.t2(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.t8(v) ++ "}"

def show.t10(p: Unit & String & List<&2, String>) -> String:
  (a, b) = p
  "(" ++ show.unit(a) ++ ", " ++ show.t6(b) ++ ")"

def show.t9(r: Result<&1, &1, W.Err, Unit & String & List<&2, String>>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.t2(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.t10(v) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # ---- ids: not empty, no '.', so id.timestamp.body frames one way
    fx("id_empty", show.t1(W.id.check("")), show.t1(Fail{W.BadId{}}))
    fx("id_dot", show.t1(W.id.check("msg.1")), show.t1(Fail{W.BadId{}}))
    # ---- Standard Webhooks framing
    # Only v1 entries are candidates; other versions are skipped, order kept.
    fx("std_sigs", show.t3(W.std.sigs(["v1,a", "v2,b", "v1a", "v1,c"])), show.t3(["a", "c"]))
    # A rotated sender sends several space-separated signatures.
    fx("std_frame_rotated", show.t4(W.std.check(300, at(1614265330), HttpPure.set(HttpPure.set(one("webhook-id", "m"), "webhook-timestamp", "1614265330"), "webhook-signature", "v1,aa v2,bb v1,cc"))), show.t4(Done{("m", "m.1614265330.", ["aa", "cc"])}))
    fx("std_missing_id", show.t4(W.std.check(300, at(1614265330), HttpPure.set(one("webhook-timestamp", "1614265330"), "webhook-signature", "v1,aa"))), show.t4(Fail{W.Missing{"webhook-id"}}))
    fx("std_missing_signature", show.t4(W.std.check(300, at(1614265330), HttpPure.set(one("webhook-id", "m"), "webhook-timestamp", "1614265330"))), show.t4(Fail{W.Missing{"webhook-signature"}}))
    fx("std_bad_id", show.t4(W.std.check(300, at(1614265330), HttpPure.set(HttpPure.set(one("webhook-id", "a.b"), "webhook-timestamp", "1614265330"), "webhook-signature", "v1,aa"))), show.t4(Fail{W.BadId{}}))
    fx("std_bad_timestamp", show.t4(W.std.check(300, at(1614265330), std.h("1614265330.0"))), show.t4(Fail{W.BadTimestamp{}}))
    fx("std_too_old", show.t4(W.std.check(300, at(1614265631), std.h("1614265330"))), show.t4(Fail{W.TooOld{}}))
    fx("std_too_new", show.t4(W.std.check(300, at(1614265029), std.h("1614265330"))), show.t4(Fail{W.TooNew{}}))
    fx("sign_check_negative", show.t7(W.sign.check("m", Int.I64.neg(Time.i64(1)))), show.t7(Fail{W.BadTimestamp{}}))
    fx("sign_rejects_out_of_range_timestamp", show.t7(W.sign.check("m", Int.I64.MAX())), show.t7(Fail{W.BadTimestamp{}}))
    fx("sign_check_bad_id", show.t7(W.sign.check("", Time.i64(1))), show.t7(Fail{W.BadId{}}))
    # ---- Stripe framing: t=<ts>,v1=<hex>,...; signs "t." then the body
    fx("stripe_frame", show.t9(W.stripe.check(300, at(1614265330), one("stripe-signature", "t=1614265330,v1=aa,v0=bb,v1=cc"))), show.t9(Done{(Unit{}, "1614265330.", ["aa", "cc"])}))
    fx("stripe_no_t", show.t9(W.stripe.check(300, at(1614265330), one("stripe-signature", "v1=aa"))), show.t9(Fail{W.BadTimestamp{}}))
    # Two t= would leave the signed timestamp ambiguous.
    fx("stripe_two_t", show.t9(W.stripe.check(300, at(1614265330), one("stripe-signature", "t=1614265330,t=1614265331,v1=aa"))), show.t9(Fail{W.BadTimestamp{}}))
    fx("stripe_too_old", show.t9(W.stripe.check(300, at(1614265631), one("stripe-signature", "t=1614265330,v1=aa"))), show.t9(Fail{W.TooOld{}}))
    fx("stripe_too_new", show.t9(W.stripe.check(300, at(1614265029), one("stripe-signature", "t=1614265330,v1=aa"))), show.t9(Fail{W.TooNew{}}))
    fx("stripe_missing", show.t9(W.stripe.check(300, at(1614265330), hs())), show.t9(Fail{W.Missing{"stripe-signature"}}))
    # ---- GitHub framing: sha256=<hex> over the body alone
    fx("github_frame", show.t9(W.github.check(one("x-hub-signature-256", "sha256=757107ea0eb2509fc211221cce984b8a37570b6d7586c22c46f4379c8b043e17"))), show.t9(Done{(Unit{}, "", ["757107ea0eb2509fc211221cce984b8a37570b6d7586c22c46f4379c8b043e17"])}))
    # Without the sha256= prefix there is no candidate, so nothing can match.
    fx("github_no_prefix", show.t9(W.github.check(one("x-hub-signature-256", "757107ea"))), show.t9(Done{(Unit{}, "", [])}))
    fx("github_missing", show.t9(W.github.check(hs())), show.t9(Fail{W.Missing{"x-hub-signature-256"}}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 22 fixtures")
