# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./pure.bend as Hairpin
import bend-kit-retry@0.3.0.0/retry.bend as Retry
import bend-kit-http@0.45.1.6/pure.bend as Pure
import bend-kit-time@0.3.0.6/pure.bend as Time
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def classified(x: Result<&1,&1,Pure.Err,Pure.Res> & Hairpin.Verdict) -> Hairpin.Verdict:
  (result,verdict) = x
  verdict

def hs(k: String, v: String) -> Map<&2, List<&2, String>>:
  Pure.set(Pure.empty(), k, v)

# ---- Hairpin's outcome classification

def epoch() -> Time.Instant:
  Time.Instant.of_unix(Int.I64.from_u32(0))

def judged(+idem: Bool, r: Result<&1, &1, Pure.Err, Pure.Res>) -> Retry.Outcome:
  Hairpin.outcome(idem, classified(Hairpin.judge(r)), epoch())

def counted(r: Result<&1, &1, Pure.Err, Pure.Res>) -> Bool:
  Retry.failed(judged(True{}, r))

def res(+status: U32, h: Map<&2, List<&2, String>>) -> Result<&1, &1, Pure.Err, Pure.Res>:
  Done{Pure.Res{status, h, Bytes.new(0)}}

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t1(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.str(x) ++ "}"

def show.t2.go(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.str(h) ++ " " ++ show.t2.go(t)

def show.t2(xs: List<&2, String>) -> String:
  "[" ++ show.t2.go(xs)

def show.t4(m: Maybe<&2, Nat>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ Nat.show(x) ++ "}"

def show.t3(v: Retry.Outcome) -> String:
  match v:
    case Retry.Settled{}:
      "Settled"
    case Retry.Failed{}:
      "Failed"
    case Retry.Rejected{}:
      "Rejected"
    case Retry.Unsafe{}:
      "Unsafe"
    case Retry.Transient{x0}:
      "Transient{" ++ show.t4(x0) ++ "}"

def show.t5.go(xs: List<&2, Retry.Outcome>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.t3(h) ++ " " ++ show.t5.go(t)

def show.t5(xs: List<&2, Retry.Outcome>) -> String:
  "[" ++ show.t5.go(xs)

def show.t6.go(xs: List<&2, Bool>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      Bool.show(h) ++ " " ++ show.t6.go(t)

def show.t6(xs: List<&2, Bool>) -> String:
  "[" ++ show.t6.go(xs)

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("target_relative", show.t1(Hairpin.target("https://api.example/v1/", "users/7")), show.t1(Some{"https://api.example/v1/users/7"}))
    fx("target_absolute_ref", show.t1(Hairpin.target("https://api.example/v1/", "http://b.example/y")), show.t1(Some{"http://b.example/y"}))
    fx("target_bad_base", show.t1(Hairpin.target("/v1/", "users")), show.t1(None{}))
    # A request header replaces the default of its name, whatever the case of either.
    fx("merge_override", show.t2(Pure.fields(Hairpin.merge(hs("accept", "a"), hs("ACCEPT", "b")), "accept")), show.t2(["b"]))
    # The client owns Host and Content-Length, so a default cannot set them.
    fx("merge_reserved", show.t2(Pure.fields(Hairpin.merge(hs("Host", "evil"), hs("content-length", "9")), "host")), show.t2(Nil{}))
    # A transient failure of an idempotent request may try again, after the server's Retry-After.
    fx("outcome_get_503", show.t3(judged(True{}, res(503, hs("retry-after", "2")))), show.t3(Retry.Transient{Some{2000n}}))
    fx("outcome_get_connect", show.t3(judged(True{}, Fail{Pure.ErrConnect{61, "refused"}})), show.t3(Retry.Transient{None{}}))
    # A client error is rejected: it stops, and it is not the target's failure.
    fx("outcome_rejected", show.t5([judged(True{}, res(404, Pure.empty())), judged(False{}, res(400, Pure.empty()))]), show.t5([Retry.Rejected{}, Retry.Rejected{}]))
    # A server error that is not transient, and an error that would repeat, are failed.
    fx("outcome_failed", show.t5([judged(True{}, res(501, Pure.empty())), judged(True{}, Fail{Pure.ErrDns{}})]), show.t5([Retry.Failed{}, Retry.Failed{}]))
    # The breaker counts the target's failures, and not a success or a client error.
    fx("breaker_counts", show.t6([counted(res(200, Pure.empty())), counted(res(404, Pure.empty())), counted(res(501, Pure.empty())), counted(Fail{Pure.ErrDns{}}), counted(res(503, Pure.empty()))]), show.t6([False{}, False{}, True{}, True{}, True{}]))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 10 fixtures")
