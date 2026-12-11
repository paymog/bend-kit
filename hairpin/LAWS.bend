import Base
import ./pure.bend as Hairpin
import ./redirect-proof.bend as Redirect
import bend-kit-url@0.4.1.0/url.bend as Url
import bend-kit-retry@0.3.0.0/retry.bend as Retry
import bend-kit-http@0.45.1.6/pure.bend as Pure
import bend-kit-time@0.3.0.6/pure.bend as Time
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def transient(o: Retry.Outcome) -> Bool:
  match o:
    case Retry.Transient{after}: True{}
    case _: False{}

def advice(r: Result<&1,&1,Pure.Err,Pure.Res> & Maybe<&2,String>) -> Bool:
  (res,suggestion) = r
  match suggestion:
    case None{}: False{}
    case Some{delay}: True{}

def classified(x: Result<&1,&1,Pure.Err,Pure.Res> & Hairpin.Verdict) -> Hairpin.Verdict:
  (result,verdict) = x
  verdict

law retry_only_if_safe:
  for +idem: Bool
  for now: Time.Instant
  for r: Result<&1,&1,Pure.Err,Pure.Res>
  {transient(Hairpin.outcome(idem,classified(Hairpin.judge(r)),now)) ==
    Bool.and(idem,advice(Pure.retry.judge(True{},r))) : Bool}

# One attempt's pure inputs to the same planner the HTTP loop calls after settling.
type Attempt is Data:
  Attempt{verdict: Hairpin.Verdict, wall: Time.Instant, budget: Retry.Budget, clock: Nat, jitter: Nat}

def next_plan(+idem: Bool, +policy: Retry.Policy, +n: Nat, a: Attempt) -> Retry.Plan:
  Attempt{verdict,wall,budget,clock,jitter} = a
  Retry.plan(Hairpin.outcome(idem,verdict,wall),policy,budget,n,clock,jitter)

def reached.next(plan: Retry.Plan, rest: Nat) -> Nat:
  match plan:
    case Retry.PlanStop{}: 1n
    case Retry.PlanWait{ms}: 1n+rest

def reached(trace: List<&2,Attempt>, +idem: Bool, +p: Retry.Policy, +n: Nat) -> Nat:
  match trace:
    case Nil{}: 0n
    case Con{a, rest}:
      reached.next(next_plan(idem,p,n,a),reached(rest,idem,p,1n+n))

law non_idempotent_trace_stops:
  for +p: Retry.Policy
  for +n: Nat
  for +a: Attempt
  for +rest: List<&2,Attempt>
  {reached(Con{a,rest},False{},p,n) == 1n : Nat}

# This is forwarding, not jar selection: a destination may receive its own cookies.
law redirect_trace_does_not_forward_credentials:
  for +mode: Pure.Mode
  for +left: Nat
  for +method: String
  for +from: Url.Abs
  for +headers: Redirect.Headers
  for +first: Redirect.Response
  for rest: List<&2,Redirect.Response>
  for +cert: Maybe<&2,Pure.Cert>
  for +ca: String
  {Redirect.trace_safe(rest,mode,Pure.redirect.origin(from),
    Redirect.route_step(mode,left,method,from,headers,first,cert,ca)) == True{} : Bool}

def hs(k: String, v: String) -> Map<&2, List<&2, String>>:
  Pure.set(Pure.empty(), k, v)

law target_relative:
  {Hairpin.target("https://api.example/v1/", "users/7") == Some{"https://api.example/v1/users/7"} : Maybe<&2, String>}

law target_absolute_ref:
  {Hairpin.target("https://api.example/v1/", "http://b.example/y") == Some{"http://b.example/y"} : Maybe<&2, String>}

law target_bad_base:
  {Hairpin.target("/v1/", "users") == None{} : Maybe<&2, String>}

# A request header replaces the default of its name, whatever the case of either.
law merge_override:
  {Pure.fields(Hairpin.merge(hs("accept", "a"), hs("ACCEPT", "b")), "accept") == ["b"] : List<&2, String>}

# The client owns Host and Content-Length, so a default cannot set them.
law merge_reserved:
  {Pure.fields(Hairpin.merge(hs("Host", "evil"), hs("content-length", "9")), "host") == Nil{} : List<&2, String>}

# ---- Hairpin's outcome classification

def epoch() -> Time.Instant:
  Time.Instant.of_unix(Int.I64.from_u32(0))

def judged(+idem: Bool, r: Result<&1, &1, Pure.Err, Pure.Res>) -> Retry.Outcome:
  Hairpin.outcome(idem, classified(Hairpin.judge(r)), epoch())

def counted(r: Result<&1, &1, Pure.Err, Pure.Res>) -> Bool:
  Retry.failed(judged(True{}, r))

def res(+status: U32, h: Map<&2, List<&2, String>>) -> Result<&1, &1, Pure.Err, Pure.Res>:
  Done{Pure.Res{status, h, Bytes.new(0)}}

# A transient failure of an idempotent request may try again, after the server's Retry-After.
law outcome_get_503:
  {judged(True{}, res(503, hs("retry-after", "2"))) == Retry.Transient{Some{2000n}} : Retry.Outcome}

law outcome_get_connect:
  {judged(True{}, Fail{Pure.ErrConnect{61, "refused"}}) == Retry.Transient{None{}} : Retry.Outcome}

# A client error is rejected: it stops, and it is not the target's failure.
law outcome_rejected:
  {[judged(True{}, res(404, Pure.empty())), judged(False{}, res(400, Pure.empty()))] == [Retry.Rejected{}, Retry.Rejected{}] : List<&2, Retry.Outcome>}

# A server error that is not transient, and an error that would repeat, are failed.
law outcome_failed:
  {[judged(True{}, res(501, Pure.empty())), judged(True{}, Fail{Pure.ErrDns{}})] == [Retry.Failed{}, Retry.Failed{}] : List<&2, Retry.Outcome>}

# The breaker counts the target's failures, and not a success or a client error.
law breaker_counts:
  {[counted(res(200, Pure.empty())), counted(res(404, Pure.empty())), counted(res(501, Pure.empty())), counted(Fail{Pure.ErrDns{}}), counted(res(503, Pure.empty()))] == [False{}, False{}, True{}, True{}, True{}] : List<&2, Bool>}
