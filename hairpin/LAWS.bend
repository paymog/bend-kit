import Base
import ./pure.bend as Hairpin
import ./redirect-proof.bend as Redirect
import bend-kit-url@0.4.1.0/url.bend as Url
import bend-kit-retry@0.3.0.0/retry.bend as Retry
import bend-kit-http@0.46.0.0/pure.bend as Pure
import bend-kit-time@0.4.0.0/pure.bend as Time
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

def res(+status: U32, h: Map<&2, List<&2, String>>) -> Result<&1, &1, Pure.Err, Pure.Res>:
  Done{Pure.Res{status, h, Bytes.new(0)}}
