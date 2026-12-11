import Base
import ./LAWS.bend as Laws
import ./pure.bend as H
import bend-kit-retry@0.3.0.0/retry.bend as Retry
import bend-kit-http@0.45.1.6/pure.bend as Pure
import bend-kit-time@0.3.0.6/pure.bend as Time
import ./redirect-proof.bend as Redirect
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def settled_status(idem: Bool, low: Bool, mid: Bool, now: Time.Instant) ->
    {Laws.transient(H.outcome(idem,Bool.pick(H.Verdict,low,H.VerdictOk{},Bool.pick(H.Verdict,mid,H.VerdictCaller{},H.VerdictTarget{})),now)) == False{} : Bool}:
  match low mid:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def without_advice(idem: Bool, now: Time.Instant, r: Result<&1,&1,Pure.Err,Pure.Res>) ->
    {Laws.transient(H.outcome(idem,Laws.classified(H.judge.settled(r)),now)) == False{} : Bool}:
  match r:
    case Fail{e}: {==}
    case Done{Pure.Res{+s,h,b}}:
      settled_status(idem,U32.is_lt(s,400),U32.is_lt(s,500),now)

def retry_safe(+idem: Bool, now: Time.Instant, x: Result<&1,&1,Pure.Err,Pure.Res> & Maybe<&2,String>) ->
    {Laws.transient(H.outcome(idem,Laws.classified(H.judge.of(x)),now)) == Bool.and(idem,Laws.advice(x)) : Bool}:
  match idem x:
    case True{} Tuple{r,Some{after}}: {==}
    case False{} Tuple{r,Some{after}}: {==}
    case True{} Tuple{r,None{}}: without_advice(True{},now,r)
    case False{} Tuple{r,None{}}: without_advice(False{},now,r)

def Laws.retry_only_if_safe(idem,now,r):
  retry_safe(idem,now,Pure.retry.judge(True{},r))

def stopping(v: H.Verdict, wall: Time.Instant, p: Retry.Policy, b: Retry.Budget, n: Nat, now: Nat, rnd: Nat) ->
    {Retry.plan(H.outcome(False{},v,wall),p,b,n,now,rnd) == Retry.PlanStop{} : Retry.Plan}:
  match v:
    case H.VerdictOk{}: {==}
    case H.VerdictCaller{}: {==}
    case H.VerdictTarget{}: {==}
    case H.VerdictAgain{after}: {==}

def unsafe_plan_stops(p: Retry.Policy, n: Nat, a: Laws.Attempt) ->
    {Laws.next_plan(False{},p,n,a) == Retry.PlanStop{} : Retry.Plan}:
  Laws.Attempt{v,wall,b,now,rnd} = a
  stopping(v,wall,p,b,n,now,rnd)

def Laws.non_idempotent_trace_stops(p,n,a,rest):
  %Equal.sym(Retry.Plan,Laws.next_plan(False{},p,n,a),Retry.PlanStop{},unsafe_plan_stops(p,n,a)) :
    {Laws.reached.next(_,Laws.reached(rest,False{},p,1n+n)) == 1n : Nat}
  {==}

def Laws.redirect_trace_does_not_forward_credentials(mode,left,method,from,headers,first,rest,cert,ca):
  Redirect.trace_sound(rest,mode,Pure.redirect.origin(from),
    Redirect.route_step(mode,left,method,from,headers,first,cert,ca),
    Redirect.step_safe(mode,left,method,from,headers,Bytes.new(0),Redirect.response(first),cert,ca))

def Laws.target_relative():
  {==}

def Laws.target_absolute_ref():
  {==}

def Laws.target_bad_base():
  {==}

def Laws.merge_override():
  {==}

def Laws.merge_reserved():
  {==}

def Laws.outcome_get_503():
  {==}

def Laws.outcome_get_connect():
  {==}

def Laws.outcome_rejected():
  {==}

def Laws.outcome_failed():
  {==}

def Laws.breaker_counts():
  {==}
