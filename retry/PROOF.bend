import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ../lemmas/lemmas.bend as Lemmas
import ./retry.bend as Retry
import ./LAWS.bend as Laws

# ---- budget

def step.ok(ok: Bool, br: Retry.Breaker, p: Nat, d: Maybe<&2, Nat>)
  -> {Nat.add(Laws.spent(Laws.tri.g(Retry.admit.ok(ok, br, p, d))), Laws.left(Laws.tri.b(Retry.admit.ok(ok, br, p, d)))) == 1n+p : Nat}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def step.breaker(x: Retry.Breaker & Bool, p: Nat, d: Maybe<&2, Nat>)
  -> {Nat.add(Laws.spent(Laws.tri.g(Retry.admit.breaker(x, p, d))), Laws.left(Laws.tri.b(Retry.admit.breaker(x, p, d)))) == 1n+p : Nat}:
  match x:
    case (br, ok):
      step.ok(ok, br, p, d)

def step.late(late: Bool, br: Retry.Breaker, l: Nat, d: Maybe<&2, Nat>, now: Nat)
  -> {Nat.add(Laws.spent(Laws.tri.g(Retry.admit.late(late, br, l, d, now))), Laws.left(Laws.tri.b(Retry.admit.late(late, br, l, d, now)))) == l : Nat}:
  match late:
    case True{}:
      {==}
    case False{}:
      match l:
        case 0n:
          {==}
        case 1n+p:
          step.breaker(Retry.Breaker.admit(br, now), p, d)

def Laws.budget_step_exact(br, b, now):
  match b:
    case Retry.Budget{l, d}:
      step.late(Retry.Budget.late(now, d), br, l, d, now)

def Laws.budget_trace_exact(evs, br, b):
  match evs:
    case Nil{}:
      {==}
    case Con{e, rest}:
      match e:
        case Laws.EvTry{+now}:
          +s = Laws.spent(Laws.tri.g(Retry.admit(br, b, now)))
          +br2 = Laws.tri.br(Retry.admit(br, b, now))
          +b2 = Laws.tri.b(Retry.admit(br, b, now))
          %MNat.add_assoc_sym(s, Laws.runs(rest, br2, b2), Laws.left(Laws.runs.b(rest, br2, b2)))
            : {_ == Laws.left(b) : Nat}
          %Equal.sym(Nat, Nat.add(Laws.runs(rest, br2, b2), Laws.left(Laws.runs.b(rest, br2, b2))), Laws.left(b2), Laws.budget_trace_exact(rest, br2, b2))
            : {Nat.add(s, _) == Laws.left(b) : Nat}
          Laws.budget_step_exact(br, b, now)
        case Laws.EvDone{now, failed}:
          Laws.budget_trace_exact(rest, Retry.Breaker.done(br, now, failed), b)

def Laws.budget_bound(evs, br, b):
  MNat.le_of_add_eq(Laws.runs(evs, br, b), Laws.left(Laws.runs.b(evs, br, b)), Laws.left(b), Laws.budget_trace_exact(evs, br, b))

def Laws.budget_nested(inner, outer, br, b):
  +r1 = Laws.runs(inner, br, b)
  +br1 = Laws.runs.br(inner, br, b)
  +b1 = Laws.runs.b(inner, br, b)
  +r2 = Laws.runs(outer, br1, b1)
  %Laws.budget_trace_exact(inner, br, b)
    : MNat.le(Nat.add(r1, r2), _)
  MNat.add_le_add_left(r2, Laws.left(b1), r1, Laws.budget_bound(outer, br1, b1))

def succ_not_le(d: Nat) -> {Nat.is_le(1n+d, d) == False{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      succ_not_le(p)

def add_not_lt(u: Nat, k: Nat) -> {Nat.is_lt(Nat.add(u, k), u) == False{} : Bool}:
  match u:
    case 0n:
      match k:
        case 0n:
          {==}
        case 1n+q:
          {==}
    case 1n+v:
      add_not_lt(v, k)

def Laws.deadline_denies(br, left, d, k):
  %Equal.sym(Bool, Nat.is_le(d, Nat.add(d, k)), True{}, MNat.le_add_right(d, k))
    : {Laws.tri.g(Retry.admit.late(_, br, left, Some{d}, Nat.add(d, k))) == Retry.GateNo{Retry.DenyLate{}} : Retry.Gate}
  {==}

def Laws.deadline_before_admits(left, d):
  %Equal.sym(Bool, Nat.is_le(1n+d, d), False{}, succ_not_le(d))
    : {Laws.tri.g(Retry.admit.late(_, Retry.BreakerOff{}, 1n+left, Some{1n+d}, d)) == Retry.GateGo{} : Retry.Gate}
  {==}

# ---- backoff

def Laws.delay_le_cap(n, base, cap):
  match n:
    case 0n:
      MNat.min_le_right(base, cap)
    case 1n+p:
      +dp = Retry.delay(p, base, cap)
      MNat.min_le_right(Nat.add(dp, dp), cap)

def Laws.jitter_floor(d, r):
  MNat.le_add_right(Nat.div(d, 2n), Nat.mod(r, 1n+Nat.div(d, 2n)))

def half_twice(+d: Nat) -> {Nat.add(Nat.add(Nat.div(d, 2n), Nat.div(d, 2n)), Nat.mod(d, 2n)) == d : Nat}:
  %MNat.double_eq_add(Nat.div(d, 2n)) : {Nat.add(_, Nat.mod(d, 2n)) == d : Nat}
  MNat.double_div_two_add_mod_two(d)

def Laws.jitter_ceiling(d, r):
  +h = Nat.div(d, 2n)
  +m = Nat.mod(r, 1n+h)
  MNat.le_trans(Nat.add(h, m), Nat.add(h, h), d,
    MNat.add_le_add_left(m, h, h, MNat.le_of_lt_succ(m, h, MNat.mod_lt(r, h))),
    MNat.le_of_add_eq(Nat.add(h, h), Nat.mod(d, 2n), d, half_twice(d)))

def Laws.wait_le_cap(after, a, base, cap, d, n, r):
  match after:
    case None{}:
      +dl = Retry.delay(n, base, U32.to_nat(cap))
      MNat.le_trans(Retry.jitter(dl, r), dl, U32.to_nat(cap), Laws.jitter_ceiling(dl, r), Laws.delay_le_cap(n, base, U32.to_nat(cap)))
    case Some{ms}:
      MNat.min_le_right(ms, U32.to_nat(cap))

def Laws.wait_fits_u32(after, p, n, r):
  match p:
    case Retry.Policy{+a, +base, +cap, +d}:
      +w = Retry.wait(after, Retry.Policy{a, base, cap, d}, n, r)
      Lemmas.u32_to_from_nat(w, MNat.lt_of_le_of_lt(w, U32.to_nat(cap), Lemmas.pow2(32n),
        Laws.wait_le_cap(after, a, base, cap, d, n, r), Lemmas.u32_to_nat_lt(cap)))

# ---- plan

def Laws.plan_spent_stops(after, p, d, n, now, r):
  {==}

def Laws.plan_late_stops(after, p, left, n, now, r):
  +w = Retry.wait(after, p, n, r)
  %Equal.sym(Bool, Nat.is_le(now, Nat.add(now, w)), True{}, MNat.le_add_right(now, w))
    : {Bool.pick(Retry.Plan, _, Retry.PlanStop{}, Retry.PlanWait{w}) == Retry.PlanStop{} : Retry.Plan}
  {==}

# ---- circuit

def Laws.open_denies_before_cooldown(c, now, k):
  %Equal.sym(Bool, Nat.is_lt(now, 1n+Nat.add(now, k)), True{}, MNat.lt_succ_of_le(now, Nat.add(now, k), MNat.le_add_right(now, k)))
    : {Retry.open.admit(_, Retry.Circuit.probes(c), 1n+Nat.add(now, k)) == (Retry.CircuitOpen{1n+Nat.add(now, k)}, False{}) : Retry.State & Bool}
  {==}

def Laws.open_probes_after_cooldown(t, w, cd, p, u, k):
  %Equal.sym(Bool, Nat.is_lt(Nat.add(u, k), u), False{}, add_not_lt(u, k))
    : {Retry.open.admit(_, 1n+p, u) == (Retry.CircuitHalf{1n}, True{}) : Retry.State & Bool}
  {==}

def pl.half(go: Bool, +k: Nat, +p: Nat, e: {go == Nat.is_lt(k, p) : Bool}, h: MNat.le(k, p))
  -> MNat.le(Laws.busy(Laws.fst(Retry.half.admit(go, k))), p):
  match go:
    case True{}:
      MNat.succ_le_of_lt(k, p, Equal.sym(Bool, True{}, Nat.is_lt(k, p), e))
    case False{}:
      h

def pl.open(early: Bool, +p: Nat, u: Nat) -> MNat.le(Laws.busy(Laws.fst(Retry.open.admit(early, p, u))), p):
  match early:
    case True{}:
      MNat.zero_le(p)
    case False{}:
      pl.half(Nat.is_lt(0n, p), 0n, p, {==}, MNat.zero_le(p))

def Laws.probe_limit(c, s, now, h):
  match s:
    case Retry.CircuitClosed{fs}:
      MNat.zero_le(Retry.Circuit.probes(c))
    case Retry.CircuitOpen{u}:
      pl.open(Nat.is_lt(now, u), Retry.Circuit.probes(c), u)
    case Retry.CircuitHalf{k}:
      pl.half(Nat.is_lt(k, Retry.Circuit.probes(c)), k, Retry.Circuit.probes(c), {==}, h)

def df.trip(under: Bool, fs: List<&2, Nat>, until: Nat) -> {Laws.busy(Retry.closed.trip(under, fs, until)) == 0n : Nat}:
  match under:
    case True{}:
      {==}
    case False{}:
      {==}

def df.closed(c: Retry.Circuit, fs: List<&2, Nat>, +now: Nat) -> {Laws.busy(Retry.closed.fail(c, fs, now)) == 0n : Nat}:
  match c:
    case Retry.Circuit{t, w, cd, p}:
      +kept = {Con{now, Retry.prune(now, w, fs)} : List<&2, Nat>}
      df.trip(Nat.is_lt(List.length(&2, Nat, kept), t), kept, Nat.add(now, cd))

def Laws.done_frees_probes(c, s, now, failed):
  match s:
    case Retry.CircuitClosed{fs}:
      match failed:
        case False{}:
          {==}
        case True{}:
          df.closed(c, fs, now)
    case Retry.CircuitOpen{u}:
      {==}
    case Retry.CircuitHalf{k}:
      match failed:
        case False{}:
          {==}
        case True{}:
          {==}

def ut.trip(under: Bool, +t: Nat, +kept: List<&2, Nat>, until: Nat, e: {under == Nat.is_lt(List.length(&2, Nat, kept), t) : Bool})
  -> {Laws.under(t, Retry.closed.trip(under, kept, until)) == True{} : Bool}:
  match under:
    case True{}:
      Equal.sym(Bool, True{}, Nat.is_lt(List.length(&2, Nat, kept), t), e)
    case False{}:
      {==}

def Laws.closed_failure_under_threshold(t, w, cd, p, fs, now):
  +kept = {Con{now, Retry.prune(now, w, fs)} : List<&2, Nat>}
  ut.trip(Nat.is_lt(List.length(&2, Nat, kept), t), t, kept, Nat.add(now, cd), {==})

def Laws.half_full_denies():
  {==}

def trace_bound(ev: Laws.Ev, +c: Retry.Circuit, +s: Retry.State, h: MNat.le(Laws.busy(s), Retry.Circuit.probes(c))) ->
  MNat.le(Laws.busy(Laws.state_step(c, s, ev)), Retry.Circuit.probes(c)):
  match ev:
    case Laws.EvTry{now}: Laws.probe_limit(c, s, now, h)
    case Laws.EvDone{+now, +failed}:
      %Equal.sym(Nat, Laws.busy(Retry.State.done(c, s, now, failed)), 0n, Laws.done_frees_probes(c, s, now, failed)) : MNat.le(_, Retry.Circuit.probes(c))
      MNat.zero_le(Retry.Circuit.probes(c))

def Laws.probe_trace_limit(evs, c, s, h):
  match evs:
    case Nil{}: h
    case Con{+ev, t}: Laws.probe_trace_limit(t, c, Laws.state_step(c, s, ev), trace_bound(ev, c, s, h))

def Descending(+max: Nat, fs: List<&2, Nat>) -> Data:
  match fs:
    case Nil{}: Unit
    case Con{+t, tail}: Sigma<&2, &2, MNat.le(t, max), _ => Descending(t, tail)>

def History(+now: Nat, s: Retry.State) -> Data:
  match s:
    case Retry.CircuitClosed{fs}: Descending(now, fs)
    case Retry.CircuitOpen{_}: Unit
    case Retry.CircuitHalf{_}: Unit

def widen(+fs: List<&2, Nat>, +old: Nat, +new: Nat, time: MNat.le(old, new), h: Descending(old, fs)) ->
  Descending(new, fs):
  match fs:
    case Nil{}: Unit{}
    case Con{+t, tail}:
      (head, rest) = h
      (MNat.le_trans(t, old, new, head, time), rest)

def expired(+fs: List<&2, Nat>, +max: Nat, +now: Nat, +w: Nat,
  +limit: MNat.le(Nat.add(max, w), now), h: Descending(max, fs)) ->
  {Laws.recent(fs, now, w) == Nil{} : List<&2, Nat>}:
  match fs:
    case Nil{}: {==}
    case Con{+t, +tail}:
      (head, rest) = h
      +old = MNat.le_trans(Nat.add(t, w), Nat.add(max, w), now, MNat.add_le_add_right(t, max, w, head), limit)
      %Equal.sym(Bool, Nat.is_lt(now, Nat.add(t, w)), False{}, MNat.not_lt_of_le(Nat.add(t, w), now, old)) :
        {Bool.pick(List<&2, Nat>, _, t <> Laws.recent(tail, now, w), Laws.recent(tail, now, w)) == Nil{} : List<&2, Nat>}
      expired(tail, t, now, w, old, rest)

def prune_case(keep: Bool, +t: Nat, +tail: List<&2, Nat>, +now: Nat, +w: Nat,
  e: {Nat.is_lt(now, Nat.add(t, w)) == keep : Bool}, h: Descending(t, tail),
  ih: {Retry.prune(now, w, tail) == Laws.recent(tail, now, w) : List<&2, Nat>}) ->
  {Bool.pick(List<&2, Nat>, keep, t <> Retry.prune(now, w, tail), Nil{}) ==
    Bool.pick(List<&2, Nat>, keep, t <> Laws.recent(tail, now, w), Laws.recent(tail, now, w)) : List<&2, Nat>}:
  match keep:
    case True{}:
      Equal.cong(List<&2, Nat>, List<&2, Nat>, xs => t <> xs, Retry.prune(now, w, tail), Laws.recent(tail, now, w), ih)
    case False{}:
      Equal.sym(List<&2, Nat>, Laws.recent(tail, now, w), Nil{},
        expired(tail, t, now, w, MNat.le_of_not_lt(now, Nat.add(t, w), e), h))

def prune_model(+fs: List<&2, Nat>, +max: Nat, +now: Nat, +w: Nat, h: Descending(max, fs)) ->
  {Retry.prune(now, w, fs) == Laws.recent(fs, now, w) : List<&2, Nat>}:
  match fs:
    case Nil{}: {==}
    case Con{+t, +tail}:
      (_, rest) = h
      +ordered : Descending(t, tail) = rest
      prune_case(Nat.is_lt(now, Nat.add(t, w)), t, tail, now, w, {==}, ordered, prune_model(tail, t, now, w, ordered))

def prune_order_case(keep: Bool, +max: Nat, +t: Nat, +tail: List<&2, Nat>,
  head: MNat.le(t, max), rest: Descending(t, tail)) ->
  Descending(max, Bool.pick(List<&2, Nat>, keep, t <> tail, Nil{})):
  match keep:
    case True{}: (head, rest)
    case False{}: Unit{}

def prune_order(+fs: List<&2, Nat>, +max: Nat, +now: Nat, +w: Nat, h: Descending(max, fs)) ->
  Descending(max, Retry.prune(now, w, fs)):
  match fs:
    case Nil{}: Unit{}
    case Con{+t, +tail}:
      (head, rest) = h
      prune_order_case(Nat.is_lt(now, Nat.add(t, w)), max, t, Retry.prune(now, w, tail), head, prune_order(tail, t, now, w, rest))

def half_history(yes: Bool, k: Nat, +now: Nat) -> History(now, Laws.fst(Retry.half.admit(yes, k))):
  match yes:
    case False{}: Unit{}
    case True{}: Unit{}

def open_history(early: Bool, +p: Nat, u: Nat, +now: Nat) ->
  History(now, Laws.fst(Retry.open.admit(early, p, u))):
  match early:
    case True{}: Unit{}
    case False{}: half_history(Nat.is_lt(0n, p), 0n, now)

def admit_history(+c: Retry.Circuit, s: Retry.State, +prev: Nat, +now: Nat,
  time: MNat.le(prev, now), h: History(prev, s)) -> History(now, Laws.fst(Retry.State.admit(c, s, now))):
  match s:
    case Retry.CircuitClosed{+fs}: widen(fs, prev, now, time, h)
    case Retry.CircuitOpen{+u}: open_history(Nat.is_lt(now, u), Retry.Circuit.probes(c), u, now)
    case Retry.CircuitHalf{+k}: half_history(Nat.is_lt(k, Retry.Circuit.probes(c)), k, now)

def trip_history(keep: Bool, +fs: List<&2, Nat>, +now: Nat, until: Nat, h: Descending(now, fs)) ->
  History(now, Retry.closed.trip(keep, now <> fs, until)):
  match keep:
    case True{}: (MNat.le_refl(now), h)
    case False{}: Unit{}

def fail_history(c: Retry.Circuit, +fs: List<&2, Nat>, +prev: Nat, +now: Nat,
  time: MNat.le(prev, now), h: Descending(prev, fs)) -> History(now, Retry.closed.fail(c, fs, now)):
  match c:
    case Retry.Circuit{+threshold, +w, cd, _}:
      +kept = Retry.prune(now, w, fs)
      trip_history(Nat.is_lt(List.length(&2, Nat, now <> kept), threshold), kept, now, Nat.add(now, cd),
        prune_order(fs, now, now, w, widen(fs, prev, now, time, h)))

def done_history(s: Retry.State, failed: Bool, +c: Retry.Circuit, +prev: Nat, +now: Nat,
  time: MNat.le(prev, now), h: History(prev, s)) -> History(now, Retry.State.done(c, s, now, failed)):
  match s failed:
    case Retry.CircuitClosed{+fs} True{}: fail_history(c, fs, prev, now, time, h)
    case Retry.CircuitClosed{_} False{}: Unit{}
    case Retry.CircuitOpen{_} _: Unit{}
    case Retry.CircuitHalf{_} True{}: Unit{}
    case Retry.CircuitHalf{_} False{}: Unit{}

def step_history(ev: Laws.Ev, +c: Retry.Circuit, +s: Retry.State, +prev: Nat,
  time: MNat.le(prev, Laws.event_time(ev)), h: History(prev, s)) ->
  History(Laws.event_time(ev), Laws.state_step(c, s, ev)):
  match ev:
    case Laws.EvTry{+now}: admit_history(c, s, prev, now, time, h)
    case Laws.EvDone{+now, failed}: done_history(s, failed, c, prev, now, time, h)

def trip_model(keep: Bool, +fs: List<&2, Nat>, +until: Nat) ->
  {Retry.closed.trip(keep, fs, until) == Bool.pick(Retry.State, keep, Retry.CircuitClosed{fs}, Retry.CircuitOpen{until}) : Retry.State}:
  match keep:
    case True{}: {==}
    case False{}: {==}

def fail_model(c: Retry.Circuit, +fs: List<&2, Nat>, +prev: Nat, +now: Nat, h: Descending(prev, fs)) ->
  {Retry.closed.fail(c, fs, now) == Laws.window_fail(c, fs, now) : Retry.State}:
  match c:
    case Retry.Circuit{threshold, +w, cd, _}:
      +kept : List<&2, Nat> = now <> Retry.prune(now, w, fs)
      +p = Nat.is_lt(List.length(&2, Nat, kept), threshold)
      +until = Nat.add(now, cd)
      %prune_model(fs, prev, now, w, h) :
        {Retry.closed.trip(p, kept, until) ==
          Bool.pick(Retry.State, Nat.is_lt(List.length(&2, Nat, now <> _), threshold), Retry.CircuitClosed{now <> _}, Retry.CircuitOpen{until}) : Retry.State}
      trip_model(p, kept, until)

def window_model(+s: Retry.State, +ev: Laws.Ev, +c: Retry.Circuit, +prev: Nat, h: History(prev, s)) ->
  {Laws.state_step(c, s, ev) == Laws.window_step(c, s, ev) : Retry.State}:
  match s ev:
    case Retry.CircuitClosed{+fs} Laws.EvDone{+now, True{}}: fail_model(c, fs, prev, now, h)
    case Retry.CircuitClosed{_} Laws.EvDone{_, False{}}: {==}
    case Retry.CircuitClosed{_} Laws.EvTry{_}: {==}
    case Retry.CircuitOpen{_} _: {==}
    case Retry.CircuitHalf{_} _: {==}

def window_trace_from(+evs: List<&2, Laws.Ev>, +c: Retry.Circuit, +s: Retry.State, +prev: Nat,
  order: Laws.Monotone(evs, prev), +h: History(prev, s)) ->
  {Laws.state_run(evs, c, s) == Laws.window_run(evs, c, s) : Retry.State}:
  match evs:
    case Nil{}: {==}
    case Con{+ev, +t}:
      (time, tail) = order
      +next = Laws.state_step(c, s, ev)
      %window_model(s, ev, c, prev, h) : {Laws.state_run(t, c, next) == Laws.window_run(t, c, _) : Retry.State}
      window_trace_from(t, c, next, Laws.event_time(ev), tail, step_history(ev, c, s, prev, time, h))

def Laws.window_trace(evs, c, h):
  window_trace_from(evs, c, Retry.CircuitClosed{Nil{}}, 0n, h, Unit{})
