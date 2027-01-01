import Base
import ./pure.bend as J
import ./wire-model.bend as W
import ./wire-proof.bend as Wire
import ./wire-body-proof.bend as Body
import ./wire-step-proof.bend as Step
import ./wire-torn-proof.bend as Torn
import ./wire-frame-proof.bend as Frame
import ./wire-prefix-model.bend as P
import ./wire-prefix-cut-proof.bend as Cut
import ./wire-replay-proof.bend as Replay
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/list.bend as ListProof
import bend-mathlib@0.8.0.0/bool.bend as BoolProof

def Fits(+max: U32, rs: P.Records()) -> Type:
  match rs:
    case Nil{}:
      Unit
    case Con{p, more}:
      N.le(W.len(p), U32.to_nat(max)) & Fits(max, more)

def fits_nat(+p: P.Octets(), +max: U32, h: N.le(W.len(p), U32.to_nat(max))) ->
    {U32.to_nat(U32.from_nat(W.len(p))) == W.len(p) : Nat}:
  L.u32_to_from_nat(W.len(p), N.lt_of_le_of_lt(W.len(p), U32.to_nat(max), L.pow2(32n), h, L.u32_to_nat_lt(max)))

def flag(rs: P.Records(), +k: Nat) -> Bool:
  match rs k:
    case Nil{} _:
      False{}
    case Con{p, t} 0n:
      False{}
    case Con{p, t} 1n+m:
      Nat.is_le(P.width(p), 1n+m)

def observed(~A: Type, ~step: A -> P.Octets() -> A, +base: Nat, r: P.Prefix, acc: A) -> Replay.Observation<A>:
  P.Prefix{rs, tail, pos} = r
  Replay.At{List.foldl(~&2, ~P.Octets(), ~A, ~step, rs, acc), tail, Nat.add(base, pos)}

def add_observed(~A: Type, ~step: A -> P.Octets() -> A, +base: Nat, +p: P.Octets(), r: P.Prefix, -acc: A) ->
    {observed(~A, ~step, Nat.add(base, P.width(p)), r, step(acc, p)) == observed(~A, ~step, base, P.add_record(p, r), acc) : Replay.Observation<A>}:
  P.Prefix{+rs, +tail, +pos} = r
  -a = List.foldl(~&2, ~P.Octets(), ~A, ~step, rs, step(acc, p))
  Equal.cong(Nat, Replay.Observation<A>, k => Replay.At{a, tail, k}, Nat.add(Nat.add(base, P.width(p)), pos), Nat.add(base, Nat.add(P.width(p), pos)), N.add_assoc(base, P.width(p), pos))

def add_count(+p: P.Octets(), r: P.Prefix) -> {Cut.count(P.add_record(p, r)) == 1n+Cut.count(r) : Nat}:
  P.Prefix{rs, tail, pos} = r
  {==}

def empty_step(~A: Type, ~step: A -> P.Octets() -> A, fuel: Nat, +max: U32, -acc: A) ->
    {J.list.replay(~A, ~step, fuel, max, W.lift(fuel, Nil{}), acc) == J.Replay{acc, J.Clean{}, Nil{}} : J.Replay<A, P.Octets()>}:
  match fuel:
    case 0n:
      {==}
    case 1n+m:
      {==}

def cut_offset(~A: Type, +total: Nat, +base: Nat, +k: Nat, +rest: P.Octets(), +tail: J.Tail, -acc: A,
    e: {Nat.add(base, k) == total : Nat}, w: {W.len(rest) == k : Nat}) ->
    {Replay.list_observation(A, total, J.Replay{acc, tail, rest}) == Replay.At{acc, tail, Nat.add(base, 0n)} : Replay.Observation<A>}:
  %Equal.sym(Nat, W.len(rest), k, w) : {Replay.At{acc, tail, Nat.sub(total, _)} == Replay.At{acc, tail, Nat.add(base, 0n)} : Replay.Observation<A>}
  %e : {Replay.At{acc, tail, Nat.sub(_, k)} == Replay.At{acc, tail, Nat.add(base, 0n)} : Replay.Observation<A>}
  %Equal.sym(Nat, Nat.add(base, 0n), base, N.add_zero(base)) : {Replay.At{acc, tail, Nat.sub(Nat.add(base, k), k)} == Replay.At{acc, tail, _} : Replay.Observation<A>}
  Equal.cong(Nat, Replay.Observation<A>, p => Replay.At{acc, tail, p}, Nat.sub(Nat.add(base, k), k), base, N.add_sub_cancel(base, k))

def empty_at(~A: Type, ~step: A -> P.Octets() -> A, +fuel: Nat, +max: U32, +total: Nat, +base: Nat, -acc: A,
    e: {Nat.add(base, 0n) == total : Nat}) ->
    {Replay.list_observation(A, total, J.list.replay(~A, ~step, fuel, max, W.lift(fuel, Nil{}), acc)) == Replay.At{acc, J.Clean{}, Nat.add(base, 0n)} : Replay.Observation<A>}:
  %Equal.sym(J.Replay<A, P.Octets()>, J.list.replay(~A, ~step, fuel, max, W.lift(fuel, Nil{}), acc), J.Replay{acc, J.Clean{}, Nil{}}, empty_step(~A, ~step, fuel, max, acc)) :
    {Replay.list_observation(A, total, _) == Replay.At{acc, J.Clean{}, Nat.add(base, 0n)} : Replay.Observation<A>}
  cut_offset(~A, total, base, 0n, Nil{}, J.Clean{}, acc, e, {==})

def torn_step(~A: Type, ~step: A -> P.Octets() -> A, fuel: Nat, +max: U32, +s: P.Octets(), -acc: A) ->
    {Replay.model_go(~A, ~step, fuel, max, J.Short{s}, acc) == J.Replay{acc, J.Torn{}, s} : J.Replay<A, P.Octets()>}:
  match fuel:
    case 0n:
      {==}
    case 1n+m:
      {==}

def short_at(~A: Type, ~step: A -> P.Octets() -> A, +fuel: Nat, +max: U32, +total: Nat, +base: Nat, +k: Nat, +p: P.Octets(), -acc: A,
    +small: N.le(W.len(p), U32.to_nat(max)), +cut: N.lt(1n+k, P.width(p)), e: {Nat.add(base, 1n+k) == total : Nat}) ->
    {Replay.list_observation(A, total, J.list.replay(~A, ~step, fuel, max, W.lift(fuel, W.take(P.raw_frame(p), 1n+k)), acc)) == Replay.At{acc, J.Torn{}, Nat.add(base, 0n)} : Replay.Observation<A>}:
  +n = U32.from_nat(W.len(p))
  +raw = W.take(P.raw_frame(p), 1n+k)
  +s = W.lift(fuel, raw)
  +nh = fits_nat(p, max, small)
  +lt : N.lt(1n+k, Nat.add(12n, U32.to_nat(n))) = (%Equal.sym(Nat, U32.to_nat(n), W.len(p), nh) : N.lt(1n+k, Nat.add(12n, _)); cut)
  +hc : N.le(U32.to_nat(n), U32.to_nat(max)) = (%Equal.sym(Nat, U32.to_nat(n), W.len(p), nh) : N.le(_, U32.to_nat(max)); small)
  %Equal.sym(Step.Step(), J.list.next(max, s), J.Short{s}, Torn.torn_next(k, fuel, max, n, p, hc, lt)) :
    {Replay.list_observation(A, total, Replay.model_go(~A, ~step, fuel, max, _, acc)) == Replay.At{acc, J.Torn{}, Nat.add(base, 0n)} : Replay.Observation<A>}
  %Equal.sym(J.Replay<A, P.Octets()>, Replay.model_go(~A, ~step, fuel, max, J.Short{s}, acc), J.Replay{acc, J.Torn{}, s}, torn_step(~A, ~step, fuel, max, s, acc)) :
    {Replay.list_observation(A, total, _) == Replay.At{acc, J.Torn{}, Nat.add(base, 0n)} : Replay.Observation<A>}
  +pr = Equal.trans(Nat, W.len(s), W.len(raw), 1n+k, Wire.lift_length(fuel, raw), Body.take_length(1n+k, P.raw_frame(p), N.le_of_lt(1n+k, P.width(p), cut)))
  cut_offset(~A, total, base, 1n+k, s, J.Torn{}, acc, e, pr)

def after_cut(+p: P.Octets(), +tail: P.Octets(), +k: Nat, h: N.le(P.width(p), k)) ->
    {W.take(W.cat(P.raw_frame(p), tail), k) == W.cat(P.raw_frame(p), W.take(tail, Nat.sub(k, P.width(p)))) : P.Octets()}:
  Cut.take_across(P.raw_frame(p), tail, k, h)

def after_total(+base: Nat, +w: Nat, +k: Nat, +total: Nat, h: N.le(w, k), e: {Nat.add(base, k) == total : Nat}) ->
    {Nat.add(Nat.add(base, w), Nat.sub(k, w)) == total : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(base, w), Nat.sub(k, w)), Nat.add(base, Nat.add(w, Nat.sub(k, w))), N.add_assoc(base, w, Nat.sub(k, w))) : {_ == total : Nat}
  %Equal.sym(Nat, Nat.add(w, Nat.sub(k, w)), k, N.add_sub_of_le(w, k, h)) : {Nat.add(base, _) == total : Nat}
  e

def lift_full(+fuel: Nat, +p: P.Octets(), +rest: P.Octets(), +max: U32, h: N.le(W.len(p), U32.to_nat(max))) ->
    {W.lift(1n+fuel, W.cat(P.raw_frame(p), rest)) == W.cat(J.list.frame(p), W.lift(fuel, rest)) : P.Octets()}:
  Frame.lift_full(fuel, U32.from_nat(W.len(p)), p, rest, Equal.sym(Nat, U32.to_nat(U32.from_nat(W.len(p))), W.len(p), fits_nat(p, max, h)))

def count_remainder(+base: Nat, +tail: P.Prefix, +p: P.Octets(), h: N.le(Cut.count(P.add_record(p, tail)), 1n+base)) -> N.le(Cut.count(tail), base):
  %Equal.sym(Nat, 1n+Cut.count(tail), Cut.count(P.add_record(p, tail)), Equal.sym(Nat, Cut.count(P.add_record(p, tail)), 1n+Cut.count(tail), add_count(p, tail))) : N.le(_, 1n+base)
  h

def go(~A: Type, ~step: A -> P.Octets() -> A,
    ~frame_next: @+max:U32 -> @+p:P.Octets() -> @+t:P.Octets() -> N.le(W.len(p), U32.to_nat(max)) -> {J.list.next(max, W.cat(J.list.frame(p), t)) == J.Got{p, t} : Step.Step()},
    rs: P.Records(), +cut: Nat, whole: Bool, +fuel: Nat, +max: U32, +total: Nat, +base: Nat, -acc: A, valid: Fits(max, rs),
    +hf: {flag(rs, cut) == whole : Bool}, hx: N.le(cut, W.len(P.raw(rs))), e: {Nat.add(base, cut) == total : Nat},
    enough: N.le(Cut.count(P.expected(rs, cut)), fuel)) ->
    {Replay.list_observation(A, total, J.list.replay(~A, ~step, fuel, max, W.lift(fuel, W.take(P.raw(rs), cut)), acc)) ==
     observed(~A, ~step, base, P.expected(rs, cut), acc) : Replay.Observation<A>}:
  match rs cut whole fuel:
    case Nil{} 0n _ n:
      empty_at(~A, ~step, n, max, total, base, acc, e)
    case Nil{} 1n+m _ n:
      Empty.absurd({Replay.list_observation(A, total, J.list.replay(~A, ~step, n, max, W.lift(n, Nil{}), acc)) == Replay.At{acc, J.Clean{}, Nat.add(base, 0n)} : Replay.Observation<A>}, BoolProof.false_ne_true(hx))
    case Con{p, t} 0n _ n:
      %Equal.sym(P.Octets(), W.take(P.raw(Con{p, t}), 0n), Nil{}, Cut.take_zero(P.raw(Con{p, t}))) : {Replay.list_observation(A, total, J.list.replay(~A, ~step, n, max, W.lift(n, _), acc)) == Replay.At{acc, J.Clean{}, Nat.add(base, 0n)} : Replay.Observation<A>}
      empty_at(~A, ~step, n, max, total, base, acc, e)
    case Con{+p, +t} 1n+ +k False{} n:
      (small, _) = valid
      +kk : Nat = 1n+k
      +not = Nat.is_le(P.width(p), kk)
      +cut_lt : N.lt(kk, P.width(p)) = (%Equal.sym(Bool, Nat.is_lt(kk, P.width(p)), Bool.not(not), Equal.sym(Bool, Bool.not(not), Nat.is_lt(kk, P.width(p)), N.not_is_le(P.width(p), kk))) : {_ == True{} : Bool}; %Equal.sym(Bool, not, False{}, hf) : {Bool.not(_) == True{} : Bool}; {==})
      %Equal.sym(Bool, not, False{}, hf) : {Replay.list_observation(A, total, J.list.replay(~A, ~step, n, max, W.lift(n, W.take(P.raw(Con{p, t}), kk)), acc)) == observed(~A, ~step, base, P.choose(_, p, _ => P.expected(t, Nat.sub(kk, P.width(p)))), acc) : Replay.Observation<A>}
      %Equal.sym(P.Octets(), W.take(P.raw(Con{p, t}), kk), W.take(P.raw_frame(p), kk), Cut.within(P.raw_frame(p), P.raw(t), kk, N.le_of_lt(kk, P.width(p), cut_lt))) : {Replay.list_observation(A, total, J.list.replay(~A, ~step, n, max, W.lift(n, _), acc)) == Replay.At{acc, J.Torn{}, Nat.add(base, 0n)} : Replay.Observation<A>}
      short_at(~A, ~step, n, max, total, base, k, p, acc, small, cut_lt, e)
    case Con{+p, +t} 1n+ +k True{} 0n:
      +kk : Nat = 1n+k
      +rest = P.expected(t, Nat.sub(kk, P.width(p)))
      +bad : N.le(1n+Cut.count(rest), 0n) = (%add_count(p, rest) : N.le(_, 0n); %hf : N.le(Cut.count(P.choose(_, p, _ => rest)), 0n); enough)
      Empty.absurd({Replay.list_observation(A, total, J.list.replay(~A, ~step, 0n, max, W.lift(0n, W.take(P.raw(Con{p, t}), kk)), acc)) == observed(~A, ~step, base, P.expected(Con{p, t}, kk), acc) : Replay.Observation<A>}, BoolProof.false_ne_true(bad))
    case Con{+p, +t} 1n+ +k True{} 1n+ +n:
      (+small, good) = valid
      +kk : Nat = 1n+k
      +w = P.width(p)
      +r = Nat.sub(kk, w)
      +rest = P.expected(t, r)
      +tail = W.take(P.raw(t), r)
      +s = W.lift(n, tail)
      +known : N.le(w, kk) = hf
      +reduced : N.le(Cut.count(P.add_record(p, rest)), 1n+n) = (%hf : N.le(Cut.count(P.choose(_, p, _ => rest)), 1n+n); enough)
      +total_width = W.len(P.raw(Con{p, t}))
      +following = W.len(P.raw(t))
      +widths : {Nat.add(w, following) == total_width : Nat} = ListProof.length_append_sym(&2, U32, P.raw_frame(p), P.raw(t))
      +hrest : N.le(r, following) = (
        %N.add_sub_cancel_left(w, following) : N.le(r, _)
        %Equal.sym(Nat, Nat.add(w, following), total_width, widths) : N.le(r, Nat.sub(_, w))
        N.sub_le_sub_right(kk, total_width, hx, w))
      +to_raw = after_cut(p, P.raw(t), kk, known)
      +sym = lift_full(n, p, tail, max, small)
      +model = frame_next(max, p, s, small)
      -a = step(acc, p)
      %Equal.sym(Bool, Nat.is_le(w, kk), True{}, hf) : {Replay.list_observation(A, total, J.list.replay(~A, ~step, 1n+n, max, W.lift(1n+n, W.take(P.raw(Con{p, t}), kk)), acc)) == observed(~A, ~step, base, P.choose(_, p, _ => rest), acc) : Replay.Observation<A>}
      %Equal.sym(P.Octets(), W.take(P.raw(Con{p, t}), kk), W.cat(P.raw_frame(p), tail), to_raw) : {Replay.list_observation(A, total, J.list.replay(~A, ~step, 1n+n, max, W.lift(1n+n, _), acc)) == observed(~A, ~step, base, P.add_record(p, rest), acc) : Replay.Observation<A>}
      %Equal.sym(P.Octets(), W.lift(1n+n, W.cat(P.raw_frame(p), tail)), W.cat(J.list.frame(p), s), sym) : {Replay.list_observation(A, total, J.list.replay(~A, ~step, 1n+n, max, _, acc)) == observed(~A, ~step, base, P.add_record(p, rest), acc) : Replay.Observation<A>}
      %Equal.sym(Step.Step(), J.list.next(max, W.cat(J.list.frame(p), s)), J.Got{p, s}, model) : {Replay.list_observation(A, total, Replay.model_go(~A, ~step, 1n+n, max, _, acc)) == observed(~A, ~step, base, P.add_record(p, rest), acc) : Replay.Observation<A>}
      %add_observed(~A, ~step, base, p, rest, acc) : {Replay.list_observation(A, total, J.list.replay(~A, ~step, n, max, s, a)) == _ : Replay.Observation<A>}
      go(~A, ~step, ~frame_next, t, r, flag(t, r), n, max, total, Nat.add(base, w), a, good, {==}, hrest, after_total(base, w, kk, total, known, e), count_remainder(n, rest, p, reduced))
