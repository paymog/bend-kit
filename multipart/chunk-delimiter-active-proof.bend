import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-slice-shift-proof.bend as Shift
import ./packed-suffix-extend-proof.bend as Suffix
import ./encode-frame-proof.bend as Enc
import ./chunk-parts-proof.bend as Parts
import ./chunk-prefix-proof.bend as Prefix
import ./chunk-sim-proof.bend as Sim
import ./chunk-active-proof.bend as Active
import ./chunk-budget-proof.bend as Limits
import ./step-rank-proof.bend as Rank
import ./delimiter-extend-proof.bend as Delim
import ./delimiter-action-proof.bend as Action
import ./delimiter-rank-proof.bend as Cut
import ./after-ready-proof.bend as Ready
import ./hit-span-proof.bend as Span
import ./chunk-advance-proof.bend as Adv
import ./packed-split-proof.bend as Split
import ./decode-all-proof.bend as Lead

type Emission is Data:
  DelimiterItems{pre: Bool, action: Action.Action, prefix: Bytes.View}

def output(e: Emission) -> List<&1, Mp.Item>:
  DelimiterItems{before, action, prefix} = e
  Prefix.items(before, action, prefix)

def how(close: Bool) -> Action.Action:
  Bool.pick(Action.Action, close, Action.ConsumeDelimiter{}, Action.ConsumeByte{})

def stage(+before: Bool, close: Bool) -> Mp.Stage:
  Bool.pick(Mp.Stage, close, Mp.After{}, Delim.prefix_case(before))

def model(before: Bool, close: Bool, +v: Bytes.View, +i: U32, +w: U32) ->
    {Action.model(before, how(close), v, i, w, Nil{}) == Mp.More{stage(before, close), Bytes.wire(Slice.drop(v, Action.consumed(how(close), i, w))),
      Prefix.items(before, how(close), Slice.slice(v, 0, Action.out_piece(how(close), i)))} : Mp.Step}:
  match before close:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def mode(close: Bool) -> {Delim.choose(close) == Action.code(how(close)) : U32}:
  match close:
    case True{}: {==}
    case False{}: {==}

def credit_zero(before: Bool) -> {Rank.credit(Delim.prefix_case(before)) == 0n : Nat}:
  match before:
    case True{}: {==}
    case False{}: {==}

def before_ready(before: Bool, +v: Bytes.View) -> Active.Ready(Delim.prefix_case(before), v):
  match before:
    case True{}: Unit{}
    case False{}: Unit{}

def ready(close: Bool, +before: Bool, +v: Bytes.View, +i: U32, +w: U32, +bound: Nat,
    cv: Bytes.Canonical(v), vf: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)), two: N.lt(2n, bound),
    decided: {Suffix.kind(v, i, w) == Delim.choose(close) : U32}) -> Active.Ready(stage(before, close), Slice.drop(v, Action.consumed(how(close), i, w))):
  match close:
    case True{}: Ready.reached(v, i, w, bound, cv, vf, wide, two, decided)
    case False{}: before_ready(before, Slice.drop(v, U32.add(i, 1)))

def offset(close: Bool, +v: Bytes.View, +i: U32, +w: U32, spans: Span.Fits(v, i, w)) -> N.le(U32.to_nat(Action.consumed(how(close), i, w)), Bytes.count(v)):
  match close spans:
    case True{} Tuple{span, Tuple{fit, Tuple{one, more}}}: more
    case False{} Tuple{span, Tuple{fit, Tuple{one, more}}}: one

def pay(close: Bool, +before: Bool, +v: Bytes.View, +i: U32, +w: U32, +bound: Nat, vf: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    credit: N.lt(2n, U32.to_nat(w)), spans: Span.Fits(v, i, w)) ->
    N.lt(Rank.credit(stage(before, close)), Nat.add(Rank.credit(Delim.prefix_case(before)), U32.to_nat(Action.consumed(how(close), i, w)))):
  match close spans:
    case True{} Tuple{span, rest}:
      %Equal.sym(Nat, Rank.credit(Delim.prefix_case(before)), 0n, credit_zero(before)) : N.lt(2n, Nat.add(_, U32.to_nat(U32.add(i, w))))
      Cut.paid(v, i, w, bound, vf, wide, span, 2n, credit)
    case False{} Tuple{span, rest}:
      %Equal.sym(Nat, Rank.credit(Delim.prefix_case(before)), 0n, credit_zero(before)) : N.lt(_, Nat.add(_, U32.to_nat(U32.add(i, 1))))
      +k = U32.to_nat(i)
      +h = N.le_trans(1n, 2n, U32.to_nat(w), {==}, N.le_of_lt(2n, U32.to_nat(w), credit))
      Cut.paid(v, i, 1, bound, vf, wide, N.le_trans(Nat.add(k, 1n), Nat.add(k, U32.to_nat(w)), Bytes.count(v), N.add_le_add_left(1n, U32.to_nat(w), k, h), span), 0n, {==})

def payload_le(close: Bool, +v: Bytes.View, +i: U32, +w: U32, +bound: Nat, vf: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    spans: Span.Fits(v, i, w)) -> N.le(U32.to_nat(Action.out_piece(how(close), i)), U32.to_nat(Action.consumed(how(close), i, w))):
  match close spans:
    case True{} Tuple{span, rest}:
      +k = U32.to_nat(i)
      +p = U32.to_nat(w)
      %Equal.sym(Nat, U32.to_nat(U32.add(i, w)), Nat.add(k, p), Span.add(i, w, Bytes.count(v), bound, wide, vf, span)) : N.le(k, _)
      N.le_add_right(k, p)
    case False{} _: N.le_refl(U32.to_nat(U32.add(i, 1)))

def expanded(+before: Bool, +close: Bool, +v: Bytes.View, +x: Bytes.View, +i: U32, +cfg: Sim.Config, +f: Nat, +g: Nat, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x), +vf: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    +fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), +clean: Parts.Clean(ps),
    +fl: N.le(Rank.rank(Delim.prefix_case(before), v), f), +gl: N.le(Rank.rank(Delim.prefix_case(before), Bytes.append(v, x)), g),
    +inside: N.le(U32.to_nat(Action.consumed(how(close), i, Sim.word_width(cfg))), Bytes.count(v)),
    +p_inside: N.le(U32.to_nat(Action.out_piece(how(close), i)), Bytes.count(v)), body_room: Bytes.room(Parts.size(ps), Sim.width_of_bound(cfg)),
    cost: N.lt(Rank.credit(stage(before, close)), Nat.add(Rank.credit(Delim.prefix_case(before)), U32.to_nat(Action.consumed(how(close), i, Sim.word_width(cfg))))),
    mark: Active.Ready(stage(before, close), Slice.drop(v, Action.consumed(how(close), i, Sim.word_width(cfg)))),
    h: {Mp.step(Delim.prefix_case(before), Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Action.model(before, how(close), v, i, Sim.word_width(cfg), Nil{}) : Mp.Step},
    stable: Adv.Stable(cfg, Delim.prefix_case(before), v, x), rec: Active.Recur(cfg, f, g, x),
    moved: (Parts.Clean(Prefix.added(before, ps, Slice.slice(Bytes.append(v, x), 0, Action.out_piece(how(close), i)))) &
      Parts.WithPending(Prefix.added(before, ps, Slice.slice(Bytes.append(v, x), 0, Action.out_piece(how(close), i))),
        Slice.drop(Bytes.append(v, x), Action.consumed(how(close), i, Sim.word_width(cfg))), Sim.width_of_bound(cfg)))) ->
    Sim.Goal(cfg, 1n+f, 1n+g, Delim.prefix_case(before), v, x, ps):
  (fresh, fit) = moved
  +d = Sim.delimiter(cfg)
  +w = Sim.word_width(cfg)
  +bound = Sim.width_of_bound(cfg)
  +act = how(close)
  +st = Delim.prefix_case(before)
  +next = stage(before, close)
  +k = Action.consumed(act, i, w)
  +j = Action.out_piece(act, i)
  +p = Slice.slice(v, 0, j)
  +big = Bytes.append(v, x)
  +large = Prefix.added(before, ps, Slice.slice(big, 0, j))
  +small = Prefix.added(before, ps, p)
  +long = Slice.slice(big, 0, j)
  +cp = Parts.slice_clean(v, j, Shift.front(v, j, bound, cv, vf, wide))
  +fp = Bytes.room_le(Bytes.count(p), Bytes.count(v), bound, Slice.size_le(v, 0, j), vf)
  folded = Prefix.normalized(before, act, ps, p, bound, cp, clean, fp, body_room, wide)
  +same = Split.prefix_stable(v, x, j, bound, cv, cx, wide, room, p_inside)
  Active.reduced(~Emission, ~output, DelimiterItems{before, act, p}, cfg, f, g, st, next, v, x, k, ps, large, cv, cx, vf,
    wide, Bytes.facts(v, x, bound, cv, cx, room, wide), fuel, fl, gl, inside, cost, mark, fresh, fit, stable,
    Equal.trans(Mp.Step, Mp.step(st, d, w, Bytes.wire(v), Nil{}), Action.model(before, act, v, i, w, Nil{}),
      Mp.More{next, Bytes.wire(Slice.drop(v, k)), Prefix.items(before, act, p)}, h, model(before, close, v, i, w)),
    Equal.trans(List<&1, Mp.Part>, Mp.collect(List.reverse(&1, Mp.Item, Prefix.items(before, act, p)), Enc.parts(ps)), Enc.parts(small), Enc.parts(large),
      folded, Prefix.same_added(before, ps, p, long, Equal.sym(B.Bytes, Bytes.wire(long), Bytes.wire(p), same))), rec)

def progress(+before: Bool, +close: Bool, +v: Bytes.View, +x: Bytes.View, +i: U32, +cfg: Sim.Config, +f: Nat, +g: Nat, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x), +vf: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    +fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), +clean: Parts.Clean(ps),
    +fl: N.le(Rank.rank(Delim.prefix_case(before), v), f), +gl: N.le(Rank.rank(Delim.prefix_case(before), Bytes.append(v, x)), g),
    +two: N.lt(2n, Sim.width_of_bound(cfg)), +credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))),
    nf: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)),
    +hit: {B.find(Bytes.wire(v), Sim.delimiter(cfg)) == (Bytes.wire(v), Some{i}) : B.Bytes & Maybe<&2, U32>},
    +test: {Suffix.kind(v, i, Sim.word_width(cfg)) == Delim.choose(close) : U32},
    +span: N.le(Nat.add(U32.to_nat(i), U32.to_nat(Sim.word_width(cfg))), Bytes.count(v)), +pos: N.le(U32.to_nat(i), Bytes.count(v)),
    +one: N.le(U32.to_nat(U32.add(i, 1)), Bytes.count(v)), +delim: N.le(U32.to_nat(U32.add(i, Sim.word_width(cfg))), Bytes.count(v)),
    +big_clean: Bytes.Canonical(Bytes.append(v, x)), +longer: N.le(Bytes.count(v), Bytes.count(Bytes.append(v, x))),
    +fit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)), rec: Active.Recur(cfg, f, g, x)) ->
    Sim.Goal(cfg, 1n+f, 1n+g, Delim.prefix_case(before), v, x, ps):
  +w = Sim.word_width(cfg)
  +d = Sim.delimiter(cfg)
  +bound = Sim.width_of_bound(cfg)
  +k = Action.consumed(how(close), i, w)
  +j = Action.out_piece(how(close), i)
  +big = Bytes.append(v, x)
  +inside = offset(close, v, i, w, (span, (pos, (one, delim))))
  +used = payload_le(close, v, i, w, bound, vf, wide, (span, (pos, (one, delim))))
  +p_inside = N.le_trans(U32.to_nat(j), U32.to_nat(k), Bytes.count(v), used, inside)
  expanded(before, close, v, x, i, cfg, f, g, ps, cv, cx, vf, wide, room, fuel, clean, fl, gl, inside, p_inside,
    Parts.nested_room(Parts.size(ps), Bytes.count(big), bound, fit),
    pay(close, before, v, i, w, bound, vf, wide, credit, (span, (pos, (one, delim)))),
    ready(close, before, v, i, w, bound, cv, vf, wide, two, test),
    Action.branch(before, how(close), v, i, d, w, Nil{}, bound, cv, vf, wide, pos, hit,
      Equal.trans(U32, Suffix.kind(v, i, w), Delim.choose(close), Action.code(how(close)), test, mode(close))),
    Delim.found(before, close, v, x, d, i, w, Nil{}, bound, cv, cx, wide, room, nf, hit, pos, one, delim, test), rec,
    Prefix.moved(before, ps, big, j, k, bound, big_clean, clean, wide, fit, N.le_trans(U32.to_nat(k), Bytes.count(v), Bytes.count(big), inside, longer), used))
