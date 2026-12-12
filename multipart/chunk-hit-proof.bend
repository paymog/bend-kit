import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-slice-shift-proof.bend as Shift
import ./encode-frame-proof.bend as Enc
import ./chunk-list-proof.bend as Chunks
import ./chunk-parts-proof.bend as Parts
import ./chunk-prefix-proof.bend as Prefix
import ./chunk-pause-proof.bend as Pause
import ./chunk-shift-run-proof.bend as Run
import ./chunk-sim-proof.bend as Sim
import ./chunk-active-proof.bend as Active
import ./chunk-delimiter-active-proof.bend as Decisive
import ./step-rank-proof.bend as Rank
import ./delimiter-extend-proof.bend as Delim
import ./delimiter-action-proof.bend as Act
import ./delimiter-rank-proof.bend as Cut
import ./drop-size-proof.bend as Size

def drop_clean(+v: Bytes.View, +j: U32, +bound: Nat, cv: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n))) ->
    Bytes.Canonical(Slice.drop(v, j)):
  Cut.canonical(v, j, Slice.drop_facts(v, j, bound, cv, room, wide))

def collect(+before: Bool, +act: Act.Action, +v: Bytes.View, +j: U32, +ps: List<&2, Enc.Part>, +bound: Nat,
    cv: Bytes.Canonical(v), +room: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)), clean: Parts.Clean(ps), body: Bytes.room(Parts.size(ps), bound)) ->
    {Mp.collect(List.reverse(&1, Mp.Item, Prefix.items(before, act, Slice.slice(v, 0, j))), Enc.parts(ps)) ==
      Enc.parts(Prefix.added(before, ps, Slice.slice(v, 0, j))) : List<&1, Mp.Part>}:
  +p = Slice.slice(v, 0, j)
  Prefix.normalized(before, act, ps, p, bound, Parts.slice_clean(v, j, Shift.front(v, j, bound, cv, room, wide)), clean,
    Bytes.room_le(Bytes.count(p), Bytes.count(v), bound, Slice.size_le(v, 0, j), room), body, wide)

def reduced(+cfg: Sim.Config, +f: Nat, +before: Bool, +close: Bool, +v: Bytes.View, +i: U32, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), clean: Parts.Clean(ps), +fit: Parts.WithPending(ps, v, Sim.width_of_bound(cfg)),
    old: {Mp.step(Delim.prefix_case(before), Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) ==
      Mp.More{Decisive.stage(before, close), Bytes.wire(Slice.drop(v, Act.consumed(Decisive.how(close), i, Sim.word_width(cfg)))),
        Prefix.items(before, Decisive.how(close), Slice.slice(v, 0, Act.out_piece(Decisive.how(close), i)))} : Mp.Step}) ->
    {Sim.parse(cfg, 1n+f, Delim.prefix_case(before), v, ps) == Sim.parse(cfg, f, Decisive.stage(before, close),
      Slice.drop(v, Act.consumed(Decisive.how(close), i, Sim.word_width(cfg))), Prefix.added(before, ps, Slice.slice(v, 0, Act.out_piece(Decisive.how(close), i)))) : Chunks.State()}:
  +bound = Sim.width_of_bound(cfg)
  +w = Sim.word_width(cfg)
  +act = Decisive.how(close)
  +st = Delim.prefix_case(before)
  +next = Decisive.stage(before, close)
  +j = Act.out_piece(act, i)
  +k = Act.consumed(act, i, w)
  +p = Slice.slice(v, 0, j)
  +r = Slice.drop(v, k)
  +room = Parts.head_room(Parts.size(ps), Bytes.count(v), bound, fit)
  Sim.continuation(cfg, f, st, v, next, r, Prefix.items(before, act, p), ps, Prefix.added(before, ps, p),
    drop_clean(v, k, bound, cv, room, wide), Size.room(v, k, bound, room), old,
    collect(before, act, v, j, ps, bound, cv, room, wide, clean, Parts.nested_room(Parts.size(ps), Bytes.count(v), bound, fit)))

def decisive(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +close: Bool, +v: Bytes.View, +r: Bytes.View,
    +i: U32, +j: U32, +ps: List<&2, Enc.Part>, +qs: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cr: Bytes.Canonical(r), +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)),
    clean: Parts.Clean(ps), tail_clean: Parts.Clean(qs), +fit: Parts.WithPending(ps, v, Sim.width_of_bound(cfg)), +tail_fit: Parts.WithPending(qs, r, Sim.width_of_bound(cfg)),
    hf: N.lt(Rank.rank(Decisive.stage(before, close), Slice.drop(r, Act.consumed(Decisive.how(close), i, Sim.word_width(cfg)))), f),
    hg: N.lt(Rank.rank(Decisive.stage(before, close), Slice.drop(v, Act.consumed(Decisive.how(close), j, Sim.word_width(cfg)))), g),
    left: {Mp.step(Delim.prefix_case(before), Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(r), Nil{}) == Act.model(before, Decisive.how(close), r, i, Sim.word_width(cfg), Nil{}) : Mp.Step},
    right: {Mp.step(Delim.prefix_case(before), Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Act.model(before, Decisive.how(close), v, j, Sim.word_width(cfg), Nil{}) : Mp.Step},
    pending: {Bytes.wire(Slice.drop(r, Act.consumed(Decisive.how(close), i, Sim.word_width(cfg)))) ==
      Bytes.wire(Slice.drop(v, Act.consumed(Decisive.how(close), j, Sim.word_width(cfg)))) : B.Bytes},
    parts: {Enc.parts(Prefix.added(before, qs, Slice.slice(r, 0, Act.out_piece(Decisive.how(close), i)))) ==
      Enc.parts(Prefix.added(before, ps, Slice.slice(v, 0, Act.out_piece(Decisive.how(close), j)))) : List<&1, Mp.Part>}) ->
    {Sim.parse(cfg, 1n+f, Delim.prefix_case(before), r, qs) == Sim.parse(cfg, 1n+g, Delim.prefix_case(before), v, ps) : Chunks.State()}:
  +d = Sim.delimiter(cfg)
  +w = Sim.word_width(cfg)
  +bound = Sim.width_of_bound(cfg)
  +st = Delim.prefix_case(before)
  +next = Decisive.stage(before, close)
  +a = Decisive.how(close)
  +k = Act.consumed(a, i, w)
  +l = Act.consumed(a, j, w)
  +ra = Slice.drop(r, k)
  +rb = Slice.drop(v, l)
  +p = Slice.slice(r, 0, Act.out_piece(a, i))
  +q = Slice.slice(v, 0, Act.out_piece(a, j))
  +rr = Parts.head_room(Parts.size(qs), Bytes.count(r), bound, tail_fit)
  Run.both_more(cfg, f, g, st, next, r, v, ra, rb, qs, ps, Prefix.added(before, qs, p), Prefix.added(before, ps, q),
    drop_clean(r, k, bound, cr, rr, wide), Size.room(r, k, bound, rr), hf, hg,
    reduced(cfg, f, before, close, r, i, qs, cr, wide, tail_clean, tail_fit,
      Equal.trans(Mp.Step, Mp.step(st, d, w, Bytes.wire(r), Nil{}), Act.model(before, a, r, i, w, Nil{}), Mp.More{next, Bytes.wire(ra), Prefix.items(before, a, p)}, left, Decisive.model(before, close, r, i, w))),
    reduced(cfg, g, before, close, v, j, ps, cv, wide, clean, fit,
      Equal.trans(Mp.Step, Mp.step(st, d, w, Bytes.wire(v), Nil{}), Act.model(before, a, v, j, w, Nil{}), Mp.More{next, Bytes.wire(rb), Prefix.items(before, a, q)}, right, Decisive.model(before, close, v, j, w))),
    pending, parts)

def pause_model(before: Bool, +v: Bytes.View, +i: U32, +w: U32) ->
    {Act.model(before, Act.RetainCandidate{}, v, i, w, Nil{}) ==
      Mp.Pause{Delim.prefix_case(before), Bytes.wire(Slice.drop(v, i)), Prefix.items(before, Act.RetainCandidate{}, Slice.slice(v, 0, i))} : Mp.Step}:
  match before:
    case True{}: {==}
    case False{}: {==}

def paused(+cfg: Sim.Config, +f: Nat, +before: Bool, +v: Bytes.View, +i: U32, +ps: List<&2, Enc.Part>,
    cv: Bytes.Canonical(v), wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), clean: Parts.Clean(ps), +fit: Parts.WithPending(ps, v, Sim.width_of_bound(cfg)),
    old: {Mp.step(Delim.prefix_case(before), Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) ==
      Act.model(before, Act.RetainCandidate{}, v, i, Sim.word_width(cfg), Nil{}) : Mp.Step}) ->
    {Sim.parse(cfg, 1n+f, Delim.prefix_case(before), v, ps) ==
      Pause.state(cfg, Delim.prefix_case(before), Slice.drop(v, i), Prefix.added(before, ps, Slice.slice(v, 0, i))) : Chunks.State()}:
  +st = Delim.prefix_case(before)
  +d = Sim.delimiter(cfg)
  +w = Sim.word_width(cfg)
  +bound = Sim.width_of_bound(cfg)
  +p = Slice.slice(v, 0, i)
  +a : Act.Action = Act.RetainCandidate{}
  Pause.paused(cfg, f, st, v, Slice.drop(v, i), ps, Prefix.added(before, ps, p), Prefix.items(before, a, p),
    Equal.trans(Mp.Step, Mp.step(st, d, w, Bytes.wire(v), Nil{}), Act.model(before, a, v, i, w, Nil{}),
      Mp.Pause{st, Bytes.wire(Slice.drop(v, i)), Prefix.items(before, a, p)}, old, pause_model(before, v, i, w)),
    collect(before, a, v, i, ps, bound, cv, Parts.head_room(Parts.size(ps), Bytes.count(v), bound, fit), wide, clean,
      Parts.nested_room(Parts.size(ps), Bytes.count(v), bound, fit)))
