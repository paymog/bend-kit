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
import ./chunk-list-proof.bend as Chunks
import ./chunk-parts-proof.bend as Parts
import ./chunk-prefix-proof.bend as Prefix
import ./chunk-pause-proof.bend as Pause
import ./chunk-hit-proof.bend as Hit
import ./chunk-hit-span-proof.bend as Bounds
import ./chunk-sim-proof.bend as Sim
import ./chunk-delimiter-active-proof.bend as Decisive
import ./delimiter-extend-proof.bend as Delim
import ./delimiter-action-proof.bend as Act
import ./step-rank-proof.bend as Rank
import ./shifted-suffix-proof.bend as Shifted
import ./suffix-ready-proof.bend as Ready
import ./drop-size-proof.bend as Size
import ./hit-span-proof.bend as Span
import ./parser-step-proof.bend as Step

def Goal(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +p: U32, +ps: List<&2, Enc.Part>) -> Type:
  {Sim.parse(cfg, 1n+f, Delim.prefix_case(before), Slice.drop(v, p), Prefix.added(before, ps, Slice.slice(v, 0, p))) ==
    Sim.parse(cfg, 1n+g, Delim.prefix_case(before), v, ps) : Chunks.State()}

def paused(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +p: U32, +i: U32, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), cr: Bytes.Canonical(Slice.drop(v, p)), +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)),
    +clean: Parts.Clean(ps), tail_clean: Parts.Clean(Prefix.added(before, ps, Slice.slice(v, 0, p))), +fit: Parts.WithPending(ps, v, Sim.width_of_bound(cfg)),
    tail_fit: Parts.WithPending(Prefix.added(before, ps, Slice.slice(v, 0, p)), Slice.drop(v, p), Sim.width_of_bound(cfg)),
    inside: N.le(U32.to_nat(U32.add(p, i)), Bytes.count(v)), +offset: {U32.to_nat(U32.add(p, i)) == Nat.add(U32.to_nat(p), U32.to_nat(i)) : Nat},
    short: {Mp.step(Delim.prefix_case(before), Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(Slice.drop(v, p)), Nil{}) ==
      Act.model(before, Act.RetainCandidate{}, Slice.drop(v, p), i, Sim.word_width(cfg), Nil{}) : Mp.Step},
    full: {Mp.step(Delim.prefix_case(before), Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) ==
      Act.model(before, Act.RetainCandidate{}, v, U32.add(p, i), Sim.word_width(cfg), Nil{}) : Mp.Step}) -> Goal(cfg, f, g, before, v, p, ps):
  +r = Slice.drop(v, p)
  +j = U32.add(p, i)
  +q = Prefix.added(before, ps, Slice.slice(v, 0, p))
  +bound = Sim.width_of_bound(cfg)
  +room = Parts.head_room(Parts.size(ps), Bytes.count(v), bound, fit)
  +rs = Slice.drop(r, i)
  +vs = Slice.drop(v, j)
  Pause.both_pause(cfg, f, g, Delim.prefix_case(before), r, v, rs, vs, q, ps, Prefix.added(before, q, Slice.slice(r, 0, i)), Prefix.added(before, ps, Slice.slice(v, 0, j)),
    Hit.paused(cfg, f, before, r, i, q, cr, wide, tail_clean, tail_fit, short), Hit.paused(cfg, g, before, v, j, ps, cv, wide, clean, fit, full),
    Equal.sym(B.Bytes, Bytes.wire(vs), Bytes.wire(rs), Shift.tail(v, p, i, j, bound, cv, room, wide, offset)),
    Prefix.cut(before, ps, v, p, i, j, bound, cv, clean, fit, wide, inside, offset))

def decisive(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +close: Bool, +v: Bytes.View, +p: U32, +i: U32, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cr: Bytes.Canonical(Slice.drop(v, p)), +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)),
    +clean: Parts.Clean(ps), tail_clean: Parts.Clean(Prefix.added(before, ps, Slice.slice(v, 0, p))), +fit: Parts.WithPending(ps, v, Sim.width_of_bound(cfg)),
    +tail_fit: Parts.WithPending(Prefix.added(before, ps, Slice.slice(v, 0, p)), Slice.drop(v, p), Sim.width_of_bound(cfg)),
    hf: N.le(Rank.rank(Delim.prefix_case(before), Slice.drop(v, p)), f), hg: N.le(Rank.rank(Delim.prefix_case(before), v), g),
    +credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), small: Bounds.Bounds<Slice.drop(v, p), i, Sim.word_width(cfg)>,
    +large: Bounds.Bounds<v, U32.add(p, i), Sim.word_width(cfg)>,
    body: {U32.to_nat(Act.out_piece(Decisive.how(close), U32.add(p, i))) == Nat.add(U32.to_nat(p), U32.to_nat(Act.out_piece(Decisive.how(close), i))) : Nat},
    rest: {U32.to_nat(Act.consumed(Decisive.how(close), U32.add(p, i), Sim.word_width(cfg))) == Nat.add(U32.to_nat(p), U32.to_nat(Act.consumed(Decisive.how(close), i, Sim.word_width(cfg)))) : Nat},
    short: {Mp.step(Delim.prefix_case(before), Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(Slice.drop(v, p)), Nil{}) ==
      Act.model(before, Decisive.how(close), Slice.drop(v, p), i, Sim.word_width(cfg), Nil{}) : Mp.Step},
    full: {Mp.step(Delim.prefix_case(before), Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) ==
      Act.model(before, Decisive.how(close), v, U32.add(p, i), Sim.word_width(cfg), Nil{}) : Mp.Step}) -> Goal(cfg, f, g, before, v, p, ps):
  +bound = Sim.width_of_bound(cfg)
  +w = Sim.word_width(cfg)
  +a = Decisive.how(close)
  +st = Delim.prefix_case(before)
  +next = Decisive.stage(before, close)
  +r = Slice.drop(v, p)
  +j = U32.add(p, i)
  +ys = Prefix.added(before, ps, Slice.slice(v, 0, p))
  +vr = Parts.head_room(Parts.size(ps), Bytes.count(v), bound, fit)
  +rr = Parts.head_room(Parts.size(ys), Bytes.count(r), bound, tail_fit)
  +s = Act.consumed(a, i, w)
  +t = Act.consumed(a, j, w)
  +prev = Act.out_piece(a, i)
  +total = Act.out_piece(a, j)
  +p_inside = N.le_trans(U32.to_nat(total), U32.to_nat(t), Bytes.count(v), Decisive.payload_le(close, v, j, w, bound, vr, wide, Bounds.fits(v, j, w, large)),
    Decisive.offset(close, v, j, w, Bounds.fits(v, j, w, large)))
  Hit.decisive(cfg, f, g, before, close, v, r, i, j, ps, ys, cv, cr, wide, clean, tail_clean, fit, tail_fit,
    N.lt_of_lt_of_le(Rank.rank(next, Slice.drop(r, s)), Rank.rank(st, r), f, Bounds.paid(before, close, r, i, w, bound, cr, rr, wide, credit, small), hf),
    N.lt_of_lt_of_le(Rank.rank(next, Slice.drop(v, t)), Rank.rank(st, v), g, Bounds.paid(before, close, v, j, w, bound, cv, vr, wide, credit, large), hg), short, full,
    Equal.sym(B.Bytes, Bytes.wire(Slice.drop(v, t)), Bytes.wire(Slice.drop(r, s)), Shift.tail(v, p, s, t, bound, cv, vr, wide, rest)),
    Prefix.cut(before, ps, v, p, prev, total, bound, cv, clean, fit, wide, p_inside, body))

def action(a: Act.Action, +cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +p: U32, +i: U32, +ps: List<&2, Enc.Part>,
    cv: Bytes.Canonical(v), cr: Bytes.Canonical(Slice.drop(v, p)), +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), room: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)),
    clean: Parts.Clean(ps), tail_clean: Parts.Clean(Prefix.added(before, ps, Slice.slice(v, 0, p))), fit: Parts.WithPending(ps, v, Sim.width_of_bound(cfg)),
    tail_fit: Parts.WithPending(Prefix.added(before, ps, Slice.slice(v, 0, p)), Slice.drop(v, p), Sim.width_of_bound(cfg)),
    hf: N.le(Rank.rank(Delim.prefix_case(before), Slice.drop(v, p)), f), hg: N.le(Rank.rank(Delim.prefix_case(before), v), g),
    credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), positive: N.le(1n, U32.to_nat(Sim.word_width(cfg))),
    +small: Bounds.Bounds<Slice.drop(v, p), i, Sim.word_width(cfg)>, +large: Bounds.Bounds<v, U32.add(p, i), Sim.word_width(cfg)>,
    +offset: {U32.to_nat(U32.add(p, i)) == Nat.add(U32.to_nat(p), U32.to_nat(i)) : Nat},
    dw: {U32.to_nat(U32.add(U32.add(p, i), Sim.word_width(cfg))) == Nat.add(U32.to_nat(p), U32.to_nat(U32.add(i, Sim.word_width(cfg)))) : Nat},
    short: {Mp.step(Delim.prefix_case(before), Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(Slice.drop(v, p)), Nil{}) ==
      Act.model(before, a, Slice.drop(v, p), i, Sim.word_width(cfg), Nil{}) : Mp.Step},
    full: {Mp.step(Delim.prefix_case(before), Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) ==
      Act.model(before, a, v, U32.add(p, i), Sim.word_width(cfg), Nil{}) : Mp.Step}) -> Goal(cfg, f, g, before, v, p, ps):
  match a:
    case Act.ConsumeDelimiter{}:
      decisive(cfg, f, g, before, True{}, v, p, i, ps, cv, cr, wide, clean, tail_clean, fit, tail_fit, hf, hg, credit, small, large, offset, dw, short, full)
    case Act.ConsumeByte{}:
      +one = Bounds.byte_pos(v, p, i, Sim.word_width(cfg), Sim.width_of_bound(cfg), room, wide, positive, offset, small, large)
      decisive(cfg, f, g, before, False{}, v, p, i, ps, cv, cr, wide, clean, tail_clean, fit, tail_fit, hf, hg, credit, small, large, one, one, short, full)
    case Act.RetainCandidate{}:
      paused(cfg, f, g, before, v, p, i, ps, cv, cr, wide, clean, tail_clean, fit, tail_fit, Bounds.pos(v, U32.add(p, i), Sim.word_width(cfg), large), offset, short, full)

def choose(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +p: U32, +i: U32, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cr: Bytes.Canonical(Slice.drop(v, p)), +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +room: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)),
    clean: Parts.Clean(ps), tail_clean: Parts.Clean(Prefix.added(before, ps, Slice.slice(v, 0, p))), fit: Parts.WithPending(ps, v, Sim.width_of_bound(cfg)),
    tail_fit: Parts.WithPending(Prefix.added(before, ps, Slice.slice(v, 0, p)), Slice.drop(v, p), Sim.width_of_bound(cfg)),
    hf: N.le(Rank.rank(Delim.prefix_case(before), Slice.drop(v, p)), f), hg: N.le(Rank.rank(Delim.prefix_case(before), v), g),
    credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), positive: N.le(1n, U32.to_nat(Sim.word_width(cfg))),
    +small: Bounds.Bounds<Slice.drop(v, p), i, Sim.word_width(cfg)>, +large: Bounds.Bounds<v, U32.add(p, i), Sim.word_width(cfg)>,
    +offset: {U32.to_nat(U32.add(p, i)) == Nat.add(U32.to_nat(p), U32.to_nat(i)) : Nat},
    +dw: {U32.to_nat(U32.add(U32.add(p, i), Sim.word_width(cfg))) == Nat.add(U32.to_nat(p), U32.to_nat(U32.add(i, Sim.word_width(cfg)))) : Nat},
    short: {B.find(Bytes.wire(Slice.drop(v, p)), Sim.delimiter(cfg)) == (Bytes.wire(Slice.drop(v, p)), Some{i}) : B.Bytes & Maybe<&2, U32>},
    full: {B.find(Bytes.wire(v), Sim.delimiter(cfg)) == (Bytes.wire(v), Some{U32.add(p, i)}) : B.Bytes & Maybe<&2, U32>},
    known: Act.KnownAction<Suffix.kind(Slice.drop(v, p), i, Sim.word_width(cfg))>) -> Goal(cfg, f, g, before, v, p, ps):
  Act.Known{+a, +eq} = known
  +w = Sim.word_width(cfg)
  +d = Sim.delimiter(cfg)
  +bound = Sim.width_of_bound(cfg)
  +r = Slice.drop(v, p)
  +j = U32.add(p, i)
  +fr = Size.room(v, p, bound, room)
  +pos = Bounds.pos(v, j, w, large)
  short_step = Act.branch(before, a, r, i, d, w, Nil{}, bound, cr, fr, wide, Bounds.pos(r, i, w, small), short, eq)
  full_step = Act.branch(before, a, v, j, d, w, Nil{}, bound, cv, room, wide, pos, full,
    Equal.trans(U32, Suffix.kind(v, j, w), Suffix.kind(r, i, w), Act.code(a), Shifted.kind(v, p, i, w, bound, cv, room, wide, cr, dw), eq))
  action(a, cfg, f, g, before, v, p, i, ps, cv, cr, wide, room, clean, tail_clean, fit, tail_fit, hf, hg, credit, positive, small, large, offset, dw, short_step, full_step)

def spans(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +p: U32, +i: U32, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cr: Bytes.Canonical(Slice.drop(v, p)), +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +room: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)),
    clean: Parts.Clean(ps), tail_clean: Parts.Clean(Prefix.added(before, ps, Slice.slice(v, 0, p))), fit: Parts.WithPending(ps, v, Sim.width_of_bound(cfg)),
    tail_fit: Parts.WithPending(Prefix.added(before, ps, Slice.slice(v, 0, p)), Slice.drop(v, p), Sim.width_of_bound(cfg)),
    hf: N.le(Rank.rank(Delim.prefix_case(before), Slice.drop(v, p)), f), hg: N.le(Rank.rank(Delim.prefix_case(before), v), g),
    credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), positive: N.le(1n, U32.to_nat(Sim.word_width(cfg))),
    +small: Bounds.Bounds<Slice.drop(v, p), i, Sim.word_width(cfg)>, +large: Bounds.Bounds<v, U32.add(p, i), Sim.word_width(cfg)>,
    +offset: {U32.to_nat(U32.add(p, i)) == Nat.add(U32.to_nat(p), U32.to_nat(i)) : Nat},
    short: {B.find(Bytes.wire(Slice.drop(v, p)), Sim.delimiter(cfg)) == (Bytes.wire(Slice.drop(v, p)), Some{i}) : B.Bytes & Maybe<&2, U32>},
    full: {B.find(Bytes.wire(v), Sim.delimiter(cfg)) == (Bytes.wire(v), Some{U32.add(p, i)}) : B.Bytes & Maybe<&2, U32>}) -> Goal(cfg, f, g, before, v, p, ps):
  +w = Sim.word_width(cfg)
  +r = Slice.drop(v, p)
  +text = Step.text_of(r, U32.add(i, w), 64)
  choose(cfg, f, g, before, v, p, i, ps, cv, cr, wide, room, clean, tail_clean, fit, tail_fit, hf, hg, credit, positive, small, large, offset,
    Shifted.add_pos(v, p, i, w, Sim.width_of_bound(cfg), room, wide, Bounds.span(r, i, w, small), Bounds.span(v, U32.add(p, i), w, large), offset),
    short, full, Act.choose(Suffix.kind(r, i, w), Ready.window_kind(text)))

def found(+cfg: Sim.Config, +f: Nat, +g: Nat, +before: Bool, +v: Bytes.View, +p: U32, +i: U32, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cr: Bytes.Canonical(Slice.drop(v, p)), +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +room: Bytes.room(Bytes.count(v), Sim.width_of_bound(cfg)),
    clean: Parts.Clean(ps), tail_clean: Parts.Clean(Prefix.added(before, ps, Slice.slice(v, 0, p))), fit: Parts.WithPending(ps, v, Sim.width_of_bound(cfg)),
    tail_fit: Parts.WithPending(Prefix.added(before, ps, Slice.slice(v, 0, p)), Slice.drop(v, p), Sim.width_of_bound(cfg)),
    hf: N.le(Rank.rank(Delim.prefix_case(before), Slice.drop(v, p)), f), hg: N.le(Rank.rank(Delim.prefix_case(before), v), g),
    credit: N.lt(2n, U32.to_nat(Sim.word_width(cfg))), +positive: N.le(1n, U32.to_nat(Sim.word_width(cfg))),
    +needle: N.lt(String.length(Sim.delimiter(cfg)), Sim.width_of_bound(cfg)), +width: {U32.to_nat(Sim.word_width(cfg)) == String.length(Sim.delimiter(cfg)) : Nat},
    offset: {U32.to_nat(U32.add(p, i)) == Nat.add(U32.to_nat(p), U32.to_nat(i)) : Nat},
    +short: {B.find(Bytes.wire(Slice.drop(v, p)), Sim.delimiter(cfg)) == (Bytes.wire(Slice.drop(v, p)), Some{i}) : B.Bytes & Maybe<&2, U32>},
    +full: {B.find(Bytes.wire(v), Sim.delimiter(cfg)) == (Bytes.wire(v), Some{U32.add(p, i)}) : B.Bytes & Maybe<&2, U32>}) -> Goal(cfg, f, g, before, v, p, ps):
  +bound = Sim.width_of_bound(cfg)
  +w = Sim.word_width(cfg)
  +d = Sim.delimiter(cfg)
  +r = Slice.drop(v, p)
  +j = U32.add(p, i)
  spans(cfg, f, g, before, v, p, i, ps, cv, cr, wide, room, clean, tail_clean, fit, tail_fit, hf, hg, credit, positive,
    Bounds.bounds(r, i, w, Span.facts(r, d, i, w, bound, cr, Size.room(v, p, bound, room), wide, needle, width, positive, short)),
    Bounds.bounds(v, j, w, Span.facts(v, d, j, w, bound, cv, room, wide, needle, width, positive, full)),
    offset, short, full)
