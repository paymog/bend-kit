import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/search-hit-proof.bend as Hit
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-search-extend-proof.bend as Find
import ./encode-frame-proof.bend as Enc
import ./chunk-parts-proof.bend as Parts
import ./chunk-sim-proof.bend as Sim
import ./chunk-active-proof.bend as Active
import ./chunk-budget-proof.bend as Limits
import ./chunk-end-proof.bend as End
import ./step-rank-proof.bend as Rank
import ./after-ready-proof.bend as Ready
import ./after-extend-proof.bend as After
import ./header-extend-proof.bend as Header
import ./chunk-advance-proof.bend as Adv
import ./decode-frame-step-proof.bend as Frame

def line_pos(+v: Bytes.View, +i: U32, +bound: Nat, +valid: Bytes.Canonical(v), +fit: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    nf: N.lt(2n, bound), line: {B.find(Bytes.wire(v), "\r\n") == (Bytes.wire(v), Some{i}) : B.Bytes & Maybe<&2, U32>}) -> N.le(U32.to_nat(i), Bytes.count(v)):
  +s = Bytes.observe(v)
  +k = U32.to_nat(i)
  +d : String = "\r\n"
  %Bytes.visible_length(v, bound, valid, fit, wide) : N.le(k, _)
  N.le_trans(k, Nat.add(k, 2n), String.length(s), N.le_add_right(k, 2n), Hit.seek_bound(d, s, k, Find.seek_hit(v, d, i, line, Find.seek(v, d, bound, valid, fit, wide, nf))))

def stable_line(+cfg: Sim.Config, +v: Bytes.View, +x: Bytes.View, +i: U32, +cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x),
    room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    +nodash: {B.starts_with(Bytes.wire(v), "--") == (Bytes.wire(v), False{}) : B.Bytes & Bool},
    +line: {B.find(Bytes.wire(v), "\r\n") == (Bytes.wire(v), Some{i}) : B.Bytes & Maybe<&2, U32>}) -> Adv.Stable(cfg, Mp.After{}, v, x):
  Sim.SimConfig{+d, +w, +bound, +wide, needle, +four, width, credit} = cfg
  +a = Bytes.append(v, x)
  +rest = Slice.drop(v, i)
  -old = Mp.step(Mp.After{}, d, w, Bytes.wire(v), Nil{})
  %Equal.sym(Mp.Step, old, Mp.More{Mp.Heads{}, Bytes.wire(rest), Nil{}}, Frame.after_open(v, d, w, i, Nil{}, nodash, line)) :
    {Mp.step(Mp.After{}, d, w, Bytes.wire(a), Nil{}) == Header.extend(_, Bytes.wire(x)) : Mp.Step}
  After.line(v, x, i, d, w, Nil{}, bound, cv, cx, wide, N.lt_of_le_of_lt(2n, 4n, bound, {==}, four), room, nodash, line)

def close_fit(+v: Bytes.View, +x: Bytes.View, +bound: Nat, valid: Bytes.Canonical(x), wide: N.le(bound, L.pow2(32n)),
    fit: Limits.FuelFits(Bytes.append(v, x), bound), h: Bytes.Facts(v, x)) -> Limits.FuelFits(Bytes.append(Slice.packed(""), x), bound):
  (len, (text, clean)) = h
  End.epilogue_fit(x, Bytes.append(v, x), bound, wide, valid, fit,
    (%Equal.sym(Nat, Bytes.count(Bytes.append(v, x)), Nat.add(Bytes.count(v), Bytes.count(x)), len) : N.le(Bytes.count(x), _)
      N.le_add_left(Bytes.count(x), Bytes.count(v))))

def progress(+cfg: Sim.Config, +f: Nat, +g: Nat, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    +cv: Bytes.Canonical(v), +cx: Bytes.Canonical(x), clean: Parts.Clean(ps), +room: Bytes.room(Nat.add(Bytes.count(v), Bytes.count(x)), Sim.width_of_bound(cfg)),
    +wide: N.le(Sim.width_of_bound(cfg), L.pow2(32n)), +two: N.lt(2n, Sim.width_of_bound(cfg)),
    +fuel: Limits.FuelFits(Bytes.append(v, x), Sim.width_of_bound(cfg)), limit: Parts.WithPending(ps, Bytes.append(v, x), Sim.width_of_bound(cfg)),
    fl: N.le(Rank.rank(Mp.After{}, v), f), gl: N.le(Rank.rank(Mp.After{}, Bytes.append(v, x)), g),
    marker: Ready.Boundary<v>, rec: Active.Recur(cfg, f, g, x)) -> Sim.Goal(cfg, 1n+f, 1n+g, Mp.After{}, v, x, ps):
  match marker:
    case Ready.CloseMarker{+dash, span}:
      +bound = Sim.width_of_bound(cfg)
      +d = Sim.delimiter(cfg)
      +w = Sim.word_width(cfg)
      End.after_pair(cfg, f, g, v, x, ps, Bytes.room_le(0n, Nat.add(Bytes.count(v), Bytes.count(x)), bound, N.zero_le(Nat.add(Bytes.count(v), Bytes.count(x))), room), fl, gl,
        close_fit(v, x, bound, cx, wide, fuel, Bytes.facts(v, x, bound, cv, cx, room, wide)),
        Frame.after_close(v, d, w, Nil{}, dash), After.close(v, x, d, w, Nil{}, bound, cv, cx, wide, two, room, span, dash))
    case Ready.OpenMarker{+i, +dash, +line}:
      +a = Bytes.append(v, x)
      +bound = Sim.width_of_bound(cfg)
      +vf = Parts.nested_room(Bytes.count(v), Bytes.count(x), bound, room)
      +pos = line_pos(v, i, bound, cv, vf, wide, two, line)
      Active.reduced(~Unit, ~(u => Nil{}), Unit{}, cfg, f, g, Mp.After{}, Mp.Heads{}, v, x, i, ps, ps, cv, cx, vf,
        wide, Bytes.facts(v, x, bound, cv, cx, room, wide), fuel, fl, gl, pos, {==}, Unit{}, clean,
        Limits.slim_pending(ps, Slice.drop(a, i), a, bound, Slice.size_le(a, i, 4294967295), limit),
        stable_line(cfg, v, x, i, cv, cx, room, dash, line), Frame.after_open(v, Sim.delimiter(cfg), Sim.word_width(cfg), i, Nil{}, dash, line), {==}, rec)
