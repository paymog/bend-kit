import Base
import ./pure.bend as J
import ./wire-model.bend as W
import ./wire-proof.bend as Wire
import ./wire-step-proof.bend as Step
import ./wire-prefix-model.bend as P
import ./wire-prefix-cut-proof.bend as Cut
import ./wire-prefix-replay-proof.bend as Seq
import ./wire-replay-proof.bend as Replay
import ./wire-written-proof.bend as Written
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def is_prefix(+cut: Nat, +written: P.Octets(), +raw: P.Octets()) -> Type:
  N.le(cut, W.len(written)) & {W.take(written, cut) == raw : P.Octets()}

def raw_prefix(+cut: Nat, -written: P.Octets(), -raw: P.Octets(), -model: P.Octets(), e: {written == model : P.Octets()}, h: is_prefix(cut, written, raw)) -> is_prefix(cut, model, raw):
  %e : is_prefix(cut, _, raw)
  h

def at_cut(~A: Type, ~step: A -> P.Octets() -> A,
    ~frame_next: @+max:U32 -> @+p:P.Octets() -> @+t:P.Octets() -> N.le(W.len(p), U32.to_nat(max)) -> {J.list.next(max, W.cat(J.list.frame(p), t)) == J.Got{p, t} : Step.Step()},
    +rs: P.Records(), +n: Nat, +max: U32, +cut: Nat, -raw: P.Octets(), -acc: A, valid: Seq.Fits(max, rs),
    prefix: is_prefix(cut, P.raw(rs), raw), enough: N.le(Cut.count(P.expected(rs, cut)), n)) ->
    {Replay.list_observation(A, cut, J.list.replay(~A, ~step, n, max, W.lift(n, raw), acc)) == Seq.observed(~A, ~step, 0n, P.expected(rs, cut), acc) : Replay.Observation<A>}:
  (whole, part) = prefix
  %part : {Replay.list_observation(A, cut, J.list.replay(~A, ~step, n, max, W.lift(n, _), acc)) == Seq.observed(~A, ~step, 0n, P.expected(rs, cut), acc) : Replay.Observation<A>}
  Seq.go(~A, ~step, ~frame_next, rs, cut, Seq.flag(rs, cut), n, max, cut, 0n, acc, valid, {==}, whole, {==}, enough)

def bytes_at_cut(~A: Type, ~step: A -> P.Octets() -> A,
    ~frame_next: @+max:U32 -> @+p:P.Octets() -> @+t:P.Octets() -> N.le(W.len(p), U32.to_nat(max)) -> {J.list.next(max, W.cat(J.list.frame(p), t)) == J.Got{p, t} : Step.Step()},
    +max: U32, +len: U32, -buf: Array<U32>, +rs: P.Records(), -acc: A, valid: Seq.Fits(max, rs),
    prefix: is_prefix(U32.to_nat(len), P.raw(rs), Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf}))),
    enough: N.le(Cut.count(P.expected(rs, U32.to_nat(len))), J.fuel(len)), agrees: Replay.agrees(~A, ~step, max, len, buf, acc)) ->
    {Replay.bytes_observation(A, J.replay.bytes(~A, ~Replay.byte_step(~A, ~step), max, Bytes.Bytes{len, buf}, acc)) ==
     Seq.observed(~A, ~step, 0n, P.expected(rs, U32.to_nat(len)), acc) : Replay.Observation<A>}:
  +n = J.fuel(len)
  +cut = U32.to_nat(len)
  -raw = Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf}))
  %Equal.sym(Replay.Observation<A>, Replay.bytes_observation(A, J.replay.bytes(~A, ~Replay.byte_step(~A, ~step), max, Bytes.Bytes{len, buf}, acc)),
    Replay.list_observation(A, cut, J.list.replay(~A, ~step, n, max, W.lift(n, raw), acc)), agrees) :
    {_ == Seq.observed(~A, ~step, 0n, P.expected(rs, cut), acc) : Replay.Observation<A>}
  at_cut(~A, ~step, ~frame_next, rs, n, max, cut, raw, acc, valid, prefix, enough)

def model_cut(~A: Type, ~step: A -> P.Octets() -> A,
    ~frame_next: @+max:U32 -> @+p:P.Octets() -> @+t:P.Octets() -> N.le(W.len(p), U32.to_nat(max)) -> {J.list.next(max, W.cat(J.list.frame(p), t)) == J.Got{p, t} : Step.Step()},
    +max: U32, +len: U32, -buf: Array<U32>, +xs: P.Records(), -acc: A, +limit: Nat,
    hc: {Local.canonical(Local.Bytes{len, buf}) == True{} : Bool}, +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)),
    fit: Seq.Fits(max, xs), given: is_prefix(U32.to_nat(len), P.raw(xs), Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf}))), snap: Tree.Snapshot(U32, buf)) ->
    {Replay.bytes_observation(A, J.replay.bytes(~A, ~Replay.byte_step(~A, ~step), max, Bytes.Bytes{len, buf}, acc)) ==
     Seq.observed(~A, ~step, 0n, P.expected(xs, U32.to_nat(len)), acc) : Replay.Observation<A>}:
  +cut = U32.to_nat(len)
  bytes_at_cut(~A, ~step, ~frame_next, max, len, buf, xs, acc, fit, given,
    Cut.fuel(len, Cut.count(P.expected(xs, cut)), limit, hn, hu, Cut.coverage(xs, cut)),
    Replay.snapshot(~A, ~step, max, len, buf, acc, hc, limit, hn, hu, snap))

def refines(~A: Type, ~step: A -> P.Octets() -> A, +max: U32, +len: U32, -buf: Array<U32>, -rs: List<&1, Bytes.Bytes>, -acc: A) -> Type:
  {Replay.bytes_observation(A, J.replay.bytes(~A, ~Replay.byte_step(~A, ~step), max, Bytes.Bytes{len, buf}, acc)) ==
   Seq.observed(~A, ~step, 0n, P.expected(P.payloads(rs), U32.to_nat(len)), acc) : Replay.Observation<A>}

def prefix_tree(~A: Type, ~step: A -> P.Octets() -> A,
    ~frame_next: @+max:U32 -> @+p:P.Octets() -> @+t:P.Octets() -> N.le(W.len(p), U32.to_nat(max)) -> {J.list.next(max, W.cat(J.list.frame(p), t)) == J.Got{p, t} : Step.Step()},
    +max: U32, +len: U32, -buf: Array<U32>, +ts: Written.Trees(), -acc: A, +limit: Nat,
    hc: {Local.canonical(Local.Bytes{len, buf}) == True{} : Bool}, +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)),
    valid: P.valid(Written.reify(ts), limit), fit: Seq.Fits(max, P.payloads(Written.reify(ts))),
    given: is_prefix(U32.to_nat(len), P.written(Written.reify(ts)), Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf}))),
    snap: Tree.Snapshot(U32, buf)) ->
    refines(~A, ~step, max, len, buf, Written.reify(ts), acc):
  -rs = Written.reify(ts)
  +xs = P.payloads(Written.reify(ts))
  +cut = U32.to_nat(len)
  -raw = Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf}))
  model_cut(~A, ~step, ~frame_next, max, len, buf, xs, acc, limit, hc, hn, hu, fit,
    raw_prefix(cut, P.written(rs), raw, P.raw(xs), Written.tree(ts, limit, hu, valid), given), snap)

def prefix(~A: Type, ~step: A -> P.Octets() -> A,
    ~frame_next: @+max:U32 -> @+p:P.Octets() -> @+t:P.Octets() -> N.le(W.len(p), U32.to_nat(max)) -> {J.list.next(max, W.cat(J.list.frame(p), t)) == J.Got{p, t} : Step.Step()},
    +max: U32, +len: U32, -buf: Array<U32>, -rs: List<&1, Bytes.Bytes>, -acc: A, +limit: Nat,
    hc: {Local.canonical(Local.Bytes{len, buf}) == True{} : Bool}, hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n)),
    valid: P.valid(rs, limit), fit: Seq.Fits(max, P.payloads(rs)),
    given: is_prefix(U32.to_nat(len), P.written(rs), Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf}))),
    snap: Tree.Snapshot(U32, buf), records: Written.ListSnap(rs)) ->
    refines(~A, ~step, max, len, buf, rs, acc):
  match records:
    case Tuple{+ts, Tuple{+e, _}}:
      -xs = Written.reify(ts)
      +back = Equal.sym(List<&1, Bytes.Bytes>, xs, rs, e)
      vc : P.valid(xs, limit) = (%back : P.valid(_, limit); valid)
      fc : Seq.Fits(max, P.payloads(xs)) = (%back : Seq.Fits(max, P.payloads(_)); fit)
      pc : is_prefix(U32.to_nat(len), P.written(xs), Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf}))) =
        (%back : is_prefix(U32.to_nat(len), P.written(_), Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf}))); given)
      %e : refines(~A, ~step, max, len, buf, _, acc)
      prefix_tree(~A, ~step, ~frame_next, max, len, buf, ts, acc, limit, hc, hn, hu, vc, fc, pc, snap)

def whole_prefix(+cut: Nat, +wire: P.Octets(), -raw: P.Octets(), size: {W.len(wire) == cut : Nat}, same: {wire == raw : P.Octets()}) ->
    is_prefix(cut, wire, raw):
  %size : is_prefix(_, wire, raw)
  (N.le_refl(W.len(wire)), Equal.trans(P.Octets(), W.take(wire, W.len(wire)), wire, raw, Cut.take_all(wire), same))

def full_expected(+rs: P.Records(), +cut: Nat, size: {W.len(P.raw(rs)) == cut : Nat}) ->
    {P.expected(rs, cut) == P.Prefix{rs, J.Clean{}, cut} : P.Prefix}:
  %size : {P.expected(rs, _) == P.Prefix{rs, J.Clean{}, _} : P.Prefix}
  Cut.full(rs)

def full_result(~A: Type, ~step: A -> P.Octets() -> A, +rs: P.Records(), +cut: Nat, -acc: A, -obs: Replay.Observation<A>,
    size: {W.len(P.raw(rs)) == cut : Nat}, exact: {obs == Seq.observed(~A, ~step, 0n, P.expected(rs, cut), acc) : Replay.Observation<A>}) ->
    {obs == Replay.At{List.foldl(~&2, ~P.Octets(), ~A, ~step, rs, acc), J.Clean{}, cut} : Replay.Observation<A>}:
  %full_expected(rs, cut, size) : {obs == Seq.observed(~A, ~step, 0n, _, acc) : Replay.Observation<A>}
  exact

def roundtrips(~A: Type, ~step: A -> P.Octets() -> A, +max: U32, +len: U32, -buf: Array<U32>, -rs: List<&1, Bytes.Bytes>, -acc: A) -> Type:
  {Replay.bytes_observation(A, J.replay.bytes(~A, ~Replay.byte_step(~A, ~step), max, Bytes.Bytes{len, buf}, acc)) ==
   Replay.At{List.foldl(~&2, ~P.Octets(), ~A, ~step, P.payloads(rs), acc), J.Clean{}, U32.to_nat(len)} : Replay.Observation<A>}

def roundtrip_tree(~A: Type, ~step: A -> P.Octets() -> A,
    ~frame_next: @+max:U32 -> @+p:P.Octets() -> @+t:P.Octets() -> N.le(W.len(p), U32.to_nat(max)) -> {J.list.next(max, W.cat(J.list.frame(p), t)) == J.Got{p, t} : Step.Step()},
    +max: U32, +len: U32, -buf: Array<U32>, +ts: Written.Trees(), -acc: A, +limit: Nat,
    hc: {Local.canonical(Local.Bytes{len, buf}) == True{} : Bool}, hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)),
    valid: P.valid(Written.reify(ts), limit), fit: Seq.Fits(max, P.payloads(Written.reify(ts))),
    +size: {W.len(P.written(Written.reify(ts))) == U32.to_nat(len) : Nat},
    same: {P.written(Written.reify(ts)) == Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf})) : P.Octets()}, snap: Tree.Snapshot(U32, buf)) ->
    roundtrips(~A, ~step, max, len, buf, Written.reify(ts), acc):
  +xs = P.payloads(Written.reify(ts))
  +wire = P.written(Written.reify(ts))
  +model = P.raw(xs)
  +cut = U32.to_nat(len)
  -raw = Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf}))
  +e = Written.tree(ts, limit, hu, valid)
  count : {W.len(model) == cut : Nat} = (%e : {W.len(_) == cut : Nat}; size)
  given = raw_prefix(cut, wire, raw, model, e, whole_prefix(cut, wire, raw, size, same))
  full_result(~A, ~step, xs, cut, acc,
    Replay.bytes_observation(A, J.replay.bytes(~A, ~Replay.byte_step(~A, ~step), max, Bytes.Bytes{len, buf}, acc)), count,
    model_cut(~A, ~step, ~frame_next, max, len, buf, xs, acc, limit, hc, hn, hu, fit, given, snap))

def roundtrip(~A: Type, ~step: A -> P.Octets() -> A,
    ~frame_next: @+max:U32 -> @+p:P.Octets() -> @+t:P.Octets() -> N.le(W.len(p), U32.to_nat(max)) -> {J.list.next(max, W.cat(J.list.frame(p), t)) == J.Got{p, t} : Step.Step()},
    +max: U32, +len: U32, -buf: Array<U32>, -rs: List<&1, Bytes.Bytes>, -acc: A, +limit: Nat,
    hc: {Local.canonical(Local.Bytes{len, buf}) == True{} : Bool}, hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n)),
    valid: P.valid(rs, limit), fit: Seq.Fits(max, P.payloads(rs)),
    size: {W.len(P.written(rs)) == U32.to_nat(len) : Nat},
    same: {P.written(rs) == Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf})) : P.Octets()}, snap: Tree.Snapshot(U32, buf), records: Written.ListSnap(rs)) ->
    roundtrips(~A, ~step, max, len, buf, rs, acc):
  match records:
    case Tuple{+ts, Tuple{+e, _}}:
      -xs = Written.reify(ts)
      +back = Equal.sym(List<&1, Bytes.Bytes>, xs, rs, e)
      vc : P.valid(xs, limit) = (%back : P.valid(_, limit); valid)
      fc : Seq.Fits(max, P.payloads(xs)) = (%back : Seq.Fits(max, P.payloads(_)); fit)
      lc : {W.len(P.written(xs)) == U32.to_nat(len) : Nat} = (%back : {W.len(P.written(_)) == U32.to_nat(len) : Nat}; size)
      sc : {P.written(xs) == Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf})) : P.Octets()} =
        (%back : {P.written(_) == Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf})) : P.Octets()}; same)
      %e : roundtrips(~A, ~step, max, len, buf, _, acc)
      roundtrip_tree(~A, ~step, ~frame_next, max, len, buf, ts, acc, limit, hc, hn, hu, vc, fc, lc, sc, snap)
