import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./packed-suffix-extend-proof.bend as Suffix
import ./parser-step-proof.bend as Step
import ./delimiter-extend-proof.bend as Delim
import ./delimiter-rank-proof.bend as Cut
import ./delimiter-shift-proof.bend as Paired
import ./pause-frame-proof.bend as Pause
import ./suffix-ready-proof.bend as Ready

type Action is Data:
  ConsumeDelimiter{}
  ConsumeByte{}
  RetainCandidate{}

def code(action: Action) -> U32:
  match action:
    case ConsumeDelimiter{}: 0
    case ConsumeByte{}: 1
    case RetainCandidate{}: 2

def out_piece(action: Action, +i: U32) -> U32:
  match action:
    case ConsumeDelimiter{}: i
    case ConsumeByte{}: U32.add(i, 1)
    case RetainCandidate{}: i

def consumed(action: Action, +i: U32, +w: U32) -> U32:
  match action:
    case ConsumeDelimiter{}: U32.add(i, w)
    case ConsumeByte{}: U32.add(i, 1)
    case RetainCandidate{}: i

def record(before: Bool, action: Action, +stage: Mp.Stage, buf: B.Bytes, body: B.Bytes, empty: Bool, items: List<&1, Mp.Item>) -> Mp.Step:
  match before action:
    case True{} ConsumeDelimiter{}: Mp.More{Mp.After{}, buf, items}
    case True{} ConsumeByte{}: Mp.More{stage, buf, items}
    case True{} RetainCandidate{}: Mp.Pause{stage, buf, items}
    case False{} ConsumeDelimiter{}: Mp.More{Mp.After{}, buf, Con{Mp.Tail{}, Mp.emit(empty, body, items)}}
    case False{} ConsumeByte{}: Mp.More{stage, buf, Con{Mp.Body{body}, items}}
    case False{} RetainCandidate{}: Mp.Pause{stage, buf, Mp.emit(empty, body, items)}

def model(+before: Bool, +action: Action, +v: Bytes.View, +i: U32, +w: U32, items: List<&1, Mp.Item>) -> Mp.Step:
  +p = Slice.slice(v, 0, out_piece(action, i))
  record(before, action, Delim.prefix_case(before), Bytes.wire(Slice.drop(v, consumed(action, i, w))), Bytes.wire(p), U32.is_eq(Slice.width_of(p), 0), items)

def known(before: Bool, action: Action, +v: Bytes.View, +i: U32, +w: U32, -out: List<&1, Mp.Item>, inside: N.le(U32.to_nat(i), Bytes.count(v))) ->
    {Delim.kind_case(before, (Bytes.wire(v), code(action)), i, w, out) == model(before, action, v, i, w, out) : Mp.Step}:
  match before action:
    case True{} ConsumeDelimiter{}: Cut.pre_cut(True{}, v, i, w, out)
    case True{} ConsumeByte{}: Cut.pre_cut(False{}, v, i, w, out)
    case True{} RetainCandidate{}: Pause.held(True{}, v, i, w, out, inside)
    case False{} ConsumeByte{}: Cut.content_data(v, i, w, out)
    case False{} RetainCandidate{}: Pause.held(False{}, v, i, w, out, inside)
    case False{} ConsumeDelimiter{}:
      +p = Slice.slice(v, 0, i)
      -rhs = Delim.kind_case(False{}, (Bytes.wire(v), 0), i, w, out)
      %Equal.sym(U32, Slice.width_of(p), i, Pause.prefix_count(v, i, inside)) :
        {rhs == record(False{}, ConsumeDelimiter{}, Mp.Content{}, Bytes.wire(Slice.drop(v, U32.add(i, w))), Bytes.wire(p), U32.is_eq(_, 0), out) : Mp.Step}
      Cut.content_open(v, i, w, out)

def branch(+before: Bool, +action: Action, +v: Bytes.View, +i: U32, +d: String, +w: U32, -out: List<&1, Mp.Item>, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)), inside: N.le(U32.to_nat(i), Bytes.count(v)),
    hit: {B.find(Bytes.wire(v), d) == (Bytes.wire(v), Some{i}) : B.Bytes & Maybe<&2, U32>}, kind_eq: {Suffix.kind(v, i, w) == code(action) : U32}) ->
    {Mp.step(Delim.prefix_case(before), d, w, Bytes.wire(v), out) == model(before, action, v, i, w, out) : Mp.Step}:
  +k = Suffix.kind(v, i, w)
  %Equal.sym(Mp.Step, Mp.step(Delim.prefix_case(before), d, w, Bytes.wire(v), out), Delim.kind_case(before, (Bytes.wire(v), k), i, w, out),
    Delim.local_kind(before, v, d, w, i, k, out, hit, Step.suffix(v, i, w, bound, valid, room, wide))) : {_ == model(before, action, v, i, w, out) : Mp.Step}
  %Equal.sym(U32, k, code(action), kind_eq) : {Delim.kind_case(before, (Bytes.wire(v), _), i, w, out) == model(before, action, v, i, w, out) : Mp.Step}
  known(before, action, v, i, w, out, inside)

def framing(action: Action, +v: Bytes.View, +p: U32, +i: U32, +w: U32, facts: Paired.HitCuts(v, p, i, w)) ->
    {B.append(Bytes.wire(Slice.slice(v, 0, p)), Bytes.wire(Slice.slice(Slice.drop(v, p), 0, out_piece(action, i)))) ==
      Bytes.wire(Slice.slice(v, 0, out_piece(action, U32.add(p, i)))) : B.Bytes} &
    {Bytes.wire(Slice.drop(v, consumed(action, U32.add(p, i), w))) == Bytes.wire(Slice.drop(Slice.drop(v, p), consumed(action, i, w))) : B.Bytes}:
  match action facts:
    case ConsumeDelimiter{} Tuple{tag, Tuple{Tuple{body, pending}, Tuple{through, after}}}: (body, after)
    case ConsumeByte{} Tuple{tag, Tuple{before, Tuple{through, after}}}: through
    case RetainCandidate{} Tuple{tag, Tuple{before, Tuple{through, after}}}: before

type KnownAction<-k: U32> is Type:
  Known{+a: Action, eq: {k == code(a) : U32}}

def choose(+k: U32, h: Ready.SuffixKind<k>) -> KnownAction<k>:
  match h:
    case Ready.DelimiterKind{e}: Known{ConsumeDelimiter{}, e}
    case Ready.DataKind{e}: Known{ConsumeByte{}, e}
    case Ready.PendingKind{e}: Known{RetainCandidate{}, e}
