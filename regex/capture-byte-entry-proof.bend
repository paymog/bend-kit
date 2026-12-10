import Base
import ./regex.bend as R
import ./capture-dfa-replay-proof.bend as Replay
import ./capture-dfa-skip-proof.bend as Capture
import ./capture-dfa-advance-proof.bend as Answer
import ./dfa-byte-resume-proof.bend as Resume
import ./capture-code-proof.bend as Code
import ./capture-loop-compiled-proof.bend as Compile
import ./byte-pike-run-proof.bend as Input
import ./dfa-byte-advance-proof.bend as Cursor
import ./dfa-byte-loop-proof.bend as Loop
import ./dfa-byte-skip-proof.bend as Place
import ./dfa-byte-start-proof.bend as Start
import ./dfa-byte-idle-round-proof.bend as Shift
import ./dfa-plain-trace-proof.bend as Plain
import ./dfa-search-proof.bend as Search
import ./dfa-lead-proof.bend as Lead
import ./capture-proof.bend as Cap
import ../encoding/encoding.bend as Encoding
import ../encoding/utf8-spec.bend as Utf8
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def context(plain: Bool, +prog: R.Trie<R.Inst>, tags: {plain == True{} : Bool} -> Search.TagsWith(2n, prog)) ->
    Search.ContextTags(Bool.not(plain), prog):
  match plain:
    case True{}:
      tags({==})
    case False{}:
      Unit{}

def tags(+src: Input.Source, re: R.Regex, +pos: Place.Place, made: Plain.PlainTags(re)) ->
    Capture.Tags(Shift.scan.env(Replay.from.env(src, re, pos))):
  R.Regex{prog, _, _, _, _, _, _, plain, _, _, _, _, _} = re
  context(plain, prog, made)

def position(+src: Input.Source, re: R.Regex, +pos: Place.Place, +pat: String,
    eq: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    at: Input.At(Input.source.whole(src), Resume.text(pos), Resume.scalar(pos), Place.index(pos)),
    valid: Utf8.scalars(Resume.text(pos))) -> Cursor.PlaceOK(src, Replay.from.env(src, re, pos), pos):
  R.Regex{+prog, +fuel, +slots, +start, +lead, +bits, +asc, +plain, +must, +rev, +need, +needb, +gate} = re
  Place.Place{+s, +q, +i, +k} = pos
  +r = {R.Regex{prog, fuel, slots, start, lead, bits, asc, plain, must, rev, need, needb, gate} : R.Regex}
  +wb = Bool.not(plain)
  safe : Lead.Compiled(Some{r}, s, k, wb) = (%eq : Lead.Compiled(_, s, k, wb); Lead.compile(pat, s, k, wb))
  (at, (valid, Start.compiled.guard(lead, asc, s, k, prog, fuel, wb, safe)))

# The physical start needs no separately assumed lead or assertion safety.
def from(+src: Input.Source, +re: R.Regex, +pos: Place.Place, +origin: Loop.Restart, +pat: String,
    +init: List<&2, Maybe<&2, U32>>, +lim31: Nat, +lim32: Nat,
    limit: {lim31 == L.pow2(31n) : Nat}, top: {lim32 == L.pow2(32n) : Nat},
    +size: N.lt(Compile.cfuel(re), lim31), +code: Code.Code(re), +bounds: Input.Bound(src),
    +eq: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, +valid: Utf8.scalars(Input.source.whole(src)),
    aligned: Input.At(Input.source.whole(src), Resume.text(pos), Resume.scalar(pos), Place.index(pos)), here: Utf8.scalars(Resume.text(pos)),
    at: Loop.StartAt(origin, src, Shift.scan.env(Replay.from.env(src, re, pos)), pos)) ->
    {Replay.from.actual(src, re, pos, init) == Replay.from.want(src, re, pos, origin, init) : Bytes.Bytes & Answer.Answer()}:
  Replay.from(src, re, pos, origin, pat, init, lim31, lim32, top, bounds,
    tags(src, re, pos, (%eq : Plain.CompiledTags(_); Plain.compile.tags(pat))), at,
    position(src, re, pos, pat, eq, aligned, here), (limit, (size, (code, (eq, (valid, bounds))))))

def encoded.actual(+src: Input.Source, re: R.Regex, +pos: Place.Place, +init: List<&2, Maybe<&2, U32>>) -> Bytes.Bytes & Answer.Answer():
  R.Regex{prog, fuel, slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  +whole = Input.source.whole(src)
  R.exec.bytes.from(Encoding.utf8.encode(whole), Place.index(pos), plain, prog, fuel,
    Cap.offsets(whole, init), start, asc, lead, False{}, slots)

def encoded.agrees(src: Input.Source, re: R.Regex, +pos: Place.Place, +init: List<&2, Maybe<&2, U32>>,
    bounds: Input.Bound(src)) -> {encoded.actual(src, re, pos, init) == Replay.from.actual(src, re, pos, init) : Bytes.Bytes & Answer.Answer()}:
  Input.Source{+whole, +len, _} = src
  R.Regex{prog, fuel, slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  (_, (_, (_, (_, packed)))) = bounds
  Equal.cong(Bytes.Bytes, Bytes.Bytes & Answer.Answer(),
    b => R.exec.bytes.from(b, Place.index(pos), plain, prog, fuel, Cap.offsets(whole, init), start, asc, lead, False{}, slots),
    Encoding.utf8.encode(whole), Bytes.Bytes{len, Place.buffer(src)}, packed)

def encoded(+src: Input.Source, +re: R.Regex, +pos: Place.Place, +origin: Loop.Restart, +pat: String,
    +init: List<&2, Maybe<&2, U32>>, +lim31: Nat, +lim32: Nat, top: {lim32 == L.pow2(32n) : Nat},
    ready: Replay.Ready(src, re, pat, lim31),
    aligned: Input.At(Input.source.whole(src), Resume.text(pos), Resume.scalar(pos), Place.index(pos)), here: Utf8.scalars(Resume.text(pos)),
    at: Loop.StartAt(origin, src, Shift.scan.env(Replay.from.env(src, re, pos)), pos)) ->
    {encoded.actual(src, re, pos, init) == Replay.from.want(src, re, pos, origin, init) : Bytes.Bytes & Answer.Answer()}:
  (limit, (size, (code, (eq, (valid, +bounds))))) = ready
  Equal.trans(Bytes.Bytes & Answer.Answer(), encoded.actual(src, re, pos, init), Replay.from.actual(src, re, pos, init),
    Replay.from.want(src, re, pos, origin, init), encoded.agrees(src, re, pos, init, bounds),
    from(src, re, pos, origin, pat, init, lim31, lim32, limit, top, size, code, bounds, eq, valid, aligned, here, at))

def begin(+src: Input.Source, +re: R.Regex, +pat: String, +init: List<&2, Maybe<&2, U32>>, +lim31: Nat, +lim32: Nat,
    top: {lim32 == L.pow2(32n) : Nat}, +valid: Utf8.scalars(Input.source.whole(src)), ready: Replay.Ready(src, re, pat, lim31)) ->
    {encoded.actual(src, re, Place.Place{Input.source.whole(src), 0, 0, 0}, init) ==
      Replay.from.want(src, re, Place.Place{Input.source.whole(src), 0, 0, 0}, Loop.Begin{}, init) : Bytes.Bytes & Answer.Answer()}:
  encoded(src, re, Place.Place{Input.source.whole(src), 0, 0, 0}, Loop.Begin{}, pat, init, lim31, lim32, top, ready,
    (SNil{}, ({==}, ({==}, {==}))), valid, {==})

def empty.slots(n: Nat) -> List<&2, Maybe<&2, U32>>:
  List.replicate(Maybe<&2, U32>, n, None{})

def empty.offsets(n: Nat, +s: String) ->
    {Cap.offsets(s, empty.slots(n)) == empty.slots(n) : List<&2, Maybe<&2, U32>>}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      Equal.cong(List<&2, Maybe<&2, U32>>, List<&2, Maybe<&2, U32>>, xs => None{} <> xs,
        Cap.offsets(s, empty.slots(k)), empty.slots(k), empty.offsets(k, s))

def initial(re: R.Regex) -> List<&2, Maybe<&2, U32>>:
  R.Regex{_, _, slots, _, _, _, _, _, _, _, _, _, _} = re
  empty.slots(slots)

def run.actual(+src: Input.Source, re: R.Regex) -> Bytes.Bytes & Answer.Answer():
  R.Regex{prog, fuel, +slots, start, lead, _, asc, plain, _, _, _, _, _} = re
  R.exec.bytes.run(Encoding.utf8.encode(Input.source.whole(src)), plain, prog, fuel,
    empty.slots(slots), start, asc, lead, False{}, slots)

def run.agrees(+src: Input.Source, re: R.Regex) ->
    {run.actual(src, re) == encoded.actual(src, re, Place.Place{Input.source.whole(src), 0, 0, 0}, initial(re)) : Bytes.Bytes & Answer.Answer()}:
  R.Regex{+prog, +fuel, +slots, +start, +lead, _, +asc, +plain, _, _, _, _, _} = re
  +s = Input.source.whole(src)
  Equal.cong(List<&2, Maybe<&2, U32>>, Bytes.Bytes & Answer.Answer(),
    init => R.exec.bytes.run(Encoding.utf8.encode(s), plain, prog, fuel, init, start, asc, lead, False{}, slots),
    empty.slots(slots), Cap.offsets(s, empty.slots(slots)),
    Equal.sym(List<&2, Maybe<&2, U32>>, Cap.offsets(s, empty.slots(slots)), empty.slots(slots), empty.offsets(slots, s)))

def run.want(+src: Input.Source, +re: R.Regex) -> Bytes.Bytes & Answer.Answer():
  Replay.from.want(src, re, Place.Place{Input.source.whole(src), 0, 0, 0}, Loop.Begin{}, initial(re))

# Before literal routing, the real byte entry preserves the entire scalar
# Pike capture result with its offsets mapped to the original UTF-8 buffer.
def run(+src: Input.Source, +re: R.Regex, +pat: String, +lim31: Nat, +lim32: Nat,
    top: {lim32 == L.pow2(32n) : Nat}, valid: Utf8.scalars(Input.source.whole(src)), ready: Replay.Ready(src, re, pat, lim31)) ->
    {run.actual(src, re) == run.want(src, re) : Bytes.Bytes & Answer.Answer()}:
  +pos = {Place.Place{Input.source.whole(src), 0, 0, 0} : Place.Place}
  +init = initial(re)
  Equal.trans(Bytes.Bytes & Answer.Answer(), run.actual(src, re), encoded.actual(src, re, pos, init), run.want(src, re),
    run.agrees(src, re), begin(src, re, pat, init, lim31, lim32, top, valid, ready))
