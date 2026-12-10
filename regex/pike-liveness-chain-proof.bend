import Base
import ./regex.bend as R
import ./pike-liveness-proof.bend as Live
import ./pike-replay-proof.bend as Replay
import ./closure-coverage-proof.bend as C

def masks(s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>) -> List<&2, R.Trie<Unit>>:
  match s:
    case SNil{}:
      [Live.mask(Live.Stage{xs, prev, None{}, R.TTip{}, code})]
    case SCon{+c, t}:
      +next = masks(t, xs, Some{c}, code)
      Live.mask(Live.Stage{xs, prev, Some{c}, Replay.head(next), code}) <> next

def prev(e: Live.Stage) -> Maybe<&2, Char>:
  Live.Stage{_, p, _, _, _} = e
  p

def cur(e: Live.Stage) -> Maybe<&2, Char>:
  Live.Stage{_, _, c, _, _} = e
  c

def next(e: Live.Stage) -> R.Trie<Unit>:
  Live.Stage{_, _, _, after, _} = e
  after

def stage(e: Live.Stage) -> Replay.At(C.instructions(Live.context(Live.location(e))), prev(e), cur(e), Live.mask(e), next(e)):
  Live.Stage{+xs, +prior, +c, +after, +code} = e
  +here : Live.Stage = Live.Stage{xs, prior, c, after, code}
  (Live.stable(here), Live.safe(here))

def cert(s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>) ->
    Replay.Chain(s, xs, prev, Replay.head(masks(s, xs, prev, code)), Replay.rest(masks(s, xs, prev, code))):
  match s:
    case SNil{}:
      stage(Live.Stage{xs, prev, None{}, R.TTip{}, code})
    case SCon{+c, +t}:
      +next = masks(t, xs, Some{c}, code)
      (stage(Live.Stage{xs, prev, Some{c}, Replay.head(next), code}), cert(t, xs, Some{c}, code))
