import Base
import ./regex.bend as R
import ./pike-liveness-chain-proof.bend as Chain
import ./pike-replay-proof.bend as Replay
import ./closure-coverage-proof.bend as C
import ./closure-budget-proof.bend as Budget
import bend-mathlib@0.8.0.0/nat.bend as N

def live(+s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>) -> Bool:
  Budget.marked(Replay.head(Chain.masks(s, xs, prev, code)), 0)

def Dead(k: Nat, s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>) -> Data:
  match k s:
    case 0n _:
      Unit
    case 1n+_ SNil{}:
      {live(SNil{}, xs, prev, code) == False{} : Bool}
    case 1n+f SCon{+c, +t}:
      +Sigma<{live(SCon{c, t}, xs, prev, code) == False{} : Bool}, _ => Dead(f, t, xs, Some{c}, code)>

type First<-s: String, -xs: List<&2, R.Inst>, -prev: Maybe<&2, Char>, -code: C.Bounded<xs>> is Data:
  Absent{none: Dead(1n+String.length(s), s, xs, prev, code)}
  Found{pre: String, suffix: String, split: {s == pre ++ suffix : String}, earlier: Dead(String.length(pre), s, xs, prev, code),
    root: {live(suffix, xs, Replay.last(pre, prev), code) == True{} : Bool}}

def advance(+t: String, +c: Char, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>,
    off: {live(SCon{c, t}, xs, prev, code) == False{} : Bool}, later: First<t, xs, Some{c}, code>) -> First<SCon{c, t}, xs, prev, code>:
  match later:
    case Absent{none}:
      Absent{(off, none)}
    case Found{pre, suffix, split, earlier, at}:
      Found{SCon{c, pre}, suffix, Equal.cong(String, String, ss => SCon{c, ss}, t, pre ++ suffix, split), (off, earlier), at}

def terminal(flag: Bool, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>, eq: {live(SNil{}, xs, prev, code) == flag : Bool}) ->
    First<SNil{}, xs, prev, code>:
  match flag:
    case False{}:
      Absent{eq}
    case True{}:
      Found{SNil{}, SNil{}, {==}, Unit{}, eq}

def select(flag: Bool, +t: String, +c: Char, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>,
    eq: {live(SCon{c, t}, xs, prev, code) == flag : Bool}, rest: Unit -> First<t, xs, Some{c}, code>) -> First<SCon{c, t}, xs, prev, code>:
  match flag:
    case True{}:
      Found{SNil{}, SCon{c, t}, {==}, Unit{}, eq}
    case False{}:
      advance(t, c, xs, prev, code, eq, rest(Unit{}))

def first(s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>) -> First<s, xs, prev, code>:
  match s:
    case SNil{}:
      terminal(live(SNil{}, xs, prev, code), xs, prev, code, {==})
    case SCon{+c, +t}:
      select(live(SCon{c, t}, xs, prev, code), t, c, xs, prev, code, {==}, _ => first(t, xs, Some{c}, code))

def shorten(k: Nat, n: Nat, +s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>,
    fits: N.le(k, n), dead: Dead(n, s, xs, prev, code)) -> Dead(k, s, xs, prev, code):
  match k n s:
    case 0n _ _:
      Unit{}
    case 1n+ +f 0n +s:
      Empty.absurd(Dead(1n+f, s, xs, prev, code), Budget.impossible(Equal.sym(Bool, False{}, True{}, fits)))
    case 1n+_ 1n+_ SNil{}:
      dead
    case 1n+f 1n+g SCon{+c, +t}:
      (off, later) = dead
      (off, shorten(f, g, t, xs, Some{c}, code, N.le_of_succ_le_succ(f, g, fits), later))

def discard(pre: String, +s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>,
    dead: Dead(String.length(pre), pre ++ s, xs, prev, code)) ->
    Replay.Discarded(pre, Replay.head(Chain.masks(pre ++ s, xs, prev, code)), Replay.rest(Chain.masks(pre ++ s, xs, prev, code))):
  match pre:
    case SNil{}:
      Unit{}
    case SCon{+c, +t}:
      (off, rest) = dead
      (off, discard(t, s, xs, Some{c}, code, rest))
