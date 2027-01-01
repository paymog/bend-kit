import Base
import ./regex.bend as R
import ./pike-first-root-proof.bend as Root
import ./pike-liveness-chain-proof.bend as Chain
import ./pike-liveness-accept-proof.bend as Accept
import ./pike-replay-proof.bend as Replay
import ./pike-closure-project-proof.bend as Project
import ./pike-closure-mask-run-proof.bend as Run
import ./pike-ast-compiled-proof.bend as Compile
import ./pike-compiled-entry-proof.bend as Entry
import ./pike-ast-invert-proof.bend as Invert
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./pike-path-decode-proof.bend as Decode
import ./pike-source-proof.bend as Origin
import ./ast-match-model.bend as Ast
import ./dfa-plain-trace-proof.bend as Plain
import ./dfa-search-proof.bend as Search
import ./closure-coverage-proof.bend as C
import ./emit-target-proof.bend as Target
import ./emit-width-proof.bend as W
import ./trie-from-proof.bend as Trie
import ../bytes/append-proof.bend as Pack
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def code(+n: R.Node, +limit: Nat, +cap: Invert.Capacity<limit>, +fit: N.le(W.length(Plain.insts(n)), limit)) -> C.Bounded<Plain.insts(n)>:
  +size = W.length(Plain.insts(n))
  C.Bounded{N.le_trans(size, limit, U32.to_nat(4294967295), fit, Invert.bound(limit, cap)),
    Target.built.bounded(n, N.lt_of_le_of_lt(size, limit, L.pow2(32n), fit, Trie.room(limit, Invert.bound(limit, cap))))}

def zero(+n: R.Node) -> Target.At(W.length(Plain.insts(n)), 0):
  +k = W.length(Entry.body(n))
  N.lt_succ_of_le(0n, k, N.zero_le(k))

def prior(pre: String, +before: Maybe<&2, Char>) -> {Replay.last(pre, before) == Ast.prior(pre, before) : Maybe<&2, Char>}:
  match pre:
    case SNil{}:
      {==}
    case SCon{c, t}:
      prior(t, Some{c})

def placed(+text: String, +pre: String, +tail: String, +pos: U32, +before: Maybe<&2, Char>, split: {text == pre ++ tail : String}) ->
    P.Root(Origin.Source{text, pos, before}, P.At{Pack.advance(String.length(pre), pos), Replay.last(pre, before), tail}):
  (pre, (split, ({==}, prior(pre, before))))

def match.path(+n: R.Node, +at: P.At, +init: List<&2, Maybe<&2, U32>>, +limit: Nat,
    +cap: Invert.Capacity<limit>, +fit: N.le(W.length(Plain.insts(n)), limit),
    witness: Accept.Accepted(Entry.prog(n), F.Point{at, 0, init})) -> +Sigma<F.Point, dst => Compile.Match(n, F.Point{at, 0, init}, dst)>:
  (+dst, (ms, (+mark, trace))) = witness
  +z = N.lt_of_lt_of_le(0n, W.length(Plain.insts(n)), limit, zero(n), fit)
  (dst, Compile.opened(n, at, init, dst, limit, cap, fit, z, mark,
    Entry.enter(n, at, init, dst, ms, limit, Invert.bound(limit, cap), fit, z, mark, trace)))

def derives(+n: R.Node, +s: String, +pos: U32, +prev: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>, +limit: Nat,
    +cap: Invert.Capacity<limit>, +fit: N.le(W.length(Plain.insts(n)), limit), bounded: C.Bounded<Plain.insts(n)>,
    live: {Root.live(s, Plain.insts(n), prev, bounded) == True{} : Bool}) ->
    +Sigma<F.Point, dst => Compile.Match(n, F.Point{P.At{pos, prev, s}, 0, init}, dst)>:
  match.path(n, P.At{pos, prev, s}, init, limit, cap, fit,
    Accept.witness(s, Plain.insts(n), pos, prev, 0, init, bounded, zero(n), live))

def restart(+pre: String, +tail: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>,
    +code: C.Bounded<xs>, zero: Target.At(W.length(xs), 0), dead: Root.Dead(String.length(pre), pre ++ tail, xs, prev, code)) ->
    {Replay.rooted(pre ++ tail, xs, pos, prev, init) == Replay.rooted(tail, xs, Pack.advance(String.length(pre), pos), Replay.last(pre, prev), init) : Replay.Answer()}:
  +m = Chain.masks(pre ++ tail, xs, prev, code)
  Replay.restart(pre, tail, xs, pos, prev, init, Replay.head(m), Replay.rest(m), code, zero,
    Chain.cert(pre ++ tail, xs, prev, code), Root.discard(pre, tail, xs, prev, code, dead))

def last.dead(s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +code: C.Bounded<xs>, dead: Root.Dead(1n+String.length(s), s, xs, prev, code)) ->
    {Root.live(SNil{}, xs, Replay.last(s, prev), code) == False{} : Bool}:
  match s:
    case SNil{}:
      dead
    case SCon{+c, t}:
      (_, tail) = dead
      last.dead(t, xs, Some{c}, code, tail)

def none.end(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>,
    +code: C.Bounded<xs>, +zero: Target.At(W.length(xs), 0), off: {Root.live(SNil{}, xs, prev, code) == False{} : Bool}) ->
    {Replay.rooted(SNil{}, xs, pos, prev, init) == None{} : Replay.Answer()}:
  +prog = Run.prog(xs)
  +fuel = Project.fuel(xs)
  +m = Chain.masks(SNil{}, xs, prev, code)
  +n = W.length(xs)
  %Search.close.empty(fuel, prog, pos, prev, None{}) :
    {Replay.rooted(SNil{}, xs, pos, prev, init) == R.run.end(R.scan(_, prog, None{}, False{}, R.Sc{Nil{}, None{}, False{}})) : Replay.Answer()}
  Replay.agrees(SNil{}, xs, pos, prev, Replay.head(m), Replay.rest(m), Replay.root(init), Nil{}, init, None{}, None{}, code, zero,
    Chain.cert(SNil{}, xs, prev, code), ((zero, Unit{}), N.succ_le_succ(0n, n, N.zero_le(n))), (Unit{}, N.zero_le(1n+n)), {==},
    Run.no.thread(Replay.head(m), 0, init, Nil{}, off))

def rejects(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>,
    +code: C.Bounded<xs>, +zero: Target.At(W.length(xs), 0), +all: Root.Dead(1n+String.length(s), s, xs, prev, code)) ->
    {Replay.rooted(s, xs, pos, prev, init) == None{} : Replay.Answer()}:
  +q = Pack.advance(String.length(s), pos)
  +p = Replay.last(s, prev)
  +n = String.length(s)
  +dead : Root.Dead(n, s ++ SNil{}, xs, prev, code) = (
    %Equal.sym(String, s ++ SNil{}, s, Pack.append_nil(s)) : Root.Dead(n, _, xs, prev, code)
    Root.shorten(n, 1n+n, s, xs, prev, code, N.le_succ(n), all))
  %Pack.append_nil(s) : {Replay.rooted(_, xs, pos, prev, init) == None{} : Replay.Answer()}
  Equal.trans(Replay.Answer(), Replay.rooted(s ++ SNil{}, xs, pos, prev, init), Replay.rooted(SNil{}, xs, q, p, init), None{},
    restart(s, SNil{}, xs, pos, prev, init, code, zero, dead), none.end(xs, q, p, init, code, zero, last.dead(s, xs, prev, code, all)))
