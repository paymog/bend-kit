import Base
import ./regex.bend as R
import ./emit-accepting-path-proof.bend as E
import ./emit-reverse-front-proof.bend as F
import ./byte-reverse-reads-proof.bend as Read
import ./byte-reverse-packed-path-proof.bend as Path
import ./byte-reverse-compile-proof.bend as Compile
import ./byte-reverse-trail-proof.bend as Trail
import ./bit-dfa-context-proof.bend as Dfa
import ./closure-coverage-proof.bend as C
import ./closure-graph-proof.bend as G
import ./closure-sound-proof.bend as Sound
import ./emit-target-proof.bend as Target
import ../bytes/append-proof.bend as Pack
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def graph(+xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>) -> G.Graph:
  C.graph(C.Context{xs, prev, Some{Chr{0}}})

type Arrival<-s: String, -xs: List<&2, R.Inst>, -prev: Maybe<&2, Char>, -seed: U32, -end: U32, -t: T.Tree<U32>, -i: U32, -bound: U32> is Data:
  ReachedEnd{empty: {s == SNil{} : String}, exact: {i == bound : U32}, reach: Sound.Reach(graph(xs, prev), [seed], end)}
  Taking{steps: Path.Steps, pc: U32, reach: Sound.Reach(graph(xs, prev), [seed], pc), trace: Path.Trace(steps, xs, t, i, pc, bound)}

def terminal(+xs: List<&2, R.Inst>, +seed: U32, +end: U32) -> Data:
  {R.trie.at(R.Inst, Dfa.program(xs), end) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}

def ascii.take(+xs: List<&2, R.Inst>, +pc: U32, +c: U32, +neg: Bool, +items: List<&2, R.Item>, +t: T.Tree<U32>, +i: U32,
    small: N.lt(U32.to_nat(pc), 32n), inst: {R.trie.at(R.Inst, Dfa.program(xs), pc) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>},
    holds: {Bool.xor(neg, R.items.has(items, c)) == True{} : Bool}, advance: Target.At(Dfa.size(xs), (pc + 1 : U32)),
    byte: {Pack.peek(t, (i - 1 : U32)) == c : U32}) -> Path.Take<xs, t, i, pc>:
  Path.Take{neg, items, small, inst,
    (%Equal.sym(U32, Pack.peek(t, (i - 1 : U32)), c, byte) : {Bool.xor(neg, R.items.has(items, _)) == True{} : Bool}; holds), advance}

def ascii.join(+xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +seed: U32, +end: U32, +t: T.Tree<U32>, +i: U32, +bound: U32, +c: U32,
    +rest: String, +pc: U32, start: Sound.Reach(graph(xs, prev), [seed], pc), pos: N.le(1n, U32.to_nat(i)),
    op: Path.Take<xs, t, i, pc>, accept: terminal(xs, seed, end),
    next: Arrival<rest, xs, Some{Chr{Pack.peek(t, (i - 1 : U32))}}, (pc + 1 : U32), end, t, (i - 1 : U32), bound>) ->
    Arrival<SCon{Chr{c}, rest}, xs, prev, seed, end, t, i, bound>:
  match next:
    case ReachedEnd{_, eq, reach}:
      +early : N.le(U32.to_nat((i - 1 : U32)), U32.to_nat(bound)) = (
        %Equal.sym(U32, (i - 1 : U32), bound, eq) : N.le(U32.to_nat(_), U32.to_nat(bound))
        N.le_refl(U32.to_nat(bound)))
      Taking{Path.Last{}, pc, start, Path.Finish{pos, op, end, reach, accept, early}}
    case Taking{+steps, dest, reach, tail}:
      Taking{Path.More{steps}, pc, start, (pos, (op, (dest, (reach, tail))))}

def ascii(+xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +seed: U32, +end: U32, +t: T.Tree<U32>, +i: U32, +bound: U32, +c: U32,
    +rest: String, pos: N.le(1n, U32.to_nat(i)), byte: {Pack.peek(t, (i - 1 : U32)) == c : U32}, accept: terminal(xs, seed, end),
    front: F.Front(SCon{Chr{c}, rest}, xs, prev, Some{Chr{0}}, seed, end),
    visit: @+seed:U32 -> Target.At(Dfa.size(xs), seed) -> E.Match(Dfa.program(xs), seed, end, rest) ->
      Arrival<rest, xs, Some{Chr{Pack.peek(t, (i - 1 : U32))}}, seed, end, t, (i - 1 : U32), bound>) ->
    Arrival<SCon{Chr{c}, rest}, xs, prev, seed, end, t, i, bound>:
  (+pc, (reach, (+neg, (+items, (small, (inst, (holds, (+advance, tail)))))))) = front
  ascii.join(xs, prev, seed, end, t, i, bound, c, rest, pc, reach, pos, ascii.take(xs, pc, c, neg, items, t, i, small, inst, holds, advance, byte),
    accept, visit((pc + 1 : U32), advance, tail))

def wide(+xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +seed: U32, +end: U32, +t: T.Tree<U32>, +i: U32, +bound: U32, +c: U32,
    +rest: String, pos: N.le(1n, U32.to_nat(i)), byte: {U32.is_lt(Pack.peek(t, (i - 1 : U32)), 128) == False{} : Bool},
    front: F.Front(SCon{Chr{c}, rest}, xs, prev, Some{Chr{0}}, seed, end)) -> Arrival<SCon{Chr{c}, rest}, xs, prev, seed, end, t, i, bound>:
  (+pc, (reach, (neg, (items, (small, (inst, _)))))) = front
  Taking{Path.Wide{}, pc, reach, (pos, (byte, Path.SetAt{neg, items, small, inst}))}

def drop.one(+f: Nat, +n: Nat, eq: {1n+f == 1n+n : Nat}) -> {f == n : Nat}:
  %N.sub_zero(f) : {_ == n : Nat}
  %N.sub_zero(n) : {Nat.sub(f, 0n) == _ : Nat}
  Equal.cong(Nat, Nat, k => Nat.sub(k, 1n), 1n+f, 1n+n, eq)

def positive(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+_:
      True{}

def nonempty(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{_, _}:
      True{}

def visit(fuel: Nat, +s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +seed: U32, +end: U32, +t: T.Tree<U32>, +i: U32, +base: U32,
    +code: C.Code(C.Context{xs, None{}, None{}}), +accept: terminal(xs, seed, end), live: Target.At(Dfa.size(xs), seed),
    measure: {fuel == String.length(s) : Nat}, read: Read.Reads<s, t, i, base>, path: E.Match(Dfa.program(xs), seed, end, s)) ->
    Arrival<s, xs, prev, seed, end, t, i, base>:
  match fuel read:
    case _ Read.End{+empty, exact}:
      ReachedEnd{empty, exact, F.first(SNil{}, xs, prev, Some{Chr{0}}, seed, end, code, live,
        (%empty : E.Match(Dfa.program(xs), seed, end, _); path))}
    case 0n Read.Ascii{+c, +rest, text, _, _, _}:
      Empty.absurd(Arrival<s, xs, prev, seed, end, t, i, base>,
        B.false_ne_true()(Equal.cong(Nat, Bool, positive, 0n, 1n+String.length(rest),
          Equal.trans(Nat, 0n, String.length(s), 1n+String.length(rest), measure,
            Equal.cong(String, Nat, String.length, s, SCon{Chr{c}, rest}, text)))))
    case 1n+ +f Read.Ascii{+c, +rest, +text, pos, byte, tail}:
      +next = drop.one(f, String.length(rest), Equal.trans(Nat, 1n+f, String.length(s), 1n+String.length(rest), measure,
        Equal.cong(String, Nat, String.length, s, SCon{Chr{c}, rest}, text)))
      %Equal.sym(String, s, SCon{Chr{c}, rest}, text) : Arrival<_, xs, prev, seed, end, t, i, base>
      ascii(xs, prev, seed, end, t, i, base, c, rest, pos, byte, accept,
        F.first(SCon{Chr{c}, rest}, xs, prev, Some{Chr{0}}, seed, end, code, live,
          (%text : E.Match(Dfa.program(xs), seed, end, _); path)),
        pc => advance => later => visit(f, rest, xs, Some{Chr{Pack.peek(t, (i - 1 : U32))}}, pc, end, t, (i - 1 : U32), base,
          code, accept, advance, next, tail, later))
    case _ Read.Wide{+c, +rest, +text, pos, byte}:
      %Equal.sym(String, s, SCon{Chr{c}, rest}, text) : Arrival<_, xs, prev, seed, end, t, i, base>
      wide(xs, prev, seed, end, t, i, base, c, rest, pos, byte,
        F.first(SCon{Chr{c}, rest}, xs, prev, Some{Chr{0}}, seed, end, code, live,
          (%text : E.Match(Dfa.program(xs), seed, end, _); path)))

def launch(+c: U32, +rest: String, +n: R.Node, +t: T.Tree<U32>, +i: U32, +base: U32, +bits: R.Bits, +end: U32,
    ready: Compile.Ready(Some{bits}, n), found: Arrival<SCon{Chr{c}, rest}, Compile.code(n), R.dk.prev(0), 0, end, t, i, base>) ->
    Trail.Search(t, i, bits, base):
  match found:
    case ReachedEnd{empty, _, _}:
      Empty.absurd(Trail.Search(t, i, bits, base),
        B.false_ne_true()(Equal.cong(String, Bool, nonempty, SNil{}, SCon{Chr{c}, rest}, Equal.sym(String, SCon{Chr{c}, rest}, SNil{}, empty))))
    case Taking{steps, pc, reach, path}:
      Path.generated(steps, n, t, i, pc, bits, base, ready, reach, path)

def generated(+c: U32, +rest: String, +n: R.Node, +t: T.Tree<U32>, +i: U32, +base: U32, +bits: R.Bits, +end: U32,
    ready: Compile.Ready(Some{bits}, n), proof: Read.Reads<SCon{Chr{c}, rest}, t, i, base>,
    path: E.Match(Dfa.program(Compile.code(n)), 0, end, SCon{Chr{c}, rest}), accept: terminal(Compile.code(n), 0, end)) ->
    Trail.Search(t, i, bits, base):
  (+code, (+zero, (tags, eq))) = ready
  +xs = Compile.code(n)
  launch(c, rest, n, t, i, base, bits, end, (code, (zero, (tags, eq))),
    visit(String.length(SCon{Chr{c}, rest}), SCon{Chr{c}, rest}, xs, R.dk.prev(0), 0, end, t, i, base,
      code, accept, zero, {==}, proof, path))
