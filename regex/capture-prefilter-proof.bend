import Base
import ./regex.bend as R
import ./capture-byte-route-agreement-proof.bend as Byte
import ./capture-byte-required-proof.bend as Required
import ./capture-str-route-agreement-proof.bend as Text
import ./capture-str-literal-proof.bend as Route
import ./capture-str-witness-proof.bend as Limit
import ./capture-str-restart-proof.bend as Slots
import ./capture-dfa-advance-proof.bend as A
import ./capture-public-agreement-proof.bend as Public
import ./capture-loop-compiled-proof.bend as Loop
import ./byte-pike-run-proof.bend as Input
import ./pike-compile-witness-proof.bend as Compile
import ./byte-reverse-compile-proof.bend as Parse
import ./lex-token-proof.bend as Lex
import ./pike-required-witness-proof.bend as RequiredAst
import ./pike-first-root-proof.bend as First
import ./pike-root-restart-proof.bend as Root
import ./pike-replay-proof.bend as Replay
import ./pike-ast-compiled-proof.bend as Ast
import ./pike-path-forward-proof.bend as F
import ./dfa-plain-trace-proof.bend as Plain
import ./closure-coverage-proof.bend as C
import ../bytes/append-proof.bend as Pack
import ../encoding/encoding.bend as E
import ../encoding/utf8-spec.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N

def string(+pat: String, +n: R.Node, +g: U32, +s: String, +limit: Nat, +room: Limit.Limit<limit>,
    +fit: N.lt(String.length(s), limit), +made: {R.compile(pat) == Some{R.build(n, g)} : Maybe<&2, R.Regex>},
    code: C.Bounded<Plain.insts(n)>, prog: Byte.Prog(n)) ->
    {R.exec(R.build(n, g), s, False{}) == Route.route(R.build(n, g), None{}, s) : A.Answer()}:
  +r = R.build(n, g)
  +want = Text.answer(n, g, s)
  +plain = Slots.exec.at(r, 0, s)
  +actual = Route.route(r, None{}, s)
  Equal.trans(A.Answer(), R.exec(r, s, False{}), want, actual, Text.built(n, g, pat, s, limit, Limit.word(limit, room), fit, made, code, prog),
    Equal.trans(A.Answer(), want, plain, actual, Equal.sym(A.Answer(), plain, want, Text.beginning(n, g, pat, s, limit, room, fit, made)),
      Equal.sym(A.Answer(), actual, plain, Text.no.prefilter(r, s))))

def required.witness(+s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat, +pre: String, +tail: String,
    setup: Byte.Ready<s, R.build(n, g), pat, limit>, code: C.Bounded<Plain.insts(n)>, split: {s == pre ++ tail : String},
    dead: First.Dead(String.length(pre), s, Plain.insts(n), None{}, code), cert: +Sigma<F.Point, dst => Ast.Match(n, Byte.initial(n, g, pre, tail), dst)>) ->
    {Required.actual.must(R.build(n, g), E.utf8.encode(s)) == Byte.answer(s, n, g, limit) : Required.Answer()}:
  (+dst, trace) = cert
  +m = R.required(n)
  Byte.found.must(m, s, n, g, pat, limit, pre, tail, setup, code, split, dead, dst,
    RequiredAst.build(m, n, Byte.initial(n, g, pre, tail), dst, {==}, trace))

def required.selected(+s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat,
    setup: Byte.Ready<s, R.build(n, g), pat, limit>, +code: C.Bounded<Plain.insts(n)>, prog: Byte.Prog(n),
    live: First.First<s, Plain.insts(n), None{}, code>) ->
    {Required.actual.must(R.build(n, g), E.utf8.encode(s)) == Byte.answer(s, n, g, limit) : Required.Answer()}:
  (+max, (cap, size)) = prog
  match live:
    case First.Absent{dead}:
      Byte.miss.must(R.required(n), s, n, g, pat, limit, setup, code, dead)
    case First.Found{+pre, +tail, split, dead, root}:
      required.witness(s, n, g, pat, limit, pre, tail, setup, code, split, dead,
        Root.derives(n, tail, Pack.advance(String.length(pre), 0), Replay.last(pre, None{}), Slots.init(R.build(n, g)), max, cap, size, code, root))

def bytes(+s: String, +n: R.Node, +g: U32, +pat: String, +limit: Nat,
    +setup: Byte.Ready<s, R.build(n, g), pat, limit>, +code: C.Bounded<Plain.insts(n)>, +prog: Byte.Prog(n)) ->
    {R.exec.bytes(R.build(n, g), E.utf8.encode(s), False{}) == Required.actual.must(R.build(n, g), E.utf8.encode(s)) : Required.Answer()}:
  +r = R.build(n, g)
  -b = E.utf8.encode(s)
  -want = Byte.answer(s, n, g, limit)
  -plain = Required.actual.must(r, b)
  Equal.trans(Required.Answer(), R.exec.bytes(r, b, False{}), want, plain, Byte.built(s, n, g, pat, limit, setup, code, prog),
    Equal.sym(Required.Answer(), plain, want, required.selected(s, n, g, pat, limit, setup, code, prog, First.first(s, Plain.insts(n), None{}, code))))

def StringResult(+re: R.Regex, +s: String) -> Data:
  {R.exec(re, s, False{}) == Route.route(re, None{}, s) : A.Answer()}

def ByteResult(+re: R.Regex, +s: String) -> Data:
  {R.exec.bytes(re, E.utf8.encode(s), False{}) == Required.actual.must(re, E.utf8.encode(s)) : Required.Answer()}

def string.built(+pat: String, +n: R.Node, +g: U32, +s: String, +limit: Nat, +p: Nat, pc: Public.ProgramLimit<p>,
    room: Limit.Limit<limit>, fit: N.lt(String.length(s), limit), made: {R.compile(pat) == Some{R.build(n, g)} : Maybe<&2, R.Regex>},
    fuel: N.lt(Loop.cfuel(R.build(n, g)), p)) -> StringResult(R.build(n, g), s):
  +cap = Public.pc.capacity(p, pc)
  +size = Compile.size(n, g, p, N.le_of_lt(Loop.cfuel(R.build(n, g)), p, fuel))
  string(pat, n, g, s, limit, room, fit, made, Root.code(n, p, cap, size), (p, (cap, size)))

def bytes.built(+pat: String, +n: R.Node, +g: U32, +s: String, +limit: Nat, +p: Nat, +pc: Public.ProgramLimit<p>,
    +room: Limit.Limit<limit>, +fit: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit), +valid: S.scalars(s),
    +made: {R.compile(pat) == Some{R.build(n, g)} : Maybe<&2, R.Regex>},
    pattern: N.lt(Nat.add(Nat.add(String.length(pat), 2n), 1n), p), +fuel: N.lt(Loop.cfuel(R.build(n, g)), p)) -> ByteResult(R.build(n, g), s):
  +r = R.build(n, g)
  +cap = Public.pc.capacity(p, pc)
  +size = Compile.size(n, g, p, N.le_of_lt(Loop.cfuel(r), p, fuel))
  bytes(s, n, g, pat, limit,
    Byte.Prepared{p, room, fit, valid, Public.ready(pat, r, Input.source(s, limit), p, made, valid, Public.word(p, pc),
      Input.source.bound(s, limit, Byte.fit(limit, room), fit), Lex.compile(pat, r, p, Public.double(p, pc), pattern, made), fuel)},
    Root.code(n, p, cap, size), (p, (cap, size)))

def string.got(+pat: String, +re: R.Regex, +s: String, +limit: Nat, +p: Nat, pc: Public.ProgramLimit<p>,
    room: Limit.Limit<limit>, fit: N.lt(String.length(s), limit), made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    fuel: N.lt(Loop.cfuel(re), p), info: Parse.Compiled(Some{re})) -> StringResult(re, s):
  (+n, (+g, (+same, _))) = info
  +r = R.build(n, g)
  +back = Equal.sym(R.Regex, r, re, same)
  %same : StringResult(_, s)
  string.built(pat, n, g, s, limit, p, pc, room, fit, (%back : {R.compile(pat) == Some{_} : Maybe<&2, R.Regex>}; made),
    (%back : N.lt(Loop.cfuel(_), p); fuel))

def bytes.got(+pat: String, +re: R.Regex, +s: String, +limit: Nat, +p: Nat, pc: Public.ProgramLimit<p>,
    room: Limit.Limit<limit>, fit: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit), valid: S.scalars(s),
    made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, pattern: N.lt(Nat.add(Nat.add(String.length(pat), 2n), 1n), p),
    fuel: N.lt(Loop.cfuel(re), p), info: Parse.Compiled(Some{re})) -> ByteResult(re, s):
  (+n, (+g, (+same, _))) = info
  +r = R.build(n, g)
  +back = Equal.sym(R.Regex, r, re, same)
  %same : ByteResult(_, s)
  bytes.built(pat, n, g, s, limit, p, pc, room, fit, valid, (%back : {R.compile(pat) == Some{_} : Maybe<&2, R.Regex>}; made),
    pattern, (%back : N.lt(Loop.cfuel(_), p); fuel))

def string.compiled(+pat: String, +re: R.Regex, +s: String, +limit: Nat, +p: Nat, pc: Public.ProgramLimit<p>,
    room: Limit.Limit<limit>, fit: N.lt(String.length(s), limit), +made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    fuel: N.lt(Loop.cfuel(re), p)) -> StringResult(re, s):
  string.got(pat, re, s, limit, p, pc, room, fit, made, fuel, (%made : Parse.Compiled(_); Parse.compile(pat)))

def bytes.compiled(+pat: String, +re: R.Regex, +s: String, +limit: Nat, +p: Nat, pc: Public.ProgramLimit<p>,
    room: Limit.Limit<limit>, fit: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit), valid: S.scalars(s),
    +made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, pattern: N.lt(Nat.add(Nat.add(String.length(pat), 2n), 1n), p),
    fuel: N.lt(Loop.cfuel(re), p)) -> ByteResult(re, s):
  bytes.got(pat, re, s, limit, p, pc, room, fit, valid, made, pattern, fuel, (%made : Parse.Compiled(_); Parse.compile(pat)))
