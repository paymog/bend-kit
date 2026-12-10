import Base
import ./regex.bend as R
import ./capture-byte-route-agreement-proof.bend as Byte
import ./capture-byte-required-proof.bend as Required
import ./capture-dfa-replay-proof.bend as Dfa
import ./capture-str-route-agreement-proof.bend as Text
import ./capture-str-witness-proof.bend as Capacity
import ./capture-dfa-advance-proof.bend as A
import ./capture-engine-agreement-proof.bend as Agree
import ./capture-code-proof.bend as Code
import ./capture-proof.bend as Cap
import ./capture-loop-compiled-proof.bend as Loop
import ./byte-pike-run-proof.bend as Input
import ./pike-compile-witness-proof.bend as Compile
import ./pike-ast-invert-proof.bend as Invert
import ./pike-root-restart-proof.bend as Root
import ./byte-reverse-compile-proof.bend as Parse
import ./dfa-plain-trace-proof.bend as Plain
import ./emit-width-proof.bend as W
import ./lex-token-proof.bend as Lex
import ./utf8-aligned-proof.bend as Align
import ../bits/field-proof.bend as Field
import ../encoding/utf8-arithmetic-proof.bend as Word
import ../encoding/encoding.bend as E
import ../encoding/utf8-spec.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Agreement(+re: R.Regex, +s: String) -> Data:
  {R.find.bytes(re, E.utf8.encode(s)) == (E.utf8.encode(s), Cap.result(s, R.find(re, s))) : Agree.Spans()}

type ProgramLimit<-p: Nat> is Data:
  FuelLimit{exact: {p == L.pow2(31n) : Nat}}

def word(+p: Nat, limit: ProgramLimit<p>) -> {p == L.pow2(31n) : Nat}:
  FuelLimit{eq} = limit
  eq

def double.power(+p: Nat, +k: Nat, eq: {p == L.pow2(k) : Nat}) -> {Nat.double(p) == L.pow2(1n+k) : Nat}:
  %Equal.sym(Nat, p, L.pow2(k), eq) : {Nat.double(_) == L.pow2(1n+k) : Nat}
  {==}

def double(+p: Nat, limit: ProgramLimit<p>) -> {Nat.double(p) == L.pow2(32n) : Nat}:
  double.power(p, 31n, word(p, limit))

def pc.limit(+p: Nat, +w: U32, eq: {p == U32.to_nat(w) : Nat}, fit: N.le(U32.to_nat(w), U32.to_nat(4294967295))) -> Invert.Capacity<p>:
  Invert.Capacity{(%Equal.sym(Nat, p, U32.to_nat(w), eq) : N.le(_, U32.to_nat(4294967295)); fit)}

def pc.capacity(+p: Nat, limit: ProgramLimit<p>) -> Invert.Capacity<p>:
  +w = U32.shln(1, 31n)
  pc.limit(p, w, Equal.trans(Nat, p, L.pow2(31n), U32.to_nat(w), word(p, limit),
    Equal.sym(Nat, U32.to_nat(w), L.pow2(31n), Field.shln_one_nat(31n, {==}))), Word.le.nat(w, 4294967295, {==}))


def spans(+n: R.Node, +g: U32, +s: String, +limit: Nat,
    bytes: {R.exec.bytes(R.build(n, g), E.utf8.encode(s), False{}) == Byte.answer(s, n, g, limit) : Required.Answer()},
    text: {R.exec(R.build(n, g), s, False{}) == Text.answer(n, g, s) : A.Answer()}) -> Agreement(R.build(n, g), s):
  +r = R.build(n, g)
  +m = Text.answer(n, g, s)
  -raw = R.exec.bytes(r, E.utf8.encode(s), False{})
  -b = E.utf8.encode(s)
  -out : Agree.Spans() = (b, Cap.result(s, R.find.spans(m)))
  Equal.trans(Agree.Spans(), R.find.bytes(r, b), out, (b, Cap.result(s, R.find(r, s))), Agree.spans(s, m, raw, bytes),
    Equal.cong(A.Answer(), Agree.Spans(), x => (E.utf8.encode(s), Cap.result(s, R.find.spans(x))), m, R.exec(r, s, False{}),
      Equal.sym(A.Answer(), R.exec(r, s, False{}), m, text)))

def ready(+pat: String, +re: R.Regex, +src: Input.Source, +p: Nat,
    made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, valid: S.scalars(Input.source.whole(src)),
    lim: {p == L.pow2(31n) : Nat}, bounds: Input.Bound(src),
    code: Code.Code(re), fuel: N.lt(Loop.cfuel(re), p)) -> Dfa.Ready(src, re, pat, p):
  (lim, (fuel, (code, (made, (valid, bounds)))))

def built(+pat: String, +n: R.Node, +g: U32, +s: String, +p: Nat, +limit: Nat,
    +made: {R.compile(pat) == Some{R.build(n, g)} : Maybe<&2, R.Regex>}, +valid: S.scalars(s),
    +pc: ProgramLimit<p>, +room: Capacity.Limit<limit>, +bytes: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit),
    pattern: N.lt(Nat.add(Nat.add(String.length(pat), 2n), 1n), p), +fuel: N.lt(Loop.cfuel(R.build(n, g)), p)) -> Agreement(R.build(n, g), s):
  +r = R.build(n, g)
  +cap = pc.capacity(p, pc)
  +size = Compile.size(n, g, p, N.le_of_lt(Loop.cfuel(r), p, fuel))
  +code = Root.code(n, p, cap, size)
  +prog : Byte.Prog(n) = (p, (cap, size))
  spans(n, g, s, limit,
    Byte.built(s, n, g, pat, limit,
      Byte.Prepared{p, room, bytes, valid, ready(pat, r, Input.source(s, limit), p, made, valid, word(p, pc),
        Input.source.bound(s, limit, Byte.fit(limit, room), bytes), Lex.compile(pat, r, p, double(p, pc), pattern, made), fuel)}, code, prog),
    Text.built(n, g, pat, s, limit, Capacity.word(limit, room), Align.bound.code(s, limit, bytes), made, code, prog))

def compiled.got(+pat: String, +re: R.Regex, +s: String, +p: Nat, +limit: Nat,
    +made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, valid: S.scalars(s),
    pc: ProgramLimit<p>, room: Capacity.Limit<limit>, bytes: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit),
    pattern: N.lt(Nat.add(Nat.add(String.length(pat), 2n), 1n), p), fuel: N.lt(Loop.cfuel(re), p),
    proof: Parse.Compiled(Some{re})) -> Agreement(re, s):
  (+n, (+g, (+same, _))) = proof
  %same : Agreement(_, s)
  built(pat, n, g, s, p, limit, (%Equal.sym(R.Regex, R.build(n, g), re, same) : {R.compile(pat) == Some{_} : Maybe<&2, R.Regex>}; made),
    valid, pc, room, bytes, pattern, (%Equal.sym(R.Regex, R.build(n, g), re, same) : N.lt(Loop.cfuel(_), p); fuel))

def compiled(+pat: String, +re: R.Regex, +s: String, +p: Nat, +limit: Nat,
    +made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}, valid: S.scalars(s),
    pc: ProgramLimit<p>, room: Capacity.Limit<limit>, bytes: N.lt(Nat.add(String.length(S.encode(s)), 3n), limit),
    pattern: N.lt(Nat.add(Nat.add(String.length(pat), 2n), 1n), p), fuel: N.lt(Loop.cfuel(re), p)) -> Agreement(re, s):
  compiled.got(pat, re, s, p, limit, made, valid, pc, room, bytes, pattern, fuel, (%made : Parse.Compiled(_); Parse.compile(pat)))
