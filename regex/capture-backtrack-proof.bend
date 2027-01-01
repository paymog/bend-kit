import Base
import ./regex.bend as R
import ./backtrack-model.bend as Model
import ./capture-str-route-agreement-proof.bend as Text
import ./capture-str-witness-proof.bend as Limit
import ./capture-str-restart-proof.bend as Slots
import ./capture-public-agreement-proof.bend as Public
import ./capture-loop-compiled-proof.bend as Loop
import ./pike-backtrack-replay-proof.bend as Backtrack
import ./pike-root-restart-proof.bend as Root
import ./pike-compile-witness-proof.bend as Compile
import ./byte-reverse-compile-proof.bend as Parse
import ./dfa-plain-trace-proof.bend as Plain
import bend-mathlib@0.8.0.0/nat.bend as N

def slots(+pat: String, +n: R.Node, +g: U32, +s: String, +limit: Nat, +p: Nat, +cap: Public.ProgramLimit<p>,
    room: Limit.Limit<limit>, fit: N.lt(String.length(s), limit), made: {R.compile(pat) == Some{R.build(n, g)} : Maybe<&2, R.Regex>},
    fuel: N.lt(Loop.cfuel(R.build(n, g)), p)) -> {R.exec(R.build(n, g), s, False{}) == Model.captures(R.build(n, g), s) : Model.Answer()}:
  +r = R.build(n, g)
  +wide = Public.pc.capacity(p, cap)
  +size = Compile.size(n, g, p, N.le_of_lt(Loop.cfuel(r), p, fuel))
  +code = Root.code(n, p, wide, size)
  Equal.trans(Model.Answer(), R.exec(r, s, False{}), Text.answer(n, g, s), Model.captures(r, s),
    Text.built(n, g, pat, s, limit, Limit.word(limit, room), fit, made, code, (p, (wide, size))),
    Backtrack.rooted(s, Plain.insts(n), 0, None{}, Slots.init(r), code, Root.zero(n)))

def Agreement(+r: R.Regex, +s: String) -> Data:
  {R.find(r, s) == Model.spans(r, s) : Maybe<&2, List<&2, Maybe<&2, R.Span>>>}

def got(+pat: String, +re: R.Regex, +s: String, +limit: Nat, +p: Nat, pc: Public.ProgramLimit<p>,
    room: Limit.Limit<limit>, fit: N.lt(String.length(s), limit), made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    fuel: N.lt(Loop.cfuel(re), p), info: Parse.Compiled(Some{re})) -> Agreement(re, s):
  (+n, (+g, (+same, _))) = info
  +r = R.build(n, g)
  +back = Equal.sym(R.Regex, r, re, same)
  %same : Agreement(_, s)
  Equal.cong(Model.Answer(), Maybe<&2, List<&2, Maybe<&2, R.Span>>>, R.find.spans, R.exec(r, s, False{}), Model.captures(r, s),
    slots(pat, n, g, s, limit, p, pc, room, fit, (%back : {R.compile(pat) == Some{_} : Maybe<&2, R.Regex>}; made), (%back : N.lt(Loop.cfuel(_), p); fuel)))

def compiled(+pat: String, +re: R.Regex, +s: String, +limit: Nat, +p: Nat, pc: Public.ProgramLimit<p>,
    room: Limit.Limit<limit>, fit: N.lt(String.length(s), limit), +made: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>},
    fuel: N.lt(Loop.cfuel(re), p)) -> Agreement(re, s):
  got(pat, re, s, limit, p, pc, room, fit, made, fuel, (%made : Parse.Compiled(_); Parse.compile(pat)))
