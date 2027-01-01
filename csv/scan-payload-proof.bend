import Base
import ./csv.bend as C
import ./scan-reads-proof.bend as R
import ./needs-proof.bend as Needs
import ./quote-chunks-proof.bend as Q
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/bool.bend as BoolP

type Mode is Data:
  Plain{}
  Quoted{esc: Bool}

def state(m: Mode) -> C.St:
  match m:
    case Plain{}: C.SUnq{}
    case Quoted{esc}: C.SQ{}

def escaped(m: Mode) -> Bool:
  match m:
    case Plain{}: False{}
    case Quoted{esc}: esc

def Allowed(m: Mode, k: C.ByteKind) -> Data:
  match m k:
    case Plain{} C.Ordinary{}: Unit
    case Quoted{esc} C.Ordinary{}: Unit
    case Quoted{esc} C.Comma{}: Unit
    case Quoted{esc} C.CR{}: Unit
    case Quoted{esc} C.LF{}: Unit
    case _ _: Empty

def Payload(+m: Mode, text: String) -> Data:
  match text:
    case SNil{}: Unit
    case SCon{Chr{+c}, tail}: +Sigma<Allowed(m, C.byte.kind(c)), _ => Payload(m, tail)>

def ordinary(q: Bool, c: Bool, l: Bool, r: Bool, +tail: Bool, h: {Needs.choose(C.byte.group(q, c, l, r), tail) == False{} : Bool}) ->
  +Sigma<Allowed(Plain{}, C.byte.group(q, c, l, r)), _ => {tail == False{} : Bool}>:
  match q:
    case True{}: Empty.absurd(+Sigma<Empty, _ => {tail == False{} : Bool}>, BoolP.true_ne_false(h))
    case False{}:
      match c:
        case True{}: Empty.absurd(+Sigma<Empty, _ => {tail == False{} : Bool}>, BoolP.true_ne_false(h))
        case False{}:
          match l:
            case True{}: Empty.absurd(+Sigma<Empty, _ => {tail == False{} : Bool}>, BoolP.true_ne_false(h))
            case False{}:
              match r:
                case True{}: Empty.absurd(+Sigma<Empty, _ => {tail == False{} : Bool}>, BoolP.true_ne_false(h))
                case False{}: (Unit{}, h)

def plain.head(+c: U32, +s: String, proof: +Sigma<Allowed(Plain{}, C.byte.kind(c)), _ => {Needs.needs(s) == False{} : Bool}>,
  rest: @no:{Needs.needs(s) == False{} : Bool} -> Payload(Plain{}, s)) -> Payload(Plain{}, SCon{Chr{c}, s}):
  (ok, no) = proof
  (ok, rest(no))

def plain(+s: String, h: {Needs.needs(s) == False{} : Bool}) -> Payload(Plain{}, s):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c}, +t}:
      plain.head(c, t, ordinary(U32.is_eq(c, 34), U32.is_eq(c, 44), U32.is_eq(c, 10), U32.is_eq(c, 13), Needs.needs(t), h), no => plain(t, no))

def quoted.group(+esc: Bool, c: Bool, l: Bool, r: Bool) -> Allowed(Quoted{esc}, C.byte.group(False{}, c, l, r)):
  match c:
    case True{}: Unit{}
    case False{}:
      match l:
        case True{}: Unit{}
        case False{}:
          match r:
            case True{}: Unit{}
            case False{}: Unit{}

def quoted.one(+esc: Bool, +c: U32, h: {U32.is_eq(c, 34) == False{} : Bool}) -> Allowed(Quoted{esc}, C.byte.kind(c)):
  %Equal.sym(Bool, U32.is_eq(c, 34), False{}, h) : Allowed(Quoted{esc}, C.byte.group(_, U32.is_eq(c, 44), U32.is_eq(c, 10), U32.is_eq(c, 13)))
  quoted.group(esc, U32.is_eq(c, 44), U32.is_eq(c, 10), U32.is_eq(c, 13))

def quoted(+s: String, +esc: Bool, h: Q.NoQuote(s)) -> Payload(Quoted{esc}, s):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c}, +tail}:
      (ok, rest) = h
      (quoted.one(esc, c, ok), quoted(tail, esc, rest))

def Advance(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +m: Mode, +start: U32, +sp: List<&2, C.Span>, +k: C.ByteKind) -> Data:
  {C.rec.go(1n+f, state(m), (T.reify(U32, t), k), len, i, start, escaped(m), sp) == R.Run(f, t, len, U32.add(i, 1), state(m), start, escaped(m), sp) : Array<U32> & C.Scan}

def kind.step(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, m: Mode, +start: U32, +sp: List<&2, C.Span>, k: C.ByteKind, h: Allowed(m, k)) ->
  Advance(f, t, len, i, m, start, sp, k):
  match m k:
    case Plain{} C.Ordinary{}: {==}
    case Quoted{esc} C.Ordinary{}: {==}
    case Quoted{esc} C.Comma{}: {==}
    case Quoted{esc} C.CR{}: {==}
    case Quoted{esc} C.LF{}: {==}
    case Plain{} C.Comma{}: Empty.absurd(Advance(f, t, len, i, Plain{}, start, sp, C.Comma{}), h)
    case Plain{} C.CR{}: Empty.absurd(Advance(f, t, len, i, Plain{}, start, sp, C.CR{}), h)
    case Plain{} C.LF{}: Empty.absurd(Advance(f, t, len, i, Plain{}, start, sp, C.LF{}), h)
    case Plain{} C.Quote{}: Empty.absurd(Advance(f, t, len, i, Plain{}, start, sp, C.Quote{}), h)
    case Plain{} C.Eof{}: Empty.absurd(Advance(f, t, len, i, Plain{}, start, sp, C.Eof{}), h)
    case Quoted{esc} C.Quote{}: Empty.absurd(Advance(f, t, len, i, Quoted{esc}, start, sp, C.Quote{}), h)
    case Quoted{esc} C.Eof{}: Empty.absurd(Advance(f, t, len, i, Quoted{esc}, start, sp, C.Eof{}), h)

def one(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +m: Mode, +start: U32, +sp: List<&2, C.Span>, +c: U32,
  ok: Allowed(m, C.byte.kind(c)), live: {U32.is_lt(i, len) == True{} : Bool}, here: {P.peek(t, i) == c : U32}) ->
  {R.Run(1n+f, t, len, i, state(m), start, escaped(m), sp) == R.Run(f, t, len, U32.add(i, 1), state(m), start, escaped(m), sp) : Array<U32> & C.Scan}:
  Equal.trans(Array<U32> & C.Scan, R.Run(1n+f, t, len, i, state(m), start, escaped(m), sp),
    C.rec.go(1n+f, state(m), (T.reify(U32, t), C.byte.kind(c)), len, i, start, escaped(m), sp),
    R.Run(f, t, len, U32.add(i, 1), state(m), start, escaped(m), sp),
    R.at.kind(1n+f, t, len, i, state(m), start, escaped(m), sp, c, C.byte.kind(c), {==}, live, here),
    kind.step(f, t, len, i, m, start, sp, C.byte.kind(c), ok))

def Walked(+s: String, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +m: Mode, +start: U32, +sp: List<&2, C.Span>) -> Data:
  +Sigma<R.Tape(t, len, P.advance(String.length(s), i), tail), _ =>
    {R.Run(Nat.add(String.length(s), f), t, len, i, state(m), start, escaped(m), sp) ==
      R.Run(f, t, len, P.advance(String.length(s), i), state(m), start, escaped(m), sp) : Array<U32> & C.Scan}>

def compose(+s: String, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +m: Mode, +start: U32, +sp: List<&2, C.Span>, +c: U32,
  e: {R.Run(1n+Nat.add(String.length(s), f), t, len, i, state(m), start, escaped(m), sp) ==
    R.Run(Nat.add(String.length(s), f), t, len, U32.add(i, 1), state(m), start, escaped(m), sp) : Array<U32> & C.Scan},
  rest: Walked(s, tail, f, t, len, U32.add(i, 1), m, start, sp)) -> Walked(SCon{Chr{c}, s}, tail, f, t, len, i, m, start, sp):
  (tape, eq) = rest
  (tape, Equal.trans(Array<U32> & C.Scan, R.Run(1n+Nat.add(String.length(s), f), t, len, i, state(m), start, escaped(m), sp),
    R.Run(Nat.add(String.length(s), f), t, len, U32.add(i, 1), state(m), start, escaped(m), sp),
    R.Run(f, t, len, P.advance(String.length(s), U32.add(i, 1)), state(m), start, escaped(m), sp), e, eq))

def walk(+s: String, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +m: Mode, +start: U32, +sp: List<&2, C.Span>,
  h: Payload(m, s), tape: R.Tape(t, len, i, s ++ tail)) -> Walked(s, tail, f, t, len, i, m, start, sp):
  match s:
    case SNil{}: (tape, {==})
    case SCon{Chr{+c}, +rest}:
      (ok, more) = h
      (live, here, there) = tape
      compose(rest, tail, f, t, len, i, m, start, sp, c,
        one(Nat.add(String.length(rest), f), t, len, i, m, start, sp, c, ok, live, here),
        walk(rest, tail, f, t, len, U32.add(i, 1), m, start, sp, more, there))

def ordinary.eq(k: C.ByteKind, h: Allowed(Plain{}, k)) -> {k == C.Ordinary{} : C.ByteKind}:
  match k:
    case C.Ordinary{}: {==}
    case C.Quote{}: Empty.absurd({C.Quote{} == C.Ordinary{} : C.ByteKind}, h)
    case C.Comma{}: Empty.absurd({C.Comma{} == C.Ordinary{} : C.ByteKind}, h)
    case C.CR{}: Empty.absurd({C.CR{} == C.Ordinary{} : C.ByteKind}, h)
    case C.LF{}: Empty.absurd({C.LF{} == C.Ordinary{} : C.ByteKind}, h)
    case C.Eof{}: Empty.absurd({C.Eof{} == C.Ordinary{} : C.ByteKind}, h)
