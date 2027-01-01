import Base
import ./regex.bend as R
import ./lex-escape-model.bend as E
import ./lex-class-model.bend as Class
import ./lex-repeat-model.bend as Repeat

def escaped(e: R.Esc, fold: Bool) -> R.Lexeme:
  match e:
    case R.EBad{}:
      R.LexBad{}
    case R.EPoint{c, rest}:
      R.LexPoint{fold, c, rest}
    case R.EItems{items, rest}:
      R.LexSet{False{}, items, rest}
    case R.EAssert{k, rest}:
      R.LexAssert{k, rest}

def bracket.out(body: R.Cs, fold: Bool, neg: Bool) -> R.Lexeme:
  match body:
    case R.CsDone{items, rest}:
      R.LexSet{neg, R.fold.class(fold, items), rest}
    case _:
      R.LexBad{}

def bracket(neg: Bool, +fold: Bool, t: String) -> R.Lexeme:
  match neg:
    case True{}:
      bracket.out(Class.body(String.drop(t, 1n), fold), fold, True{})
    case False{}:
      bracket.out(Class.body(t, fold), fold, False{})

def group(extended: Bool, noncap: Bool, t: String) -> R.Lexeme:
  match extended noncap:
    case False{} _:
      R.LexOpen{True{}, t}
    case True{} False{}:
      R.LexBad{}
    case True{} True{}:
      R.LexOpen{False{}, String.drop(t, 2n)}

def token(code: R.LexCode, +fold: Bool, c: U32, +tail: String) -> R.Lexeme:
  match code:
    case R.LBackslash{}:
      escaped(E.escape(fold, tail), fold)
    case R.LBracket{}:
      bracket(R.head.is(94, tail), fold, tail)
    case R.LParen{}:
      group(R.head.is(63, tail), String.starts_with(tail, "?:"), tail)
    case R.LRParen{}:
      R.LexClose{tail}
    case R.LPipe{}:
      R.LexBar{tail}
    case R.LRepeat{min, max}:
      Repeat.rep(R.head.is(63, tail), min, max, tail)
    case R.LBrace{}:
      Repeat.bounded(tail)
    case R.LDot{}:
      R.LexSet{True{}, [R.Rng{10, 10}], tail}
    case R.LAnchor{k}:
      R.LexAssert{k, tail}
    case R.LLiteral{}:
      R.LexPoint{fold, c, tail}

def next(s: String, fold: Bool) -> R.Lexeme:
  match s:
    case SNil{}:
      R.LexEnd{}
    case SCon{Chr{+c}, t}:
      token(R.lex.code(c), fold, c, t)

def push(a: R.Lexeme, xs: List<&2, R.Tok>) -> R.Lx:
  match a:
    case R.LexEnd{}:
      R.LDone{xs}
    case R.LexBad{}:
      R.LFail{}
    case R.LexPoint{fold, c, t}:
      R.LGo{t, R.TAtom{R.lit.f(fold, c)} <> xs}
    case R.LexSet{neg, items, t}:
      R.LGo{t, R.TAtom{R.NSet{neg, items}} <> xs}
    case R.LexAssert{k, t}:
      R.LGo{t, R.TAtom{R.NAssert{k}} <> xs}
    case R.LexOpen{cap, t}:
      R.LGo{t, R.TOpen{cap} <> xs}
    case R.LexClose{t}:
      R.LGo{t, R.TClose{} <> xs}
    case R.LexBar{t}:
      R.LGo{t, R.TBar{} <> xs}
    case R.LexRep{min, max, greedy, t}:
      R.LGo{t, R.TRep{min, max, greedy} <> xs}

def scan(f: Nat, +fold: Bool, st: R.Lx) -> Maybe<&2, List<&2, R.Tok>>:
  match f st:
    case 0n _:
      None{}
    case 1n+_ R.LDone{xs}:
      Some{List.reverse(&2, R.Tok, xs)}
    case 1n+_ R.LFail{}:
      None{}
    case 1n+k R.LGo{s, xs}:
      scan(k, fold, push(next(s, fold), xs))

def pattern(+p: String, fold: Bool) -> Maybe<&2, List<&2, R.Tok>>:
  scan(Nat.add(String.length(p), 2n), fold, R.LGo{p, Nil{}})

def start(fold: Bool, p: String) -> Maybe<&2, List<&2, R.Tok>>:
  match fold:
    case True{}:
      pattern(String.drop(p, 4n), True{})
    case False{}:
      pattern(p, False{})

def tokens(+p: String) -> Maybe<&2, List<&2, R.Tok>>:
  start(String.starts_with(p, "(?i)"), p)

def escape.agrees(e: R.Esc, fold: Bool) -> {R.lex.esc(fold, e) == escaped(e, fold) : R.Lexeme}:
  match e:
    case R.EBad{}:
      {==}
    case R.EPoint{_, _}:
      {==}
    case R.EItems{_, _}:
      {==}
    case R.EAssert{_, _}:
      {==}

def bracket.out.agrees(body: R.Cs, fold: Bool, neg: Bool) -> {R.lex.class(fold, neg, body) == bracket.out(body, fold, neg) : R.Lexeme}:
  match body:
    case R.CsDone{_, _}:
      {==}
    case R.CsGo{_, _, _}:
      {==}
    case R.CsFail{}:
      {==}

def class.agrees(+p: String, +fold: Bool, +neg: Bool) ->
    {R.lex.class(fold, neg, R.class(fold, p, True{})) == bracket.out(Class.body(p, fold), fold, neg) : R.Lexeme}:
  %Class.agrees(p, fold) : {R.lex.class(fold, neg, R.class(fold, p, True{})) == bracket.out(_, fold, neg) : R.Lexeme}
  bracket.out.agrees(R.class(fold, p, True{}), fold, neg)

def bracket.agrees(neg: Bool, +fold: Bool, +t: String) -> {R.lex.bracket(neg, fold, t) == bracket(neg, fold, t) : R.Lexeme}:
  match neg:
    case True{}:
      class.agrees(String.drop(t, 1n), fold, True{})
    case False{}:
      class.agrees(t, fold, False{})

def group.agrees(ext: Bool, noncap: Bool, t: String) -> {R.lex.group(ext, noncap, t) == group(ext, noncap, t) : R.Lexeme}:
  match ext noncap:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def token.agrees(code: R.LexCode, +fold: Bool, +c: U32, +t: String) -> {R.lex.apply(code, fold, c, t) == token(code, fold, c, t) : R.Lexeme}:
  match code:
    case R.LBackslash{}:
      %E.agrees(t, fold) : {R.lex.esc(fold, R.esc(fold, t)) == escaped(_, fold) : R.Lexeme}
      escape.agrees(R.esc(fold, t), fold)
    case R.LBracket{}:
      bracket.agrees(R.head.is(94, t), fold, t)
    case R.LParen{}:
      group.agrees(R.head.is(63, t), String.starts_with(t, "?:"), t)
    case R.LRParen{}:
      {==}
    case R.LPipe{}:
      {==}
    case R.LRepeat{min, max}:
      Repeat.rep.agrees(R.head.is(63, t), min, max, t)
    case R.LBrace{}:
      Repeat.agrees(t)
    case R.LDot{}:
      {==}
    case R.LAnchor{_}:
      {==}
    case R.LLiteral{}:
      {==}

def next.agrees(s: String, fold: Bool) -> {R.lex.next(fold, s) == next(s, fold) : R.Lexeme}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      token.agrees(R.lex.code(c), fold, c, t)

def push.agrees(a: R.Lexeme, xs: List<&2, R.Tok>) -> {R.lex.push(a, xs) == push(a, xs) : R.Lx}:
  match a:
    case R.LexEnd{}:
      {==}
    case R.LexBad{}:
      {==}
    case R.LexPoint{_, _, _}:
      {==}
    case R.LexSet{_, _, _}:
      {==}
    case R.LexAssert{_, _}:
      {==}
    case R.LexOpen{_, _}:
      {==}
    case R.LexClose{_}:
      {==}
    case R.LexBar{_}:
      {==}
    case R.LexRep{_, _, _, _}:
      {==}

def step.agrees(+s: String, +fold: Bool, +xs: List<&2, R.Tok>) -> {R.lex.step(fold, s, xs) == push(next(s, fold), xs) : R.Lx}:
  %next.agrees(s, fold) : {R.lex.push(R.lex.next(fold, s), xs) == push(_, xs) : R.Lx}
  push.agrees(R.lex.next(fold, s), xs)

def scan.agrees(f: Nat, +fold: Bool, st: R.Lx) -> {R.lex(f, fold, st) == scan(f, fold, st) : Maybe<&2, List<&2, R.Tok>>}:
  match f st:
    case 0n _:
      {==}
    case 1n+_ R.LDone{_}:
      {==}
    case 1n+_ R.LFail{}:
      {==}
    case 1n+ +k R.LGo{+s, +xs}:
      %Equal.sym(R.Lx, R.lex.step(fold, s, xs), push(next(s, fold), xs), step.agrees(s, fold, xs)) :
        {R.lex(k, fold, _) == scan(k, fold, push(next(s, fold), xs)) : Maybe<&2, List<&2, R.Tok>>}
      scan.agrees(k, fold, push(next(s, fold), xs))

def pattern.agrees(+p: String, fold: Bool) -> {R.lex.pattern(fold, p) == pattern(p, fold) : Maybe<&2, List<&2, R.Tok>>}:
  scan.agrees(Nat.add(String.length(p), 2n), fold, R.LGo{p, Nil{}})

def start.agrees(fold: Bool, p: String) -> {R.lex.tokens.with(fold, p) == start(fold, p) : Maybe<&2, List<&2, R.Tok>>}:
  match fold:
    case False{}:
      pattern.agrees(p, False{})
    case True{}:
      pattern.agrees(String.drop(p, 4n), True{})

def agrees(+p: String) -> {R.lex.tokens(p) == tokens(p) : Maybe<&2, List<&2, R.Tok>>}:
  start.agrees(String.starts_with(p, "(?i)"), p)
