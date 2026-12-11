import Base
import ./regex.bend as R

def digit(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{Chr{c}, _}:
      R.is_digit(c)

def append(+v: U32, +c: U32) -> U32:
  Bool.pick(U32, U32.is_lt(v, 100000), (v * 10 + (c - 48) : U32), 100000)

def decimal(s: String, dig: Bool, +v: U32, +n: U32) -> R.Num:
  match s dig:
    case SNil{} _:
      R.Num{v, n, SNil{}}
    case SCon{c, t} False{}:
      R.Num{v, n, SCon{c, t}}
    case SCon{Chr{c}, +t} True{}:
      decimal(t, digit(t), append(v, c), (n + 1 : U32))

def number(+s: String) -> R.Num:
  decimal(s, digit(s), 0, 0)

type Counts is Data:
  Count{min: U32, max: Maybe<&2, U32>, rest: String}

def upper.end(close: Bool, min: U32, max: U32, t: String) -> Maybe<&2, Counts>:
  match close:
    case True{}:
      Some{Count{min, Some{max}, String.drop(t, 1n)}}
    case False{}:
      None{}

def upper(valid: Bool, v: U32, m: R.Num) -> Maybe<&2, Counts>:
  match valid:
    case False{}:
      None{}
    case True{}:
      R.Num{max, _, +r} = m
      upper.end(R.head.is(125, r), v, max, r)

def comma(close: Bool, +min: U32, +t: String) -> Maybe<&2, Counts>:
  match close:
    case True{}:
      Some{Count{min, None{}, String.drop(t, 1n)}}
    case False{}:
      +max = number(t)
      upper(Bool.not(U32.is_eq(R.Num.n(max), 0)), min, max)

def lower.end(close: Bool, comma_seen: Bool, +v: U32, t: String) -> Maybe<&2, Counts>:
  match close comma_seen:
    case True{} _:
      Some{Count{v, Some{v}, String.drop(t, 1n)}}
    case False{} True{}:
      +tail = String.drop(t, 1n)
      comma(R.head.is(125, tail), v, tail)
    case False{} False{}:
      None{}

def lower(valid: Bool, m: R.Num) -> Maybe<&2, Counts>:
  match valid:
    case False{}:
      None{}
    case True{}:
      R.Num{v, _, +t} = m
      lower.end(R.head.is(125, t), R.head.is(44, t), v, t)

def counts(s: String) -> Maybe<&2, Counts>:
  +min = number(s)
  lower(Bool.not(U32.is_eq(R.Num.n(min), 0)), min)

def rep(lazy: Bool, min: U32, max: Maybe<&2, U32>, t: String) -> R.Lexeme:
  match lazy:
    case True{}:
      R.LexRep{min, max, False{}, String.drop(t, 1n)}
    case False{}:
      R.LexRep{min, max, True{}, t}

def finish(c: Maybe<&2, Counts>, orig: String) -> R.Lexeme:
  match c:
    case None{}:
      R.LexPoint{False{}, 123, orig}
    case Some{Count{min, max, +t}}:
      rep(R.head.is(63, t), min, max, t)

def bounded(+s: String) -> R.Lexeme:
  finish(counts(s), s)

def decimal.agrees(t: String, +c: U32, +v: U32, +n: U32, dig: Bool) ->
    {R.num.go(t, c, v, n, dig) == decimal(SCon{Chr{c}, t}, dig, v, n) : R.Num}:
  match t dig:
    case SNil{} False{}:
      {==}
    case SNil{} True{}:
      {==}
    case SCon{_, _} False{}:
      {==}
    case SCon{Chr{+d}, tail} True{}:
      decimal.agrees(tail, d, append(v, c), (n + 1 : U32), R.is_digit(d))

def number.agrees(s: String) -> {R.num(s) == number(s) : R.Num}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      decimal.agrees(t, c, 0, 0, R.is_digit(c))

def rep.agrees(lazy: Bool, min: U32, max: Maybe<&2, U32>, t: String) ->
    {R.lex.repetition(lazy, min, max, t) == rep(lazy, min, max, t) : R.Lexeme}:
  match lazy:
    case True{}:
      {==}
    case False{}:
      {==}

def upper.end.agrees(close: Bool, +min: U32, +max: U32, +t: String, +orig: String) ->
    {R.lex.brace.exact(close, min, max, t, orig) == finish(upper.end(close, min, max, t), orig) : R.Lexeme}:
  match close:
    case False{}:
      {==}
    case True{}:
      +rest = String.drop(t, 1n)
      rep.agrees(R.head.is(63, rest), min, Some{max}, rest)

def upper.agrees(none: Bool, +v: U32, +m: R.Num, +orig: String) ->
    {R.lex.brace.max(none, v, m, orig) == finish(upper(Bool.not(none), v, m), orig) : R.Lexeme}:
  match none:
    case True{}:
      {==}
    case False{}:
      R.Num{+max, _, +r} = m
      upper.end.agrees(R.head.is(125, r), v, max, r, orig)

def comma.agrees(close: Bool, +v: U32, +t: String, +orig: String) ->
    {R.lex.brace.tail(close, v, t, orig) == finish(comma(close, v, t), orig) : R.Lexeme}:
  match close:
    case True{}:
      +rest = String.drop(t, 1n)
      rep.agrees(R.head.is(63, rest), v, None{}, rest)
    case False{}:
      +m = R.num(t)
      %number.agrees(t) : {R.lex.brace.max(U32.is_eq(R.Num.n(m), 0), v, m, orig) == finish(upper(Bool.not(U32.is_eq(R.Num.n(_), 0)), v, _), orig) : R.Lexeme}
      upper.agrees(U32.is_eq(R.Num.n(m), 0), v, m, orig)

def lower.end.agrees(close: Bool, comma_seen: Bool, +v: U32, +t: String, +orig: String) ->
    {R.lex.brace.suffix(close, comma_seen, v, t, orig) == finish(lower.end(close, comma_seen, v, t), orig) : R.Lexeme}:
  match close comma_seen:
    case True{} _:
      +rest = String.drop(t, 1n)
      rep.agrees(R.head.is(63, rest), v, Some{v}, rest)
    case False{} True{}:
      +tail = String.drop(t, 1n)
      comma.agrees(R.head.is(125, tail), v, tail, orig)
    case False{} False{}:
      {==}

def lower.agrees(none: Bool, +m: R.Num, +orig: String) ->
    {R.lex.brace.min(none, m, orig) == finish(lower(Bool.not(none), m), orig) : R.Lexeme}:
  match none:
    case True{}:
      {==}
    case False{}:
      R.Num{v, _, +t} = m
      lower.end.agrees(R.head.is(125, t), R.head.is(44, t), v, t, orig)

def agrees(+s: String) ->
    {R.lex.brace.min(U32.is_eq(R.Num.n(R.num(s)), 0), R.num(s), s) == bounded(s) : R.Lexeme}:
  +n = R.num(s)
  %number.agrees(s) : {R.lex.brace.min(U32.is_eq(R.Num.n(n), 0), n, s) == finish(lower(Bool.not(U32.is_eq(R.Num.n(_), 0)), _), s) : R.Lexeme}
  lower.agrees(U32.is_eq(R.Num.n(n), 0), n, s)
