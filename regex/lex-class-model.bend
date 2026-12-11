import Base
import ./regex.bend as R
import ./lex-escape-model.bend as E

type Piece is Data:
  Member{pieces: List<&2, R.Item>, rest: String}
  Closing{pieces: List<&2, R.Item>, rest: String}
  Invalid{}

def ranges(ok: Bool, lo: U32, hi: U32, t: String) -> Piece:
  match ok:
    case True{}:
      Member{[R.Rng{lo, hi}], t}
    case False{}:
      Invalid{}

def escaped.hi(e: R.Esc, +lo: U32) -> Piece:
  match e:
    case R.EPoint{+hi, t}:
      ranges(U32.is_le(lo, hi), lo, hi, t)
    case _:
      Invalid{}

def endpoint(closing: Bool, escape: Bool, +lo: U32, +hi: U32, t: String) -> Piece:
  match closing escape:
    case True{} _:
      Closing{[R.Rng{45, 45}, R.Rng{lo, lo}], t}
    case False{} True{}:
      escaped.hi(E.escape(False{}, t), lo)
    case False{} False{}:
      ranges(U32.is_le(lo, hi), lo, hi, t)

def range.or.point(dash: Bool, +lo: U32, t: String) -> Piece:
  match dash t:
    case True{} SCon{_, SCon{Chr{+hi}, u}}:
      endpoint(U32.is_eq(93, hi), U32.is_eq(92, hi), lo, hi, u)
    case _ t:
      Member{[R.Rng{lo, lo}], t}

def point(+lo: U32, +t: String) -> Piece:
  range.or.point(R.head.is(45, t), lo, t)

def escaped(e: R.Esc) -> Piece:
  match e:
    case R.EPoint{lo, t}:
      point(lo, t)
    case R.EItems{items, t}:
      Member{items, t}
    case _:
      Invalid{}

# The reserved POSIX spelling is ':' '^'? [a-z]* ':]'.
def name(s: String, end: Bool, lower: Bool) -> Bool:
  match s end lower:
    case _ _ False{}:
      False{}
    case _ True{} True{}:
      True{}
    case SNil{} False{} True{}:
      False{}
    case SCon{Chr{+c}, +t} False{} True{}:
      name(t, String.starts_with(t, ":]"), U32.is_le(97, c) && U32.is_le(c, 122))

def reserved.tail(colon: Bool, caret: Bool, +t: String) -> Bool:
  match colon caret:
    case False{} _:
      False{}
    case True{} True{}:
      +body = String.drop(t, 1n)
      name(body, String.starts_with(body, ":]"), True{})
    case True{} False{}:
      name(t, String.starts_with(t, ":]"), True{})

def reserved(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{Chr{c}, +t}:
      reserved.tail(U32.is_eq(58, c), R.head.is(94, t), t)

def opening(reserved: Bool, t: String) -> Piece:
  match reserved:
    case True{}:
      Invalid{}
    case False{}:
      point(91, t)

def member(end: Bool, slash: Bool, open: Bool, fold: Bool, c: U32, +t: String, first: Bool) -> Piece:
  match end slash open first:
    case True{} _ _ False{}:
      Closing{Nil{}, t}
    case True{} _ _ True{}:
      point(93, t)
    case False{} True{} _ _:
      escaped(E.escape(fold, t))
    case False{} False{} True{} _:
      opening(reserved(t), t)
    case False{} False{} False{} _:
      point(c, t)

def piece(fold: Bool, s: String, first: Bool) -> Piece:
  match s:
    case SNil{}:
      Invalid{}
    case SCon{Chr{+c}, t}:
      member(U32.is_eq(93, c), U32.is_eq(92, c), U32.is_eq(91, c), fold, c, t, first)

def step(p: Piece, items: List<&2, R.Item>) -> R.Cs:
  match p:
    case Member{used, t}:
      R.CsGo{t, False{}, List.append(&2, R.Item, used, items)}
    case Closing{used, t}:
      R.CsDone{List.append(&2, R.Item, used, items), t}
    case Invalid{}:
      R.CsFail{}

def run(f: Nat, +fold: Bool, st: R.Cs) -> R.Cs:
  match f st:
    case 0n _:
      R.CsFail{}
    case 1n+k R.CsGo{s, first, items}:
      run(k, fold, step(piece(fold, s, first), items))
    case 1n+_ R.CsDone{xs, t}:
      R.CsDone{xs, t}
    case 1n+_ R.CsFail{}:
      R.CsFail{}

def body(+s: String, fold: Bool) -> R.Cs:
  run(Nat.add(String.length(s), 1n), fold, R.CsGo{s, True{}, Nil{}})

def range.agrees(ok: Bool, lo: U32, hi: U32, t: String, xs: List<&2, R.Item>) ->
    {R.class.range(ok, lo, hi, t, xs) == step(ranges(ok, lo, hi, t), xs) : R.Cs}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def hi.agrees(e: R.Esc, +lo: U32, +xs: List<&2, R.Item>) -> {R.class.hi(e, lo, xs) == step(escaped.hi(e, lo), xs) : R.Cs}:
  match e:
    case R.EPoint{+hi, t}:
      range.agrees(U32.is_le(lo, hi), lo, hi, t, xs)
    case R.EItems{_, _}:
      {==}
    case R.EAssert{_, _}:
      {==}
    case R.EBad{}:
      {==}

def end.agrees(close: Bool, escape: Bool, +lo: U32, +hi: U32, +t: String, +xs: List<&2, R.Item>) ->
    {R.class.end(close, escape, lo, hi, t, xs) == step(endpoint(close, escape, lo, hi, t), xs) : R.Cs}:
  match close escape:
    case True{} _:
      {==}
    case False{} True{}:
      %E.agrees(t, False{}) : {R.class.hi(R.esc(False{}, t), lo, xs) == step(escaped.hi(_, lo), xs) : R.Cs}
      hi.agrees(R.esc(False{}, t), lo, xs)
    case False{} False{}:
      range.agrees(U32.is_le(lo, hi), lo, hi, t, xs)

def dash.agrees(dash: Bool, +lo: U32, +t: String, +xs: List<&2, R.Item>) ->
    {R.class.dash(dash, lo, t, xs) == step(range.or.point(dash, lo, t), xs) : R.Cs}:
  match dash t:
    case True{} SCon{_, SCon{Chr{+hi}, u}}:
      end.agrees(U32.is_eq(93, hi), U32.is_eq(92, hi), lo, hi, u, xs)
    case True{} SNil{}:
      {==}
    case True{} SCon{_, SNil{}}:
      {==}
    case False{} _:
      {==}

def point.agrees(+lo: U32, +t: String, xs: List<&2, R.Item>) -> {R.class.lo(lo, t, xs) == step(point(lo, t), xs) : R.Cs}:
  dash.agrees(R.head.is(45, t), lo, t, xs)

def escaped.agrees(e: R.Esc, +xs: List<&2, R.Item>) -> {R.class.esc(e, xs) == step(escaped(e), xs) : R.Cs}:
  match e:
    case R.EPoint{lo, t}:
      point.agrees(lo, t, xs)
    case R.EItems{_, _}:
      {==}
    case R.EAssert{_, _}:
      {==}
    case R.EBad{}:
      {==}

def name.agrees(s: String, end: Bool, alpha: Bool) ->
    {R.class.posix.go(s, end, alpha) == name(s, end, alpha) : Bool}:
  match s end alpha:
    case _ _ False{}:
      {==}
    case _ True{} True{}:
      {==}
    case SNil{} False{} True{}:
      {==}
    case SCon{Chr{+c}, +t} False{} True{}:
      name.agrees(t, String.starts_with(t, ":]"), U32.is_le(97, c) && U32.is_le(c, 122))

def reserved.tail.agrees(colon: Bool, caret: Bool, +t: String) ->
    {R.class.posix.body(colon, caret, t) == reserved.tail(colon, caret, t) : Bool}:
  match colon caret:
    case False{} _:
      {==}
    case True{} True{}:
      +body = String.drop(t, 1n)
      name.agrees(body, String.starts_with(body, ":]"), True{})
    case True{} False{}:
      name.agrees(t, String.starts_with(t, ":]"), True{})

def reserved.agrees(s: String) -> {R.class.posix(s) == reserved(s) : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, +t}:
      reserved.tail.agrees(U32.is_eq(58, c), R.head.is(94, t), t)

def opening.agrees(reserved: Bool, +t: String, +xs: List<&2, R.Item>) ->
    {R.class.open(reserved, t, xs) == step(opening(reserved, t), xs) : R.Cs}:
  match reserved:
    case True{}:
      {==}
    case False{}:
      point.agrees(91, t, xs)

def member.agrees(close: Bool, escape: Bool, open: Bool, +fold: Bool, +c: U32, +t: String, first: Bool, +xs: List<&2, R.Item>) ->
    {R.class.member(close, escape, open, fold, c, t, first, xs) == step(member(close, escape, open, fold, c, t, first), xs) : R.Cs}:
  match close escape open first:
    case True{} _ _ True{}:
      point.agrees(93, t, xs)
    case True{} _ _ False{}:
      {==}
    case False{} True{} _ _:
      %E.agrees(t, fold) : {R.class.esc(R.esc(fold, t), xs) == step(escaped(_), xs) : R.Cs}
      escaped.agrees(R.esc(fold, t), xs)
    case False{} False{} True{} _:
      %reserved.agrees(t) : {R.class.open(R.class.posix(t), t, xs) == step(opening(_, t), xs) : R.Cs}
      opening.agrees(R.class.posix(t), t, xs)
    case False{} False{} False{} _:
      point.agrees(c, t, xs)

def step.agrees(s: String, +fold: Bool, +first: Bool, +xs: List<&2, R.Item>) ->
    {R.class.step(fold, s, first, xs) == step(piece(fold, s, first), xs) : R.Cs}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      member.agrees(U32.is_eq(93, c), U32.is_eq(92, c), U32.is_eq(91, c), fold, c, t, first, xs)

def run.agrees(f: Nat, +fold: Bool, +st: R.Cs) -> {R.class.run(f, fold, st) == run(f, fold, st) : R.Cs}:
  match f st:
    case 0n _:
      {==}
    case 1n+ +k R.CsGo{+s, +first, +xs}:
      %Equal.sym(R.Cs, R.class.step(fold, s, first, xs), step(piece(fold, s, first), xs), step.agrees(s, fold, first, xs)) :
        {R.class.run(k, fold, _) == run(k, fold, step(piece(fold, s, first), xs)) : R.Cs}
      run.agrees(k, fold, step(piece(fold, s, first), xs))
    case 1n+_ R.CsDone{_, _}:
      {==}
    case 1n+_ R.CsFail{}:
      {==}

def agrees(+s: String, +fold: Bool) -> {R.class(fold, s, True{}) == body(s, fold) : R.Cs}:
  run.agrees(Nat.add(String.length(s), 1n), fold, R.CsGo{s, True{}, Nil{}})
