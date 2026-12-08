import Base
import ./json.bend as Json

type Span is Data:
  Span{octets: List<&2, U32>, rest: List<&2, U32>}

def Read() -> Data:
  Maybe<&2, Span>

def next(xs: List<&2, U32>, +st: U32) -> U32:
  match xs:
    case Nil{}:
      99
    case c <> t:
      Json.num.trans(st, c)

def valid(xs: List<&2, U32>, +st: U32) -> Data:
  match xs:
    case Nil{}:
      {Json.num.accepts(st) == True{} : Bool}
    case +c <> t:
      Sigma<&2, &2, {U32.is_eq(Json.num.trans(st, c), 99) == False{} : Bool}, h => valid(t, Json.num.trans(st, c))>

def add(+c: U32, r: Read) -> Read:
  match r:
    case None{}:
      None{}
    case Some{Span{s, rest}}:
      Some{Span{c <> s, rest}}

def stop(accept: Bool, rest: List<&2, U32>) -> Read:
  match accept:
    case True{}:
      Some{Span{Nil{}, rest}}
    case False{}:
      None{}

def read.go(xs: List<&2, U32>, +st: U32, done: Bool, +n: U32) -> Read:
  match xs done:
    case Nil{} _:
      stop(Json.num.accepts(st), Nil{})
    case c <> t True{}:
      stop(Json.num.accepts(st), c <> t)
    case c <> +t False{}:
      +m = next(t, n)
      add(c, read.go(t, n, U32.is_eq(m, 99), m))

def read(+xs: List<&2, U32>, +st: U32) -> Read:
  +n = next(xs, st)
  read.go(xs, st, U32.is_eq(n, 99), n)

def joining(xs: List<&2, U32>, rest: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, xs, rest)

# A delimiter does not continue the number at its final DFA state.
def boundary(xs: List<&2, U32>, +st: U32, +rest: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      {99 == next(rest, st) : U32}
    case c <> t:
      boundary(t, Json.num.trans(st, c), rest)

def read.end(+rest: List<&2, U32>, +st: U32, ok: {True{} == Json.num.accepts(st) : Bool}, stop_here: {99 == next(rest, st) : U32}) -> {read(rest, st) == Some{Span{Nil{}, rest}} : Read}:
  match rest:
    case Nil{}:
      %ok : {stop(_, Nil{}) == Some{Span{Nil{}, Nil{}}} : Read}
      {==}
    case c <> t:
      %stop_here : {read.go(c <> t, st, U32.is_eq(_, 99), _) == Some{Span{Nil{}, c <> t}} : Read}
      %ok : {stop(_, c <> t) == Some{Span{Nil{}, c <> t}} : Read}
      {==}

def read.step(+c: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +st: U32, +n: U32, en: {n == Json.num.trans(st, c) : U32}, ok: {False{} == U32.is_eq(n, 99) : Bool}, tail: {Some{Span{xs, rest}} == read(joining(xs, rest), n) : Read}) -> {read(joining(c <> xs, rest), st) == Some{Span{c <> xs, rest}} : Read}:
  %en : {read.go(c <> joining(xs, rest), st, U32.is_eq(_, 99), _) == Some{Span{c <> xs, rest}} : Read}
  %ok : {read.go(c <> joining(xs, rest), st, _, n) == Some{Span{c <> xs, rest}} : Read}
  %tail : {add(c, _) == Some{Span{c <> xs, rest}} : Read}
  {==}

def roundtrip(+xs: List<&2, U32>, +st: U32, +rest: List<&2, U32>, h: valid(xs, st), end: boundary(xs, st, rest)) -> {read(joining(xs, rest), st) == Some{Span{xs, rest}} : Read}:
  match xs:
    case Nil{}:
      read.end(rest, st, Equal.sym(Bool, Json.num.accepts(st), True{}, h), end)
    case +c <> +t:
      match h:
        case Tuple{ok, more}:
          +n = Json.num.trans(st, c)
          read.step(c, t, rest, st, n, {==}, Equal.sym(Bool, U32.is_eq(n, 99), False{}, ok), Equal.sym(Read, read(joining(t, rest), n), Some{Span{t, rest}}, roundtrip(t, n, rest, more, end)))

type Delimiter is Data:
  AtEof{}
  AtComma{rest: List<&2, U32>}
  AtBracket{rest: List<&2, U32>}
  AtBrace{rest: List<&2, U32>}

def delimiter(d: Delimiter) -> List<&2, U32>:
  match d:
    case AtEof{}:
      Nil{}
    case AtComma{rest}:
      44 <> rest
    case AtBracket{rest}:
      93 <> rest
    case AtBrace{rest}:
      125 <> rest

def pick.same(b: Bool) -> {99 == Bool.pick(U32, b, 99, 99) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# One non-number byte gives the stop state in every DFA branch.
def stop.picks(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool) -> {99 == Bool.pick(U32, a, 99, Bool.pick(U32, b, 99, Bool.pick(U32, c, 99, Bool.pick(U32, d, 99, Bool.pick(U32, e, 99, Bool.pick(U32, f, 99, 99)))))) : U32}:
  %pick.same(f) : {99 == Bool.pick(U32, a, 99, Bool.pick(U32, b, 99, Bool.pick(U32, c, 99, Bool.pick(U32, d, 99, Bool.pick(U32, e, 99, _))))) : U32}
  %pick.same(e) : {99 == Bool.pick(U32, a, 99, Bool.pick(U32, b, 99, Bool.pick(U32, c, 99, Bool.pick(U32, d, 99, _)))) : U32}
  %pick.same(d) : {99 == Bool.pick(U32, a, 99, Bool.pick(U32, b, 99, Bool.pick(U32, c, 99, _))) : U32}
  %pick.same(c) : {99 == Bool.pick(U32, a, 99, Bool.pick(U32, b, 99, _)) : U32}
  %pick.same(b) : {99 == Bool.pick(U32, a, 99, _) : U32}
  pick.same(a)

def stop.delimiter(d: Delimiter, +st: U32) -> {99 == next(delimiter(d), st) : U32}:
  match d:
    case AtEof{}:
      {==}
    case AtComma{tail}:
      stop.picks(U32.is_eq(st, 0), U32.is_eq(st, 1), U32.is_eq(st, 2) || U32.is_eq(st, 3), U32.is_eq(st, 4) || U32.is_eq(st, 5), U32.is_eq(st, 6), U32.is_eq(st, 7) || U32.is_eq(st, 8))
    case AtBracket{tail}:
      stop.picks(U32.is_eq(st, 0), U32.is_eq(st, 1), U32.is_eq(st, 2) || U32.is_eq(st, 3), U32.is_eq(st, 4) || U32.is_eq(st, 5), U32.is_eq(st, 6), U32.is_eq(st, 7) || U32.is_eq(st, 8))
    case AtBrace{tail}:
      stop.picks(U32.is_eq(st, 0), U32.is_eq(st, 1), U32.is_eq(st, 2) || U32.is_eq(st, 3), U32.is_eq(st, 4) || U32.is_eq(st, 5), U32.is_eq(st, 6), U32.is_eq(st, 7) || U32.is_eq(st, 8))

def boundary.delimiter(xs: List<&2, U32>, +st: U32, +d: Delimiter) -> boundary(xs, st, delimiter(d)):
  match xs:
    case Nil{}:
      stop.delimiter(d, st)
    case c <> t:
      boundary.delimiter(t, Json.num.trans(st, c), d)
