import Base
import ./template.bend as T

def active_go(rest: List<&2, T.Frame>, top: T.Frame) -> List<&2, String>:
  match rest top:
    case Nil{} _:
      Nil{}
    case Con{p, t} T.Frame{name, inv, nodes}:
      Con{name, active_go(t, p)}

def active(top: T.Frame, rest: List<&2, T.Frame>) -> List<&2, String>:
  active_go(rest, top)

def state(s: T.St) -> Maybe<&2, List<&2, String>>:
  match s:
    case T.SErr{msg}:
      None{}
    case T.SOk{f, rest}:
      Some{active(f, rest)}

def close(name: String, stack: List<&2, String>) -> Maybe<&2, List<&2, String>>:
  match stack:
    case Nil{}:
      None{}
    case Con{k, rest}:
      T.when(Maybe<&2, List<&2, String>>, String.eq(name, k), u => Some{rest}, u => None{})

def update(stack: Maybe<&2, List<&2, String>>, t: T.Tok) -> Maybe<&2, List<&2, String>>:
  match stack:
    case None{}:
      None{}
    case Some{xs}:
      match t:
        case T.TOpen{name}:
          Some{Con{name, xs}}
        case T.TInv{name}:
          Some{Con{name, xs}}
        case T.TClose{name}:
          close(name, xs)
        case T.TBad{msg}:
          None{}
        case _:
          Some{xs}

def scan(ts: List<&2, T.Tok>, stack: Maybe<&2, List<&2, String>>) -> Maybe<&2, List<&2, String>>:
  match ts:
    case Nil{}:
      stack
    case Con{t, rest}:
      scan(rest, update(stack, t))

def balanced(stack: Maybe<&2, List<&2, String>>) -> Bool:
  match stack:
    case Some{Nil{}}:
      True{}
    case _:
      False{}

def syntax(r: Result<&2, &2, String, List<&2, T.Tok>>) -> Bool:
  match r:
    case Fail{msg}:
      False{}
    case Done{ts}:
      balanced(scan(T.std(ts), Some{Nil{}}))

def well_nested(+src: String) -> Bool:
  syntax(T.toks.go(1n+String.length(src), T.lex("{{", "}}", src), Nil{}, T.TDelim{"{{", "}}"}))

def accepted(r: Result<&2, &2, String, List<&2, T.Node>>) -> Bool:
  match r:
    case Fail{msg}:
      False{}
    case Done{nodes}:
      True{}

def add_active(f: T.Frame, n: T.Node, xs: List<&2, T.Frame>) -> {active(T.add(f, n), xs) == active(f, xs) : List<&2, String>}:
  match f xs:
    case _ Nil{}:
      {==}
    case T.Frame{name, inv, body} Con{p, t}:
      {==}

def close_step(b: Bool, +name: String, +k: String, +inv: Bool, +body: List<&2, T.Node>, +p: T.Frame, +ps: List<&2, T.Frame>) ->
    {state(T.close(b, name, T.Frame{k, inv, body}, Con{p, ps})) ==
      T.when(Maybe<&2, List<&2, String>>, b, u => Some{active(p, ps)}, u => None{}) : Maybe<&2, List<&2, String>>}:
  match b:
    case True{}:
      Equal.cong(List<&2, String>, Maybe<&2, List<&2, String>>, ks => Some{ks},
        active(T.add(p, T.NSec{T.path.of(k), inv, List.reverse(&2, T.Node, body)}), ps), active(p, ps),
        add_active(p, T.NSec{T.path.of(k), inv, List.reverse(&2, T.Node, body)}, ps))
    case False{}:
      {==}

def empty_close(b: Bool, +n: String, +f: T.Frame) -> {state(T.close(b, n, f, Nil{})) == None{} : Maybe<&2, List<&2, String>>}:
  match b f:
    case True{} T.Frame{k, inv, body}:
      {==}
    case False{} _:
      {==}

def closed(+n: String, f: T.Frame, xs: List<&2, T.Frame>) ->
    {state(T.close.of(n, f, xs)) == close(n, active(f, xs)) : Maybe<&2, List<&2, String>>}:
  match f xs:
    case T.Frame{+k, +inv, +body} Nil{}:
      empty_close(String.eq(n, k), n, T.Frame{k, inv, body})
    case T.Frame{+k, inv, body} Con{p, ps}:
      close_step(String.eq(n, k), n, k, inv, body, p, ps)

def add_step(+f: T.Frame, +n: T.Node, +xs: List<&2, T.Frame>) ->
    {state(T.SOk{T.add(f, n), xs}) == Some{active(f, xs)} : Maybe<&2, List<&2, String>>}:
  Equal.cong(List<&2, String>, Maybe<&2, List<&2, String>>, ks => Some{ks}, active(T.add(f, n), xs), active(f, xs), add_active(f, n, xs))

def step(+st: T.St, +t: T.Tok) -> {state(T.step(st, t)) == update(state(st), t) : Maybe<&2, List<&2, String>>}:
  match st t:
    case T.SErr{msg} _:
      {==}
    case T.SOk{f, xs} T.TClose{name}:
      closed(name, f, xs)
    case T.SOk{f, xs} T.TLine{}:
      add_step(f, T.NLine{}, xs)
    case T.SOk{f, xs} T.TText{s}:
      add_step(f, T.NText{s}, xs)
    case T.SOk{f, xs} T.TVar{name}:
      add_step(f, T.NVar{T.path.of(name), False{}}, xs)
    case T.SOk{f, xs} T.TRaw{name}:
      add_step(f, T.NVar{T.path.of(name), True{}}, xs)
    case T.SOk{f, xs} T.TPart{name, ind}:
      add_step(f, T.NPart{name, ind}, xs)
    case T.SOk{f, xs} T.TOpen{name}:
      {==}
    case T.SOk{f, xs} T.TInv{name}:
      {==}
    case T.SOk{f, xs} T.TSkip{}:
      {==}
    case T.SOk{f, xs} T.TDelim{o, c}:
      {==}
    case T.SOk{f, xs} T.TBad{msg}:
      {==}

def walk(ts: List<&2, T.Tok>, +st: T.St) ->
    {state(T.tree.go(ts, st)) == scan(ts, state(st)) : Maybe<&2, List<&2, String>>}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      %step(st, t) : {state(T.tree.go(rest, T.step(st, t))) == scan(rest, _) : Maybe<&2, List<&2, String>>}
      walk(rest, T.step(st, t))

def finish(st: T.St) -> {accepted(T.tree.fin(st)) == balanced(state(st)) : Bool}:
  match st:
    case T.SErr{msg}:
      {==}
    case T.SOk{T.Frame{name, inv, body}, Nil{}}:
      {==}
    case T.SOk{T.Frame{name, inv, body}, Con{p, t}}:
      {==}

def parser(r: Result<&2, &2, String, List<&2, T.Tok>>) -> {accepted(T.parse.tree(r)) == syntax(r) : Bool}:
  match r:
    case Fail{msg}:
      {==}
    case Done{+ts}:
      +st : T.St = T.SOk{T.Frame{"", False{}, Nil{}}, Nil{}}
      +out = T.tree.go(T.std(ts), st)
      %walk(T.std(ts), st) : {accepted(T.tree.fin(out)) == balanced(_) : Bool}
      finish(out)

def exact(+src: String) -> {accepted(T.parse(src)) == well_nested(src) : Bool}:
  parser(T.toks.go(1n+String.length(src), T.lex("{{", "}}", src), Nil{}, T.TDelim{"{{", "}}"}))
