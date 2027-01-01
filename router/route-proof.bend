import Base
import ./router.bend as R
import ./target.bend as T
import ../bytes/decimal-proof.bend as D
import bend-mathlib@0.8.0.0/bool.bend as B

def order.eq(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      Empty.absurd({LT{} == EQ{} : Cmp}, B.false_ne_true()(h))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({GT{} == EQ{} : Cmp}, B.false_ne_true()(h))

def order.refl(+s: String) -> {String.order(s, s) == EQ{} : Cmp}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      %Equal.sym(Cmp, U32.cmp(c, c), EQ{}, order.eq(U32.cmp(c, c), D.eq_refl(c))) : {String.order.go(t, t, _) == EQ{} : Cmp}
      order.refl(t)

def text.refl(+s: String) -> {String.eq(s, s) == True{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), String.order(s, s), EQ{}, order.refl(s))

type Binding is Data:
  Binding{name: String, value: String}

def Bindings() -> Data: List<&2,Binding>
def Captures() -> Data: Map<&2,String>

def prepend(+b: Binding, m: Maybe<&2,Bindings>) -> Maybe<&2,Bindings>:
  match m:
    case None{}: None{}
    case Some{xs}: Some{b <> xs}

def gate(ok: Bool, rest: Maybe<&2,Bindings>) -> Maybe<&2,Bindings>:
  match ok:
    case False{}: None{}
    case True{}: rest

# Match the decoded segments and record the name/value pairs in path order.
def bindings(pat: List<&2,R.Segment>, path: List<&2,String>) -> Maybe<&2,Bindings>:
  match pat path:
    case Nil{} Nil{}: Some{Nil{}}
    case R.Literal{p} <> ps g <> gs:
      gate(String.eq(p,g),bindings(ps,gs))
    case R.Parameter{name} <> ps +g <> gs:
      gate(Bool.not(String.is_empty(g)),prepend(Binding{name,g},bindings(ps,gs)))
    case _ _: None{}

def insert(xs: Bindings, acc: Captures) -> Captures:
  match xs:
    case Nil{}: acc
    case Binding{name,value} <> t: insert(t,Map.set(&2,String,acc,name,value))

def result(m: Maybe<&2,Bindings>) -> Maybe<&2,Captures>:
  match m:
    case None{}: None{}
    case Some{xs}: Some{insert(xs,Map.new(&2,String))}

def Present(-A: Data,m: Maybe<&2,A>) -> Bool:
  match m:
    case None{}: False{}
    case Some{x}: True{}

def prepend.present(b: Binding,m: Maybe<&2,Bindings>) -> {Present(Bindings,prepend(b,m)) == Present(Bindings,m) : Bool}:
  match m:
    case None{}: {==}
    case Some{xs}: {==}

def matches.gate(ok: Bool,+pat: List<&2,R.Segment>,+path: List<&2,String>,+m: Maybe<&2,Bindings>,
  e: {R.matches(pat,path) == Present(Bindings,m) : Bool}) ->
  {R.matches.go(pat,ok,path) == Present(Bindings,gate(ok,m)) : Bool}:
  match ok:
    case False{}:
      match pat:
        case Nil{}: {==}
        case R.Literal{x} <> t: {==}
        case R.Parameter{x} <> t: {==}
    case True{}: e

def matches.param(+pat: List<&2,R.Segment>,+path: List<&2,String>,+name: String,+got: String,
  e: {R.matches(pat,path) == Present(Bindings,bindings(pat,path)) : Bool}) ->
  {R.matches(R.Parameter{name} <> pat,got <> path) == Present(Bindings,bindings(R.Parameter{name} <> pat,got <> path)) : Bool}:
  +m = bindings(pat,path)
  +b : Binding = Binding{name,got}
  matches.gate(Bool.not(String.is_empty(got)),pat,path,prepend(b,m),
    Equal.trans(Bool,R.matches(pat,path),Present(Bindings,m),Present(Bindings,prepend(b,m)),e,
      Equal.sym(Bool,Present(Bindings,prepend(b,m)),Present(Bindings,m),prepend.present(b,m))))

def matches(+pat: List<&2,R.Segment>,+path: List<&2,String>) -> {R.matches(pat,path) == Present(Bindings,bindings(pat,path)) : Bool}:
  match pat path:
    case Nil{} Nil{}: {==}
    case R.Literal{+p} <> +ps +g <> +gs:
      matches.gate(String.eq(p,g),ps,gs,bindings(ps,gs),matches(ps,gs))
    case R.Parameter{+name} <> +ps +g <> +gs:
      matches.param(ps,gs,name,g,matches(ps,gs))
    case Nil{} g <> gs: {==}
    case R.Literal{p} <> ps Nil{}: {==}
    case R.Parameter{name} <> ps Nil{}: {==}

def CaptureOf(m: Maybe<&2,Bindings>,+got: Captures,+old: Captures) -> Data:
  match m:
    case None{}: Unit
    case Some{bs}: {got == insert(bs,old) : Captures}

def capture.prepend(+name: String,+value: String,+m: Maybe<&2,Bindings>,+got: Captures,+old: Captures,
  h: CaptureOf(m,got,Map.set(&2,String,old,name,value))) -> CaptureOf(prepend(Binding{name,value},m),got,old):
  match m:
    case None{}: h
    case Some{bs}: h

def capture.gate(ok: Bool,+m: Maybe<&2,Bindings>,+got: Captures,+old: Captures,
  h: CaptureOf(m,got,old)) -> CaptureOf(gate(ok,m),got,old):
  match ok:
    case False{}: Unit{}
    case True{}: h

def capture(+pat: List<&2,R.Segment>,+path: List<&2,String>,+old: Captures) -> CaptureOf(bindings(pat,path),R.capture(pat,path,old),old):
  match pat path:
    case Nil{} Nil{}: {==}
    case R.Literal{+p} <> +ps +g <> +gs:
      capture.gate(String.eq(p,g),bindings(ps,gs),R.capture(ps,gs,old),old,capture(ps,gs,old))
    case R.Parameter{+name} <> +ps +g <> +gs:
      +m = bindings(ps,gs)
      +next = Map.set(&2,String,old,name,g)
      +got = R.capture(ps,gs,next)
      capture.gate(Bool.not(String.is_empty(g)),prepend(Binding{name,g},m),got,old,
        capture.prepend(name,g,m,got,old,capture(ps,gs,next)))
    case Nil{} g <> gs: Unit{}
    case R.Literal{p} <> ps Nil{}: Unit{}
    case R.Parameter{name} <> ps Nil{}: Unit{}

def matched(+pat: List<&2,R.Segment>,+path: List<&2,String>,m: Maybe<&2,Bindings>, h: CaptureOf(m,R.capture(pat,path,Map.new(&2,String)),Map.new(&2,String))) ->
  {R.route.match(Present(Bindings,m),pat,path) == result(m) : Maybe<&2,Captures>}:
  match m:
    case None{}: {==}
    case Some{bs}:
      Equal.cong(Captures,Maybe<&2,Captures>,m => Some{m},R.capture(pat,path,Map.new(&2,String)),insert(bs,Map.new(&2,String)),h)

def at.path(+pat: List<&2,R.Segment>,+path: List<&2,String>) -> {R.route.path(False{},pat,path) == result(bindings(pat,path)) : Maybe<&2,Captures>}:
  %Equal.sym(Bool,R.matches(pat,path),Present(Bindings,bindings(pat,path)),matches(pat,path)) : {R.route.match(_,pat,path) == result(bindings(pat,path)) : Maybe<&2,Captures>}
  matched(pat,path,bindings(pat,path),capture(pat,path,Map.new(&2,String)))

def expected.target(parsed: Maybe<&2,T.Target>,pat: List<&2,R.Segment>) -> Maybe<&2,Bindings>:
  match parsed:
    case None{}: None{}
    case Some{T.Target{path,query,authority,star}}:
      match star:
        case True{}: None{}
        case False{}: bindings(pat,path)

def expected.pattern(pat: Maybe<&2,List<&2,R.Segment>>, target: Maybe<&2,T.Target>) -> Maybe<&2,Bindings>:
  match pat:
    case None{}: None{}
    case Some{segments}: expected.target(target,segments)

def expected.if(ok: Bool,+method: String,+pattern: String,+path: String) -> Maybe<&2,Bindings>:
  match ok:
    case False{}: None{}
    case True{}: expected.pattern(R.pattern(pattern),T.parse(path,method))

def expected(+want: String,+method: String,+pattern: String,+path: String) -> Maybe<&2,Bindings>:
  expected.if(String.eq(want,method),method,pattern,path)

def target(+parsed: Maybe<&2,T.Target>,+pat: List<&2,R.Segment>) -> {R.route.target(parsed,pat) == result(expected.target(parsed,pat)) : Maybe<&2,Captures>}:
  match parsed:
    case None{}: {==}
    case Some{T.Target{path,query,authority,star}}:
      match star:
        case True{}: {==}
        case False{}: at.path(pat,path)

def pattern(+pat: Maybe<&2,List<&2,R.Segment>>,+path: String,+method: String) -> {R.route.pattern(pat,path,method) == result(expected.pattern(pat,T.parse(path,method))) : Maybe<&2,Captures>}:
  match pat:
    case None{}: {==}
    case Some{segments}: target(T.parse(path,method),segments)

def route.if(ok: Bool,+method: String,+p: String,+path: String) -> {R.route.method(ok,p,path,method) == result(expected.if(ok,method,p,path)) : Maybe<&2,Captures>}:
  match ok:
    case False{}: {==}
    case True{}: pattern(R.pattern(p),path,method)

def route(+want: String,+method: String,+p: String,+path: String) -> {R.route(want,method,p,path) == result(expected(want,method,p,path)) : Maybe<&2,Captures>}:
  route.if(String.eq(want,method),method,p,path)

def present(m: Maybe<&2,Bindings>) -> {Present(Captures,result(m)) == Present(Bindings,m) : Bool}:
  match m:
    case None{}: {==}
    case Some{xs}: {==}

def admits(+want: String,+method: String,+p: String,+path: String) -> {Present(Captures,R.route(want,method,p,path)) == Present(Bindings,expected(want,method,p,path)) : Bool}:
  %Equal.sym(Maybe<&2,Captures>,R.route(want,method,p,path),result(expected(want,method,p,path)),route(want,method,p,path)) : {Present(Captures,_) == Present(Bindings,expected(want,method,p,path)) : Bool}
  present(expected(want,method,p,path))

def literals(xs: List<&2,String>) -> List<&2,R.Segment>:
  match xs:
    case Nil{}: Nil{}
    case h <> t: R.Literal{h} <> literals(t)

def literal.bindings(+xs: List<&2,String>) -> {bindings(literals(xs),xs) == Some{Nil{}} : Maybe<&2,Bindings>}:
  match xs:
    case Nil{}: {==}
    case +h <> +t:
      %Equal.sym(Bool,String.eq(h,h),True{},text.refl(h)) : {gate(_,bindings(literals(t),t)) == Some{Nil{}} : Maybe<&2,Bindings>}
      literal.bindings(t)

def literal.route(+method: String,+pattern_text: String,+path: String,+xs: List<&2,String>,+query: List<&2,T.Query>,+authority: Maybe<&2,String>,
  p: {R.pattern(pattern_text) == Some{literals(xs)} : Maybe<&2,List<&2,R.Segment>>},
  t: {T.parse(path,method) == Some{T.Target{xs,query,authority,False{}}} : Maybe<&2,T.Target>}) ->
  {R.route(method,method,pattern_text,path) == Some{Map.new(&2,String)} : Maybe<&2,Captures>}:
  +m = expected(method,method,pattern_text,path)
  %Equal.sym(Maybe<&2,Captures>,R.route(method,method,pattern_text,path),result(m),route(method,method,pattern_text,path)) : {_ == Some{Map.new(&2,String)} : Maybe<&2,Captures>}
  %Equal.sym(Bool,String.eq(method,method),True{},text.refl(method)) : {result(expected.if(_,method,pattern_text,path)) == Some{Map.new(&2,String)} : Maybe<&2,Captures>}
  %Equal.sym(Maybe<&2,List<&2,R.Segment>>,R.pattern(pattern_text),Some{literals(xs)},p) : {result(expected.pattern(_,T.parse(path,method))) == Some{Map.new(&2,String)} : Maybe<&2,Captures>}
  %Equal.sym(Maybe<&2,T.Target>,T.parse(path,method),Some{T.Target{xs,query,authority,False{}}},t) : {result(expected.target(_,literals(xs))) == Some{Map.new(&2,String)} : Maybe<&2,Captures>}
  Equal.cong(Maybe<&2,Bindings>,Maybe<&2,Captures>,result,bindings(literals(xs),xs),Some{Nil{}},literal.bindings(xs))
