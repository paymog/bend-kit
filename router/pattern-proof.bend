import Base
import ./router.bend as R
import ./route-proof.bend as Route
import bend-mathlib@0.8.0.0/bool.bend as B

def Names() -> Data: List<&2,String>
def Segments() -> Data: List<&2,R.Segment>

def name.ok(+name: String,+seen: Names) -> Bool:
  Bool.and(R.name.valid(name),Bool.not(R.member(seen,name)))

def step.head(param: Bool,+name: String,+seen: Names) -> Maybe<&2,Names>:
  match param:
    case True{}: Bool.pick(Maybe<&2,Names>,name.ok(name,seen),Some{name <> seen},None{})
    case False{}: Some{seen}

def step(+part: String,+seen: Names) -> Maybe<&2,Names>:
  match part:
    case SNil{}: Some{seen}
    case SCon{Chr{c},t}: step.head(U32.is_eq(c,58),t,seen)

def proceed(next: Maybe<&2,Names>,rest: Names -> Bool) -> Bool:
  match next:
    case None{}: False{}
    case Some{seen}: rest(seen)

def names.ok(parts: Names, +seen: Names) -> Bool:
  match parts:
    case Nil{}: True{}
    case h <> t: proceed(step(h,seen), seen => names.ok(t,seen))

# Condition the state transition on successful parsing of the actual segment.
def Transition(+expected: Maybe<&2,Names>,+seen: Names,seg: Maybe<&2,R.Segment>) -> Data:
  match seg:
    case None{}: Unit
    case Some{x}: {expected == Some{R.pattern.names(x,seen)} : Maybe<&2,Names>}

def transition.param(ok: Bool,+name: String,+seen: Names) ->
  Transition(Bool.pick(Maybe<&2,Names>,ok,Some{name <> seen},None{}),seen,Bool.pick(Maybe<&2,R.Segment>,ok,Some{R.Parameter{name}},None{})):
  match ok:
    case False{}: Unit{}
    case True{}: {==}

def transition.literal(ok: Bool,+lit: String,+seen: Names) ->
  Transition(Some{seen},seen,Bool.pick(Maybe<&2,R.Segment>,ok,Some{R.Literal{lit}},None{})):
  match ok:
    case False{}: Unit{}
    case True{}: {==}

def transition.head(param: Bool,+c: U32,+tail: String,+seen: Names) ->
  Transition(step.head(param,tail,seen),seen,R.pattern.segment.head(param,c,tail,seen)):
  match param:
    case True{}: transition.param(name.ok(tail,seen),tail,seen)
    case False{}:
      +lit = {SCon{Chr{c},tail} : String}
      transition.literal(R.literal.valid(lit),lit,seen)

def transition(+part: String,+seen: Names) -> Transition(step(part,seen),seen,R.pattern.segment(part,seen)):
  match part:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}: transition.head(U32.is_eq(c,58),c,t,seen)

def present.next(+tail: Names,+seen: Names,+acc: Segments,seg: Maybe<&2,R.Segment>) -> Maybe<&2,Segments>:
  do Maybe<&2,Segments>:
    x : R.Segment <- seg
    +part : R.Segment = x
    R.pattern.parts(tail,R.pattern.names(part,seen),part <> acc)

def no.present(e: {False{} == True{} : Bool}) -> Empty:
  B.false_ne_true(e)
def names.next(+part: String,+tail: Names,+seen: Names,+acc: Segments,seg: Maybe<&2,R.Segment>,
  step_eq: Transition(step(part,seen),seen,seg), h: {Route.Present(Segments,present.next(tail,seen,acc,seg)) == True{} : Bool},
  k: @new_seen: Names -> @new_acc: Segments -> {Route.Present(Segments,R.pattern.parts(tail,new_seen,new_acc)) == True{} : Bool} -> {names.ok(tail,new_seen) == True{} : Bool}) ->
  {proceed(step(part,seen),s => names.ok(tail,s)) == True{} : Bool}:
  match seg:
    case None{}: Empty.absurd({proceed(step(part,seen),s => names.ok(tail,s)) == True{} : Bool},no.present(h))
    case Some{+x}:
      +s = R.pattern.names(x,seen)
      %Equal.sym(Maybe<&2,Names>,step(part,seen),Some{s},step_eq) : {proceed(_,s => names.ok(tail,s)) == True{} : Bool}
      k(s,x <> acc,h)

def parts(+xs: Names,+seen: Names,+acc: Segments,h: {Route.Present(Segments,R.pattern.parts(xs,seen,acc)) == True{} : Bool}) -> {names.ok(xs,seen) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case "" <> Nil{}: {==}
    case "" <> x <> t: Empty.absurd({names.ok("" <> x <> t,seen) == True{} : Bool},no.present(h))
    case SCon{+ch,+rest} <> +tail:
      +head : String = SCon{ch,rest}
      names.next(head,tail,seen,acc,R.pattern.segment(head,seen),transition(head,seen),h,(s => a => good => parts(tail,s,a,good)))

def pattern.names.ok(tail: String) -> Bool:
  names.ok(String.split(tail,'/'),Nil{})

def pattern(+tail: String,h: {Route.Present(Segments,R.pattern(SCon{'/',tail})) == True{} : Bool}) -> {pattern.names.ok(tail) == True{} : Bool}:
  match tail:
    case SNil{}: {==}
    case SCon{c,t}: parts(String.split(SCon{c,t},'/'),Nil{},Nil{},h)

def rejected(+tail: String,m: Maybe<&2,Segments>,bad: {pattern.names.ok(tail) == False{} : Bool},
  good: {Route.Present(Segments,m) == True{} : Bool} -> {pattern.names.ok(tail) == True{} : Bool}) ->
  {m == None{} : Maybe<&2,Segments>}:
  match m:
    case None{}: {==}
    case Some{segments}:
      Empty.absurd({Some{segments} == None{} : Maybe<&2,Segments>},no.present(
        Equal.trans(Bool,False{},pattern.names.ok(tail),True{},Equal.sym(Bool,pattern.names.ok(tail),False{},bad),good({==}))))

def reject(+tail: String,bad: {pattern.names.ok(tail) == False{} : Bool}) -> {R.pattern(SCon{'/',tail}) == None{} : Maybe<&2,Segments>}:
  rejected(tail,R.pattern(SCon{'/',tail}),bad,h => pattern(tail,h))
