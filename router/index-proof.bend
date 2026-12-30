import Base
import ./router.bend as R
import ./target.bend as T
import ../text/patch-aligned-proof.bend as Text
import ../lemmas/perfect.bend as P

# The former left-to-right scan, including its tie rule and initial winner.
def step(~A: Data, matched: Bool, candidate: R.Path<A>, best: Maybe<&2,R.Path<A>>) -> Maybe<&2,R.Path<A>>:
  match matched:
    case False{}: best
    case True{}: R.best.pick(~A,best,candidate)

def scan(~A: Data, paths: List<&2,R.Path<A>>, +got: List<&2,String>, acc: Maybe<&2,R.Path<A>>) -> Maybe<&2,R.Path<A>>:
  match paths:
    case Nil{}: acc
    case R.Path{+ss,hs,gs,allowed} <> t:
      scan(~A,t,got,step(~A,R.matches(ss,got),R.Path{ss,hs,gs,allowed},acc))

def same(+s: R.Segment, +x: R.Segment, +h: String, eq: {R.edge.same(s,x) == True{} : Bool}) ->
  {R.accepts(s,h) == R.accepts(x,h) : Bool}:
  match s x:
    case R.Literal{+a} R.Literal{+b}: Equal.cong(String,Bool,v => String.eq(v,h),a,b,Text.string_true(a,b,eq))
    case R.Parameter{a} R.Parameter{b}: {==}
    case R.Parameter{a} R.Literal{b}: Empty.absurd({R.accepts(R.Parameter{a},h) == R.accepts(R.Literal{b},h) : Bool},P.ft(eq))
    case R.Literal{a} R.Parameter{b}: Empty.absurd({R.accepts(R.Literal{a},h) == R.accepts(R.Parameter{b},h) : Bool},P.ft(eq))

def rebuild(~A: Data, s: R.Segment, +parts: R.Split<A>) -> R.Index<A>:
  R.Fork{s,R.kids(~A,parts),R.siblings(~A,parts)}

# A split either reuses an equivalent edge or adds an empty subtree.
def branch(~A: Data, +eq: Bool, +s: R.Segment, +x: R.Segment, +kids: R.Index<A>, +rest: R.Index<A>,
  +got: List<&2,String>, +a: Maybe<&2,R.Path<A>>, e: {R.edge.same(s,x) == eq : Bool}) ->
  {R.lookup(~A,rebuild(~A,s,R.index.branch(~A,eq,x,kids,rest)),True{},got,a) ==
   R.lookup(~A,R.Fork{x,kids,rest},True{},got,a) : Maybe<&2,R.Path<A>>}:
  match eq got:
    case False{} Nil{}: {==}
    case False{} h <> t: {==}
    case True{} Nil{}: {==}
    case True{} +h <> +t:
      Equal.cong(Bool,Maybe<&2,R.Path<A>>,ok => R.lookup(~A,rest,True{},h <> t,R.lookup(~A,kids,ok,t,a)),
        R.accepts(s,h),R.accepts(x,h),same(s,x,h,e))

def split(~A: Data, +tree: R.Index<A>, +s: R.Segment, +got: List<&2,String>, +a: Maybe<&2,R.Path<A>>) ->
  {R.lookup(~A,rebuild(~A,s,R.index.split(~A,tree,s)),True{},got,a) == R.lookup(~A,tree,True{},got,a) : Maybe<&2,R.Path<A>>}:
  match tree:
    case R.Empty{}:
      match got:
        case Nil{}: {==}
        case h <> t: {==}
    case R.End{p,rest}:
      match got:
        case Nil{}: {==}
        case h <> t: {==}
    case R.Fork{+x,+kids,+rest}:
      branch(~A,R.edge.same(s,x),s,x,kids,rest,got,a,{==})

def skip(~A: Data, tree: R.Index<A>, +got: List<&2,String>, +a: Maybe<&2,R.Path<A>>) ->
  {R.lookup(~A,tree,False{},got,a) == a : Maybe<&2,R.Path<A>>}:
  match tree:
    case R.Empty{}: {==}
    case R.End{p,rest}: {==}
    case R.Fork{s,kids,rest}: {==}

# Inserting one path at the front is one scan step before the old tree.
def add(~A: Data, +ss: List<&2,R.Segment>, +tree: R.Index<A>, +p: R.Path<A>, +ok: Bool,
  +got: List<&2,String>, +a: Maybe<&2,R.Path<A>>) ->
  {R.lookup(~A,R.index.add(~A,ss,tree,p),ok,got,a) ==
   R.lookup(~A,tree,ok,got,step(~A,R.matches.go(ss,ok,got),p,a)) : Maybe<&2,R.Path<A>>}:
  match ss:
    case Nil{}:
      match ok got:
        case False{} _: Equal.sym(Maybe<&2,R.Path<A>>,R.lookup(~A,tree,False{},got,a),a,skip(~A,tree,got,a))
        case True{} Nil{}: {==}
        case True{} h <> t: {==}
    case +s <> +ss:
      match ok got:
        case False{} _: Equal.sym(Maybe<&2,R.Path<A>>,R.lookup(~A,tree,False{},got,a),a,skip(~A,tree,got,a))
        case True{} Nil{}: split(~A,tree,s,Nil{},a)
        case True{} +h <> +t:
          +parts = R.index.split(~A,tree,s)
          +kids = R.kids(~A,parts)
          +rest = R.siblings(~A,parts)
          +pass = R.accepts(s,h)
          +next = step(~A,R.matches.go(ss,pass,t),p,a)
          Equal.trans(Maybe<&2,R.Path<A>>,
            R.lookup(~A,rest,True{},h <> t,R.lookup(~A,R.index.add(~A,ss,kids,p),pass,t,a)),
            R.lookup(~A,rest,True{},h <> t,R.lookup(~A,kids,pass,t,next)),R.lookup(~A,tree,True{},h <> t,next),
            Equal.cong(Maybe<&2,R.Path<A>>,Maybe<&2,R.Path<A>>,v => R.lookup(~A,rest,True{},h <> t,v),
              R.lookup(~A,R.index.add(~A,ss,kids,p),pass,t,a),R.lookup(~A,kids,pass,t,next),add(~A,ss,kids,p,pass,t,a)),
            split(~A,tree,s,h <> t,next))

def lookup(~A: Data, +paths: List<&2,R.Path<A>>, +got: List<&2,String>, +a: Maybe<&2,R.Path<A>>) ->
  {R.lookup(~A,R.index(~A,paths),True{},got,a) == scan(~A,paths,got,a) : Maybe<&2,R.Path<A>>}:
  match paths:
    case Nil{}: {==}
    case R.Path{+ss,+hs,+gs,+allowed} <> +t:
      +p : R.Path<A> = R.Path{ss,hs,gs,allowed}
      +next = step(~A,R.matches(ss,got),p,a)
      Equal.trans(Maybe<&2,R.Path<A>>,R.lookup(~A,R.index.add(~A,ss,R.index(~A,t),p),True{},got,a),
        R.lookup(~A,R.index(~A,t),True{},got,next),scan(~A,t,got,next),
        add(~A,ss,R.index(~A,t),p,True{},got,a),lookup(~A,t,got,next))

# Keep parsing, method selection, and errors common. Compare the complete
# resolution, including captures and Allow, not merely the presence of a hit.
def linear(~A: Data, parsed: Maybe<&2,T.Target>, paths: List<&2,R.Path<A>>, allowed: String, method: String) ->
  Result<&2,&2,R.Error,R.Resolved<A>>:
  match parsed:
    case None{}: Fail{R.BadTarget{}}
    case Some{T.Target{ss,q,auth,True{}}}:
      Done{R.Resolved{T.Target{ss,q,auth,True{}},R.Options{Nil{},allowed}}}
    case Some{T.Target{+ss,q,auth,False{}}}:
      Done{R.Resolved{T.Target{ss,q,auth,False{}},R.choose.path(~A,scan(~A,paths,ss,None{}),method,ss)}}

def target(~A: Data, +parsed: Maybe<&2,T.Target>, +paths: List<&2,R.Path<A>>, +allowed: String, +method: String) ->
  {R.resolve.target(~A,parsed,R.Table{paths,R.index(~A,paths),allowed},method) ==
   linear(~A,parsed,paths,allowed,method) : Result<&2,&2,R.Error,R.Resolved<A>>}:
  match parsed:
    case None{}: {==}
    case Some{T.Target{ss,q,auth,True{}}}: {==}
    case Some{T.Target{+ss,+q,+auth,False{}}}:
      Equal.cong(Maybe<&2,R.Path<A>>,Result<&2,&2,R.Error,R.Resolved<A>>,
        hit => Done{R.Resolved{T.Target{ss,q,auth,False{}},R.choose.path(~A,hit,method,ss)}},
        R.lookup(~A,R.index(~A,paths),True{},ss,None{}),scan(~A,paths,ss,None{}),lookup(~A,paths,ss,None{}))

def run(~A: Data, result: Result<&2,&2,R.Error,R.Table<A>>, method: String, raw: String) -> Result<&2,&2,R.Error,R.Resolved<A>>:
  match result:
    case Fail{e}: Fail{e}
    case Done{table}: R.resolve(~A,table,method,raw)

def model(~A: Data, result: Result<&2,&2,R.Error,List<&2,R.Path<A>>>, +method: String, raw: String) -> Result<&2,&2,R.Error,R.Resolved<A>>:
  match result:
    case Fail{e}: Fail{e}
    case Done{+paths}: linear(~A,T.parse(raw,method),paths,R.allow(R.all.methods(~A,paths)),method)

def table(~A: Data, +result: Result<&2,&2,R.Error,List<&2,R.Path<A>>>, +method: String, +raw: String) ->
  {run(~A,R.prepare.table(~A,result),method,raw) == model(~A,result,method,raw) : Result<&2,&2,R.Error,R.Resolved<A>>}:
  match result:
    case Fail{e}: {==}
    case Done{+paths}: target(~A,T.parse(raw,method),paths,R.allow(R.all.methods(~A,paths)),method)

def resolve(~A: Data, +entries: List<&2,R.Entry<A>>, +method: String, +raw: String) ->
  {run(~A,R.prepare(~A,entries),method,raw) ==
   model(~A,R.prepare.paths(~A,entries,Nil{}),method,raw) : Result<&2,&2,R.Error,R.Resolved<A>>}:
  table(~A,R.prepare.paths(~A,entries,Nil{}),method,raw)
