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
    case R.Bin{m,l,r}:
      match got:
        case Nil{}: {==}
        case h <> t: {==}

def skip(~A: Data, tree: R.Index<A>, +got: List<&2,String>, +a: Maybe<&2,R.Path<A>>) ->
  {R.lookup(~A,tree,False{},got,a) == a : Maybe<&2,R.Path<A>>}:
  match tree:
    case R.Empty{}: {==}
    case R.End{p,rest}: {==}
    case R.Fork{s,kids,rest}: {==}
    case R.Bin{m,l,r}: {==}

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

def key(got: List<&2,String>, mask: U32) -> Bool:
  match got:
    case Nil{}: False{}
    case h <> t: R.bit(h,mask)

def self(+b: Bool) -> {Bool.pick(Bool,b,b,Bool.not(b)) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def retained(+s: R.Segment, +h: String, +m: U32, pass: {R.accepts(s,h) == True{} : Bool}) ->
  {R.side(s,m,R.bit(h,m)) == True{} : Bool}:
  match s:
    case R.Parameter{name}: {==}
    case R.Literal{+x}:
      %Equal.sym(String,x,h,Text.string_true(x,h,pass)) : {R.side(R.Literal{_},m,R.bit(h,m)) == True{} : Bool}
      self(R.bit(h,m))

def miss(+pass: Bool, +s: R.Segment, +h: String, +m: U32, e: {R.accepts(s,h) == pass : Bool},
  dropped: {R.side(s,m,R.bit(h,m)) == False{} : Bool}) -> {pass == False{} : Bool}:
  match pass:
    case False{}: {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, P.ft(Equal.trans(Bool,False{},R.side(s,m,R.bit(h,m)),True{},
        Equal.sym(Bool,R.side(s,m,R.bit(h,m)),False{},dropped),retained(s,h,m,e))))

def keep(~A: Data, +yes: Bool, +s: R.Segment, +kids: R.Index<A>, +rest: R.Index<A>, +m: U32,
  +got: List<&2,String>, +a: Maybe<&2,R.Path<A>>, e: {R.side(s,m,key(got,m)) == yes : Bool}) ->
  {R.lookup(~A,R.Fork{s,kids,rest},True{},got,a) ==
   R.lookup(~A,R.keep(~A,yes,s,kids,rest),True{},got,a) : Maybe<&2,R.Path<A>>}:
  match yes got:
    case True{} _: {==}
    case False{} Nil{}: {==}
    case False{} +h <> +t:
      +pass = R.accepts(s,h)
      %Equal.sym(Bool,pass,False{},miss(pass,s,h,m,{==},e)) :
        {R.lookup(~A,rest,True{},h <> t,R.lookup(~A,kids,_,t,a)) == R.lookup(~A,rest,True{},h <> t,a) : Maybe<&2,R.Path<A>>}
      Equal.cong(Maybe<&2,R.Path<A>>,Maybe<&2,R.Path<A>>,v => R.lookup(~A,rest,True{},h <> t,v),
        R.lookup(~A,kids,False{},t,a),a,skip(~A,kids,t,a))

def filter(~A: Data, +tree: R.Index<A>, +m: U32, +got: List<&2,String>, +a: Maybe<&2,R.Path<A>>) ->
  {R.lookup(~A,R.filter(~A,tree,m,key(got,m)),True{},got,a) == R.lookup(~A,tree,True{},got,a) : Maybe<&2,R.Path<A>>}:
  match tree:
    case R.Empty{}: {==}
    case R.Bin{mask,l,r}: {==}
    case R.End{+p,+rest}:
      match got:
        case Nil{}: filter(~A,rest,m,Nil{},R.best.pick(~A,a,p))
        case +h <> +t: filter(~A,rest,m,h <> t,a)
    case R.Fork{+s,+kids,+rest}:
      match got:
        case Nil{}:
          %keep(~A,R.side(s,m,False{}),s,kids,R.filter(~A,rest,m,False{}),m,Nil{},a,{==}) :
            {_ == R.lookup(~A,rest,True{},Nil{},a) : Maybe<&2,R.Path<A>>}
          filter(~A,rest,m,Nil{},a)
        case +h <> +t:
          +b = R.bit(h,m)
          %keep(~A,R.side(s,m,b),s,kids,R.filter(~A,rest,m,b),m,h <> t,a,{==}) :
            {_ == R.lookup(~A,R.Fork{s,kids,rest},True{},h <> t,a) : Maybe<&2,R.Path<A>>}
          filter(~A,rest,m,h <> t,R.lookup(~A,kids,R.accepts(s,h),t,a))

def pick(~A: Data, +b: Bool, +l: R.Index<A>, +r: R.Index<A>, +got: List<&2,String>, +a: Maybe<&2,R.Path<A>>) ->
  {R.lookup(~A,Bool.pick(R.Index<A>,b,r,l),True{},got,a) ==
   R.lookup(~A,l,Bool.not(b),got,R.lookup(~A,r,b,got,a)) : Maybe<&2,R.Path<A>>}:
  match b:
    case False{}: Equal.cong(Maybe<&2,R.Path<A>>,Maybe<&2,R.Path<A>>,v => R.lookup(~A,l,True{},got,v),
      a,R.lookup(~A,r,False{},got,a),Equal.sym(Maybe<&2,R.Path<A>>,R.lookup(~A,r,False{},got,a),a,skip(~A,r,got,a)))
    case True{}:
      +next = R.lookup(~A,r,True{},got,a)
      Equal.sym(Maybe<&2,R.Path<A>>,R.lookup(~A,l,False{},got,next),next,skip(~A,l,got,next))

def bin(~A: Data, +m: U32, +l: R.Index<A>, +r: R.Index<A>, +got: List<&2,String>, +a: Maybe<&2,R.Path<A>>) ->
  {R.lookup(~A,Bool.pick(R.Index<A>,key(got,m),r,l),True{},got,a) ==
   R.lookup(~A,R.Bin{m,l,r},True{},got,a) : Maybe<&2,R.Path<A>>}:
  match got:
    case Nil{}: {==}
    case +h <> +t: pick(~A,R.bit(h,m),l,r,h <> t,a)

def child(~A: Data, n: Nat, tree: R.Index<A>, +m: U32, b: Bool) -> R.Index<A>:
  +xs = R.filter(~A,tree,m,b)
  R.buckets(~A,n,R.wide(~A,xs,7n),xs,(m * 2 : U32))

def select(~A: Data, +b: Bool, +n: Nat, +tree: R.Index<A>, +m: U32) ->
  {child(~A,n,tree,m,b) == Bool.pick(R.Index<A>,b,child(~A,n,tree,m,True{}),child(~A,n,tree,m,False{})) : R.Index<A>}:
  match b:
    case False{}: {==}
    case True{}: {==}

def buckets(~A: Data, +depth: Nat, +split: Bool, +tree: R.Index<A>, +m: U32, +got: List<&2,String>, +a: Maybe<&2,R.Path<A>>) ->
  {R.lookup(~A,R.buckets(~A,depth,split,tree,m),True{},got,a) == R.lookup(~A,tree,True{},got,a) : Maybe<&2,R.Path<A>>}:
  match depth split:
    case 0n _: {==}
    case 1n+n False{}: {==}
    case 1n+n True{}:
      +b = key(got,m)
      +xs = R.filter(~A,tree,m,b)
      %bin(~A,m,child(~A,n,tree,m,False{}),child(~A,n,tree,m,True{}),got,a) :
        {_ == R.lookup(~A,tree,True{},got,a) : Maybe<&2,R.Path<A>>}
      %select(~A,b,n,tree,m) : {R.lookup(~A,_,True{},got,a) == R.lookup(~A,tree,True{},got,a) : Maybe<&2,R.Path<A>>}
      Equal.trans(Maybe<&2,R.Path<A>>,R.lookup(~A,child(~A,n,tree,m,b),True{},got,a),
        R.lookup(~A,xs,True{},got,a),R.lookup(~A,tree,True{},got,a),
        buckets(~A,n,R.wide(~A,xs,7n),xs,(m * 2 : U32),got,a),filter(~A,tree,m,got,a))

def pack(~A: Data, +tree: R.Index<A>, +ok: Bool, +got: List<&2,String>, +a: Maybe<&2,R.Path<A>>) ->
  {R.lookup(~A,tree,ok,got,a) == R.lookup(~A,R.pack(~A,tree),ok,got,a) : Maybe<&2,R.Path<A>>}:
  match ok:
    case True{}:
      Equal.sym(Maybe<&2,R.Path<A>>,R.lookup(~A,R.pack(~A,tree),True{},got,a),R.lookup(~A,tree,True{},got,a),
        buckets(~A,8n,R.wide(~A,tree,7n),tree,1,got,a))
    case False{}:
      %Equal.sym(Maybe<&2,R.Path<A>>,R.lookup(~A,R.pack(~A,tree),False{},got,a),a,skip(~A,R.pack(~A,tree),got,a)) :
        {R.lookup(~A,tree,False{},got,a) == _ : Maybe<&2,R.Path<A>>}
      skip(~A,tree,got,a)

def descend(~A: Data, +tree: R.Index<A>, +ok: Bool, +got: List<&2,String>, +a: Maybe<&2,R.Path<A>>) ->
  {R.lookup(~A,tree,ok,got,a) == R.lookup(~A,R.descend(~A,tree),ok,got,a) : Maybe<&2,R.Path<A>>}:
  match tree ok got:
    case R.Empty{} _ _: {==}
    case R.Bin{m,l,r} _ _: {==}
    case R.End{p,rest} False{} _: {==}
    case R.Fork{s,kids,rest} False{} _: {==}
    case R.End{+p,+rest} True{} Nil{}: descend(~A,rest,True{},Nil{},R.best.pick(~A,a,p))
    case R.End{p,+rest} True{} +h <> +t: descend(~A,rest,True{},h <> t,a)
    case R.Fork{s,kids,+rest} True{} Nil{}: descend(~A,rest,True{},Nil{},a)
    case R.Fork{+s,+kids,+rest} True{} +h <> +t:
      +pass = R.accepts(s,h)
      +next = R.lookup(~A,kids,pass,t,a)
      %pack(~A,R.descend(~A,kids),pass,t,a) :
        {R.lookup(~A,rest,True{},h <> t,next) == R.lookup(~A,R.descend(~A,rest),True{},h <> t,_) : Maybe<&2,R.Path<A>>}
      %descend(~A,kids,pass,t,a) :
        {R.lookup(~A,rest,True{},h <> t,next) == R.lookup(~A,R.descend(~A,rest),True{},h <> t,_) : Maybe<&2,R.Path<A>>}
      descend(~A,rest,True{},h <> t,next)

def prepared(~A: Data, +paths: List<&2,R.Path<A>>, +got: List<&2,String>, +a: Maybe<&2,R.Path<A>>) ->
  {R.lookup(~A,R.prepared(~A,paths),True{},got,a) == scan(~A,paths,got,a) : Maybe<&2,R.Path<A>>}:
  +tree = R.index(~A,paths)
  %pack(~A,R.descend(~A,tree),True{},got,a) : {_ == scan(~A,paths,got,a) : Maybe<&2,R.Path<A>>}
  %descend(~A,tree,True{},got,a) : {_ == scan(~A,paths,got,a) : Maybe<&2,R.Path<A>>}
  lookup(~A,paths,got,a)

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
  {R.resolve.target(~A,parsed,R.Table{paths,R.prepared(~A,paths),allowed},method) ==
   linear(~A,parsed,paths,allowed,method) : Result<&2,&2,R.Error,R.Resolved<A>>}:
  match parsed:
    case None{}: {==}
    case Some{T.Target{ss,q,auth,True{}}}: {==}
    case Some{T.Target{+ss,+q,+auth,False{}}}:
      Equal.cong(Maybe<&2,R.Path<A>>,Result<&2,&2,R.Error,R.Resolved<A>>,
        hit => Done{R.Resolved{T.Target{ss,q,auth,False{}},R.choose.path(~A,hit,method,ss)}},
        R.lookup(~A,R.prepared(~A,paths),True{},ss,None{}),scan(~A,paths,ss,None{}),prepared(~A,paths,ss,None{}))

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
