import Base
import ./rearrangement.bend as R

def observe(~K: Data, ~A: Data, ~B: Data, ~pick: K -> A -> List<&2,B>, +k: K, xs: List<&2,A>) -> List<&2,B>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h,t}:
      List.append(&2,B,pick(k,h),observe(K,A,B,pick,k,t))

def prefix(~K: Data, ~A: Data, ~B: Data, ~pick: K -> A -> List<&2,B>, +k: K, +x: A, +y: A, +a: List<&2,A>, +b: List<&2,A>,
    same: {pick(k,x) == pick(k,y) : List<&2,B>}, eq: {observe(K,A,B,pick,k,a) == observe(K,A,B,pick,k,b) : List<&2,B>}) ->
    {observe(K,A,B,pick,k,x <> a) == observe(K,A,B,pick,k,y <> b) : List<&2,B>}:
  %same : {List.append(&2,B,pick(k,x),observe(K,A,B,pick,k,a)) == List.append(&2,B,_,observe(K,A,B,pick,k,b)) : List<&2,B>}
  Equal.cong(List<&2,B>,List<&2,B>,t => List.append(&2,B,pick(k,x),t),observe(K,A,B,pick,k,a),observe(K,A,B,pick,k,b),eq)

def prefix_case(~K: Data, ~A: Data, ~B: Data, ~rename: A -> A -> Data, ~across: A -> A -> Data, ~pick: K -> A -> List<&2,B>,
    ~retitle: @k: K -> @x: A -> @y: A -> rename(x,y) -> {pick(k,x) == pick(k,y) : List<&2,B>},
    +k: K, +rest: R.Change, +a: List<&2,A>, +b: List<&2,A>, h: R.Rearrange(A,rename,across,R.Prefix{rest},a,b),
    ih: @x: List<&2,A> -> @y: List<&2,A> -> R.Rearrange(A,rename,across,rest,x,y) ->
      {observe(K,A,B,pick,k,x) == observe(K,A,B,pick,k,y) : List<&2,B>}) ->
    {observe(K,A,B,pick,k,a) == observe(K,A,B,pick,k,b) : List<&2,B>}:
  match a b:
    case Con{+x,+xs} Con{+y,+ys}:
      (rep,tail) = h
      prefix(K,A,B,pick,k,x,y,xs,ys,retitle(k,x,y,rep),ih(xs,ys,tail))
    case Nil{} Nil{}:
      Empty.absurd({observe(K,A,B,pick,k,a) == observe(K,A,B,pick,k,b) : List<&2,B>},h)
    case Nil{} Con{y,ys}:
      Empty.absurd({observe(K,A,B,pick,k,a) == observe(K,A,B,pick,k,b) : List<&2,B>},h)
    case Con{x,xs} Nil{}:
      Empty.absurd({observe(K,A,B,pick,k,a) == observe(K,A,B,pick,k,b) : List<&2,B>},h)

def exchange_case(~K: Data, ~A: Data, ~B: Data, ~across: A -> A -> Data, ~pick: K -> A -> List<&2,B>,
    ~swap: @k: K -> @x: A -> @y: A -> @t: List<&2,B> -> across(x,y) ->
      {List.append(&2,B,pick(k,x),List.append(&2,B,pick(k,y),t)) == List.append(&2,B,pick(k,y),List.append(&2,B,pick(k,x),t)) : List<&2,B>},
    +k: K, +a: List<&2,A>, +b: List<&2,A>, h: R.exchange(A,across,a,b)) ->
    {observe(K,A,B,pick,k,a) == observe(K,A,B,pick,k,b) : List<&2,B>}:
  match a:
    case Con{+x,Con{+y,+t}}:
      (allowed,eq) = h
      %Equal.sym(List<&2,A>,b,y <> x <> t,eq) : {observe(K,A,B,pick,k,x <> y <> t) == observe(K,A,B,pick,k,_) : List<&2,B>}
      swap(k,x,y,observe(K,A,B,pick,k,t),allowed)
    case Nil{}:
      Empty.absurd({observe(K,A,B,pick,k,a) == observe(K,A,B,pick,k,b) : List<&2,B>},h)
    case Con{x,Nil{}}:
      Empty.absurd({observe(K,A,B,pick,k,a) == observe(K,A,B,pick,k,b) : List<&2,B>},h)

def steps_case(~K: Data, ~A: Data, ~B: Data, ~rename: A -> A -> Data, ~across: A -> A -> Data, ~pick: K -> A -> List<&2,B>,
    +k: K, +s: R.Change, +t: R.Change, +a: List<&2,A>, +b: List<&2,A>, h: R.Rearrange(A,rename,across,R.Steps{s,t},a,b),
    left: @m: List<&2,A> -> R.Rearrange(A,rename,across,s,a,m) -> {observe(K,A,B,pick,k,a) == observe(K,A,B,pick,k,m) : List<&2,B>},
    right: @m: List<&2,A> -> R.Rearrange(A,rename,across,t,m,b) -> {observe(K,A,B,pick,k,m) == observe(K,A,B,pick,k,b) : List<&2,B>}) ->
    {observe(K,A,B,pick,k,a) == observe(K,A,B,pick,k,b) : List<&2,B>}:
  (+m,(proof1,proof2)) = h
  Equal.trans(List<&2,B>,observe(K,A,B,pick,k,a),observe(K,A,B,pick,k,m),observe(K,A,B,pick,k,b),left(m,proof1),right(m,proof2))

def preserved(~K: Data, ~A: Data, ~B: Data, ~rename: A -> A -> Data, ~across: A -> A -> Data, ~pick: K -> A -> List<&2,B>,
    ~retitle: @k: K -> @x: A -> @y: A -> rename(x,y) -> {pick(k,x) == pick(k,y) : List<&2,B>},
    ~swap: @k: K -> @x: A -> @y: A -> @t: List<&2,B> -> across(x,y) ->
      {List.append(&2,B,pick(k,x),List.append(&2,B,pick(k,y),t)) == List.append(&2,B,pick(k,y),List.append(&2,B,pick(k,x),t)) : List<&2,B>},
    s: R.Change, +k: K, +xs: List<&2,A>, +ys: List<&2,A>, h: R.Rearrange(A,rename,across,s,xs,ys)) ->
    {observe(K,A,B,pick,k,xs) == observe(K,A,B,pick,k,ys) : List<&2,B>}:
  match s:
    case R.Same{}:
      Equal.cong(List<&2,A>,List<&2,B>,observe(K,A,B,pick,k),xs,ys,h)
    case R.Prefix{+rest}:
      prefix_case(K,A,B,rename,across,pick,retitle,k,rest,xs,ys,h,
        a => b => tail => preserved(K,A,B,rename,across,pick,retitle,swap,rest,k,a,b,tail))
    case R.Exchange{}:
      exchange_case(K,A,B,across,pick,swap,k,xs,ys,h)
    case R.Steps{+first,+second}:
      steps_case(K,A,B,rename,across,pick,k,first,second,xs,ys,h,
        mid => pf => preserved(K,A,B,rename,across,pick,retitle,swap,first,k,xs,mid,pf),
        mid => pf => preserved(K,A,B,rename,across,pick,retitle,swap,second,k,mid,ys,pf))
