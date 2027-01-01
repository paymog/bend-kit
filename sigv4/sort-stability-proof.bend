import Base
import ./stable-sort-model.bend as M
import ./stable-merge-proof.bend as Merge
import ./sort-passes-proof.bend as P
import ./stable-select-proof.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N

# Fold the selected entries of each run without changing their run order.
def collect(~A: Data, ~key: A -> A -> Bool, +k: A, rs: P.Runs(A)) -> List<&2,A>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{r,t}:
      M.append(A,M.select(A,key,k,r),collect(A,key,k,t))

def append_assoc(~A: Data, a: List<&2,A>, +b: List<&2,A>, +c: List<&2,A>) ->
    {M.append(A,M.append(A,a,b),c) == M.append(A,a,M.append(A,b,c)) : List<&2,A>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x,+t}:
      Equal.cong(List<&2,A>,List<&2,A>,xs => x <> xs,M.append(A,M.append(A,t,b),c),M.append(A,t,M.append(A,b,c)),append_assoc(A,t,b,c))

def concat_select(~A: Data, ~key: A -> A -> Bool, +k: A, rs: P.Runs(A)) ->
    {M.select(A,key,k,List.concat(&2,A,rs)) == collect(A,key,k,rs) : List<&2,A>}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r,+t}:
      +tail = List.concat(&2,A,t)
      %Equal.sym(List<&2,A>,M.select(A,key,k,M.append(A,r,tail)),M.append(A,M.select(A,key,k,r),M.select(A,key,k,tail)),S.select_append(A,key,k,r,tail)) :
        {_ == collect(A,key,k,r <> t) : List<&2,A>}
      Equal.cong(List<&2,A>,List<&2,A>,s => M.append(A,M.select(A,key,k,r),s),M.select(A,key,k,tail),collect(A,key,k,t),concat_select(A,key,k,t))

def pass_join(~A: Data, ~le: A -> A -> Bool, ~key: A -> A -> Bool, +n: Nat, +k: A,
    +a: List<&2,A>, +b: List<&2,A>, +t: P.Runs(A),
    e: {M.select(A,key,k,Merge.merge(A,le,n,a,b)) == M.append(A,M.select(A,key,k,a),M.select(A,key,k,b)) : List<&2,A>},
    ih: {collect(A,key,k,List.sort.pass(A,le,n,t)) == collect(A,key,k,t) : List<&2,A>}) ->
    {collect(A,key,k,List.sort.pass(A,le,n,a <> b <> t)) == collect(A,key,k,a <> b <> t) : List<&2,A>}:
  +ap = M.select(A,key,k,a)
  +bp = M.select(A,key,k,b)
  +tp = collect(A,key,k,t)
  %Equal.sym(List<&2,A>,M.select(A,key,k,Merge.merge(A,le,n,a,b)),M.append(A,ap,bp),e) :
    {M.append(A,_,collect(A,key,k,List.sort.pass(A,le,n,t))) == collect(A,key,k,a <> b <> t) : List<&2,A>}
  %Equal.sym(List<&2,A>,collect(A,key,k,List.sort.pass(A,le,n,t)),tp,ih) :
    {M.append(A,M.append(A,ap,bp),_) == collect(A,key,k,a <> b <> t) : List<&2,A>}
  append_assoc(A,ap,bp,tp)

def pass_step(~A: Data, ~le: A -> A -> Bool, ~key: A -> A -> Bool,
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    ~disc: @x: A -> @k: A -> {le(x,k) == False{} : Bool} -> {key(k,x) == False{} : Bool},
    ~moves: @k: A -> @x: A -> @y: A -> {key(k,y) == True{} : Bool} -> {le(x,y) == False{} : Bool} -> {le(x,k) == False{} : Bool},
    +n: Nat, +k: A, +a: List<&2,A>, +b: List<&2,A>, +t: P.Runs(A), p: P.Ordered(A,le,a <> b <> t),
    recur: P.Ordered(A,le,t) -> {collect(A,key,k,List.sort.pass(A,le,n,t)) == collect(A,key,k,t) : List<&2,A>}) ->
    {collect(A,key,k,List.sort.pass(A,le,n,a <> b <> t)) == collect(A,key,k,a <> b <> t) : List<&2,A>}:
  (sa, (sb, st)) = p
  pass_join(A,le,key,n,k,a,b,t,S.stable(A,le,key,trans,disc,moves,n,k,a,b,sa),recur(st))

def pass_select(~A: Data, ~le: A -> A -> Bool, ~key: A -> A -> Bool,
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    ~disc: @x: A -> @k: A -> {le(x,k) == False{} : Bool} -> {key(k,x) == False{} : Bool},
    ~moves: @k: A -> @x: A -> @y: A -> {key(k,y) == True{} : Bool} -> {le(x,y) == False{} : Bool} -> {le(x,k) == False{} : Bool},
    +n: Nat, +k: A, rs: P.Runs(A), p: P.Ordered(A,le,rs)) ->
    {collect(A,key,k,List.sort.pass(A,le,n,rs)) == collect(A,key,k,rs) : List<&2,A>}:
  match rs:
    case Nil{}:
      {==}
    case Con{r,Nil{}}:
      {==}
    case Con{+a,Con{+b,+t}}:
      pass_step(A,le,key,trans,disc,moves,n,k,a,b,t,p,pt => pass_select(A,le,key,trans,disc,moves,n,k,t,pt))

def go_select(~A: Data, ~le: A -> A -> Bool, ~key: A -> A -> Bool,
    ~flip: @x: A -> @y: A -> {le(x,y) == False{} : Bool} -> {le(y,x) == True{} : Bool},
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    ~disc: @x: A -> @k: A -> {le(x,k) == False{} : Bool} -> {key(k,x) == False{} : Bool},
    ~moves: @k: A -> @x: A -> @y: A -> {key(k,y) == True{} : Bool} -> {le(x,y) == False{} : Bool} -> {le(x,k) == False{} : Bool},
    f: Nat, +n: Nat, +k: A, +rs: P.Runs(A), +p: P.Ordered(A,le,rs), +bound: N.le(P.mass(A,rs),n)) ->
    {M.select(A,key,k,List.sort.go(A,le,f,n,rs)) == collect(A,key,k,rs) : List<&2,A>}:
  match f rs:
    case 0n _:
      concat_select(A,key,k,rs)
    case 1n+_ Nil{}:
      {==}
    case 1n+_ Con{+r,Nil{}}:
      +rare = M.select(A,key,k,r)
      Equal.sym(List<&2,A>,M.append(A,rare,Nil{}),rare,S.append_nil(A,rare))
    case 1n+ +m Con{+a,Con{+b,+t}}:
      +rs0 : P.Runs(A) = a <> b <> t
      +rs1 = List.sort.pass(A,le,n,rs0)
      Equal.trans(List<&2,A>,M.select(A,key,k,List.sort.go(A,le,m,n,rs1)),collect(A,key,k,rs1),collect(A,key,k,rs0),
        go_select(A,le,key,flip,trans,disc,moves,m,n,k,rs1,P.pass_order(A,le,flip,n,rs0,p,bound),P.pass_fits(A,le,n,rs0,bound)),
        pass_select(A,le,key,trans,disc,moves,n,k,rs0,p))

def pair_swap(~A: Data, ~key: A -> A -> Bool, keep_y: Bool, +k: A, +x: A, +y: A,
    skip_x: {keep_y == True{} : Bool} -> {key(k,x) == False{} : Bool}) ->
    {M.select.if(A,keep_y,y,M.select(A,key,k,[x])) == M.select.if(A,key(k,x),x,M.select.if(A,keep_y,y,Nil{})) : List<&2,A>}:
  match keep_y:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Bool,key(k,x),False{},skip_x({==})) :
        {y <> M.select.if(A,_,x,Nil{}) == M.select.if(A,_,x,[y]) : List<&2,A>}
      {==}

def pair_select(~A: Data, ~le: A -> A -> Bool, ~key: A -> A -> Bool,
    ~disc: @x: A -> @k: A -> {le(x,k) == False{} : Bool} -> {key(k,x) == False{} : Bool},
    ~moves: @k: A -> @x: A -> @y: A -> {key(k,y) == True{} : Bool} -> {le(x,y) == False{} : Bool} -> {le(x,k) == False{} : Bool},
    choose: Bool, +k: A, +x: A, +y: A, e: {le(x,y) == choose : Bool}) ->
    {M.select(A,key,k,List.sort.pair(A,x,y,choose)) == M.select(A,key,k,[x,y]) : List<&2,A>}:
  match choose:
    case True{}:
      {==}
    case False{}:
      pair_swap(A,key,key(k,y),k,x,y,keep => disc(x,k,moves(k,x,y,keep,e)))

def pairs_select_step(~A: Data, ~le: A -> A -> Bool, ~key: A -> A -> Bool,
    +k: A, +x: A, +y: A, +t: List<&2,A>,
    h: {M.select(A,key,k,List.sort.pair(A,x,y,le(x,y))) == M.select(A,key,k,[x,y]) : List<&2,A>},
    ih: {collect(A,key,k,List.sort.pairs(A,le,t)) == M.select(A,key,k,t) : List<&2,A>}) ->
    {collect(A,key,k,List.sort.pairs(A,le,x <> y <> t)) == M.select(A,key,k,x <> y <> t) : List<&2,A>}:
  +p = M.select(A,key,k,[x,y])
  %Equal.sym(List<&2,A>,M.select(A,key,k,List.sort.pair(A,x,y,le(x,y))),p,h) :
    {M.append(A,_,collect(A,key,k,List.sort.pairs(A,le,t))) == M.select(A,key,k,x <> y <> t) : List<&2,A>}
  %Equal.sym(List<&2,A>,collect(A,key,k,List.sort.pairs(A,le,t)),M.select(A,key,k,t),ih) :
    {M.append(A,p,_) == M.select(A,key,k,x <> y <> t) : List<&2,A>}
  Equal.sym(List<&2,A>,M.select(A,key,k,x <> y <> t),M.append(A,p,M.select(A,key,k,t)),S.select_append(A,key,k,[x,y],t))

def pairs_select(~A: Data, ~le: A -> A -> Bool, ~key: A -> A -> Bool,
    ~disc: @x: A -> @k: A -> {le(x,k) == False{} : Bool} -> {key(k,x) == False{} : Bool},
    ~moves: @k: A -> @x: A -> @y: A -> {key(k,y) == True{} : Bool} -> {le(x,y) == False{} : Bool} -> {le(x,k) == False{} : Bool},
    +k: A, xs: List<&2,A>) ->
    {collect(A,key,k,List.sort.pairs(A,le,xs)) == M.select(A,key,k,xs) : List<&2,A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x,Nil{}}:
      S.append_nil(A,M.select(A,key,k,[x]))
    case Con{+x,Con{+y,+t}}:
      pairs_select_step(A,le,key,k,x,y,t,pair_select(A,le,key,disc,moves,le(x,y),k,x,y,{==}),pairs_select(A,le,key,disc,moves,k,t))

def select_sort(~A: Data, ~le: A -> A -> Bool, ~key: A -> A -> Bool,
    ~flip: @x: A -> @y: A -> {le(x,y) == False{} : Bool} -> {le(y,x) == True{} : Bool},
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    ~disc: @x: A -> @k: A -> {le(x,k) == False{} : Bool} -> {key(k,x) == False{} : Bool},
    ~moves: @k: A -> @x: A -> @y: A -> {key(k,y) == True{} : Bool} -> {le(x,y) == False{} : Bool} -> {le(x,k) == False{} : Bool},
    +k: A, xs: List<&2,A>) ->
    {M.select(A,key,k,List.sort(A,le,xs)) == M.select(A,key,k,xs) : List<&2,A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x,+t}:
      +src : List<&2,A> = x <> t
      +n = M.len(A,src)
      +rs = List.sort.pairs(A,le,src)
      Equal.trans(List<&2,A>,M.select(A,key,k,List.sort(A,le,src)),collect(A,key,k,rs),M.select(A,key,k,src),
        go_select(A,le,key,flip,trans,disc,moves,n,n,k,rs,P.pairs_order(A,le,flip,src),P.pairs_fit(A,le,src)),
        pairs_select(A,le,key,disc,moves,k,src))
