import Base
import ./stable-sort-model.bend as M
import ./stable-merge-proof.bend as Merge
import ./ordered-merge-proof.bend as O
import bend-mathlib@0.8.0.0/nat.bend as N

def Runs(~A: Data) -> Data:
  List<&2, List<&2, A>>

def mass(~A: Data, rs: Runs(A)) -> Nat:
  match rs:
    case Nil{}:
      0n
    case Con{r,t}:
      Nat.add(M.len(A,r), mass(A,t))

def count(~A: Data, rs: Runs(A)) -> Nat:
  List.length(&2, List<&2, A>, rs)

def Ordered(~A: Data, ~le: A -> A -> Bool, rs: Runs(A)) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{+r,+t}:
      +Sigma<M.Sorted(A,le,r), _ => Ordered(A,le,t)>

def before_rest(+a: Nat, +b: Nat, +n: Nat, h: N.le(Nat.add(a,b), n)) -> N.le(a,n):
  N.le_trans(a,Nat.add(a,b),n,N.le_add_right(a,b),h)

def first(+a: Nat, +b: Nat, +c: Nat, +n: Nat, h: N.le(Nat.add(a,Nat.add(b,c)),n)) -> N.le(Nat.add(a,b),n):
  before_rest(Nat.add(a,b),c,n,
    (%Equal.sym(Nat,Nat.add(Nat.add(a,b),c),Nat.add(a,Nat.add(b,c)),N.add_assoc(a,b,c)) : N.le(_,n); h))

def rest(+a: Nat, +b: Nat, +n: Nat, h: N.le(Nat.add(a,b),n)) -> N.le(b,n):
  before_rest(b,a,n,(%N.add_comm(a,b) : N.le(_,n); h))

def pass_mass(~A: Data, ~le: A -> A -> Bool, +n: Nat, rs: Runs(A)) ->
    {mass(A,List.sort.pass(A,le,n,rs)) == mass(A,rs) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{r,Nil{}}:
      {==}
    case Con{+a,Con{+b,+t}}:
      %Equal.sym(Nat, M.len(A,Merge.merge(A,le,n,a,b)), Nat.add(M.len(A,a),M.len(A,b)), O.length(A,le,n,a,b)) :
        {Nat.add(_,mass(A,List.sort.pass(A,le,n,t))) == mass(A,a <> b <> t) : Nat}
      %Equal.sym(Nat, mass(A,List.sort.pass(A,le,n,t)),mass(A,t),pass_mass(A,le,n,t)) :
        {Nat.add(Nat.add(M.len(A,a),M.len(A,b)),_) == mass(A,a <> b <> t) : Nat}
      N.add_assoc(M.len(A,a),M.len(A,b),mass(A,t))

def pass_count(~A: Data, ~le: A -> A -> Bool, +n: Nat, rs: Runs(A)) ->
    N.le(count(A,List.sort.pass(A,le,n,rs)),count(A,rs)):
  match rs:
    case Nil{}:
      {==}
    case Con{r,Nil{}}:
      {==}
    case Con{a,Con{b,+t}}:
      N.le_trans(count(A,List.sort.pass(A,le,n,t)),count(A,t),1n+count(A,t),
        pass_count(A,le,n,t),N.le_succ(count(A,t)))

def pass_order.step(~A: Data, ~le: A -> A -> Bool, ~flip: @x: A -> @y: A -> {le(x,y) == False{} : Bool} -> {le(y,x) == True{} : Bool},
    +n: Nat, +a: List<&2,A>, +b: List<&2,A>, +t: Runs(A), order: Ordered(A,le,a <> b <> t), +bound: N.le(mass(A,a <> b <> t),n),
    ih: Ordered(A,le,t) -> N.le(mass(A,t),n) -> Ordered(A,le,List.sort.pass(A,le,n,t))) ->
    Ordered(A,le,List.sort.pass(A,le,n,a <> b <> t)):
  (sa, (sb, st)) = order
  (O.sorted(A,le,flip,n,a,b,sa,sb,first(M.len(A,a),M.len(A,b),mass(A,t),n,bound)),
    ih(st,rest(M.len(A,b),mass(A,t),n,rest(M.len(A,a),Nat.add(M.len(A,b),mass(A,t)),n,bound))))

def pass_order(~A: Data, ~le: A -> A -> Bool, ~flip: @x: A -> @y: A -> {le(x,y) == False{} : Bool} -> {le(y,x) == True{} : Bool},
    +n: Nat, rs: Runs(A), order: Ordered(A,le,rs), +bound: N.le(mass(A,rs),n)) -> Ordered(A,le,List.sort.pass(A,le,n,rs)):
  match rs:
    case Nil{}:
      Unit{}
    case Con{r,Nil{}}:
      order
    case Con{+a,Con{+b,+t}}:
      pass_order.step(A,le,flip,n,a,b,t,order,bound,
        ord => hb => pass_order(A,le,flip,n,t,ord,hb))

def pass_budget(~A: Data, ~le: A -> A -> Bool, +n: Nat, +a: List<&2,A>, +b: List<&2,A>, +t: Runs(A), +f: Nat,
    h: N.le(count(A,a <> b <> t),1n+f)) -> N.le(count(A,List.sort.pass(A,le,n,a <> b <> t)), f):
  N.le_trans(1n+count(A,List.sort.pass(A,le,n,t)),1n+count(A,t),f,pass_count(A,le,n,t),h)

def pass_fits(~A: Data, ~le: A -> A -> Bool, +n: Nat, +rs: Runs(A), h: N.le(mass(A,rs),n)) ->
    N.le(mass(A,List.sort.pass(A,le,n,rs)),n):
  %Equal.sym(Nat,mass(A,List.sort.pass(A,le,n,rs)),mass(A,rs),pass_mass(A,le,n,rs)) : N.le(_,n)
  h

def singleton_order(~A: Data, ~le: A -> A -> Bool, +r: List<&2,A>, p: Ordered(A,le,[r])) -> M.Sorted(A,le,r):
  (head, tail) = p
  head

def go_order(~A: Data, ~le: A -> A -> Bool, ~flip: @x: A -> @y: A -> {le(x,y) == False{} : Bool} -> {le(y,x) == True{} : Bool},
    f: Nat, +n: Nat, +rs: Runs(A), p: Ordered(A,le,rs), steps: N.le(count(A,rs),f), +bound: N.le(mass(A,rs),n)) ->
    M.Sorted(A,le,List.sort.go(A,le,f,n,rs)):
  match f rs:
    case 0n Nil{}:
      Unit{}
    case 0n Con{+r,+t}:
      Empty.absurd(M.Sorted(A,le,List.sort.go(A,le,0n,n,r <> t)),O.false_true(steps))
    case 1n+_ Nil{}:
      Unit{}
    case 1n+_ Con{+r,Nil{}}:
      singleton_order(A,le,r,p)
    case 1n+ +k Con{+a,Con{+b,+t}}:
      go_order(A,le,flip,k,n,List.sort.pass(A,le,n,a <> b <> t),pass_order(A,le,flip,n,a <> b <> t,p,bound),
        pass_budget(A,le,n,a,b,t,k,steps),pass_fits(A,le,n,a <> b <> t,bound))

def pair_mass(~A: Data, b: Bool, +x: A, +y: A) -> {M.len(A,List.sort.pair(A,x,y,b)) == 2n : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pairs_mass(~A: Data, ~le: A -> A -> Bool, xs: List<&2,A>) ->
    {mass(A,List.sort.pairs(A,le,xs)) == M.len(A,xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x,Nil{}}:
      {==}
    case Con{+x,Con{+y,+t}}:
      %Equal.sym(Nat,M.len(A,List.sort.pair(A,x,y,le(x,y))),2n,pair_mass(A,le(x,y),x,y)) :
        {Nat.add(_,mass(A,List.sort.pairs(A,le,t))) == 2n+M.len(A,t) : Nat}
      Equal.cong(Nat,Nat,n => 2n+n,mass(A,List.sort.pairs(A,le,t)),M.len(A,t),pairs_mass(A,le,t))

def pairs_count(~A: Data, ~le: A -> A -> Bool, xs: List<&2,A>) -> N.le(count(A,List.sort.pairs(A,le,xs)),M.len(A,xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{x,Nil{}}:
      {==}
    case Con{x,Con{y,+t}}:
      N.le_trans(count(A,List.sort.pairs(A,le,t)),M.len(A,t),1n+M.len(A,t),pairs_count(A,le,t),N.le_succ(M.len(A,t)))

def pair_order(~A: Data, ~le: A -> A -> Bool, ~flip: @x: A -> @y: A -> {le(x,y) == False{} : Bool} -> {le(y,x) == True{} : Bool},
    b: Bool, +x: A, +y: A, e: {le(x,y) == b : Bool}) -> M.Sorted(A,le,List.sort.pair(A,x,y,b)):
  match b:
    case True{}:
      (e,(Unit{},Unit{}))
    case False{}:
      (flip(x,y,e),(Unit{},Unit{}))

def pairs_order(~A: Data, ~le: A -> A -> Bool, ~flip: @x: A -> @y: A -> {le(x,y) == False{} : Bool} -> {le(y,x) == True{} : Bool},
    xs: List<&2,A>) -> Ordered(A,le,List.sort.pairs(A,le,xs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{x,Nil{}}:
      ((Unit{},Unit{}),Unit{})
    case Con{+x,Con{+y,+t}}:
      (pair_order(A,le,flip,le(x,y),x,y,{==}),pairs_order(A,le,flip,t))

def pairs_fit(~A: Data, ~le: A -> A -> Bool, +xs: List<&2,A>) ->
    N.le(mass(A,List.sort.pairs(A,le,xs)),M.len(A,xs)):
  %Equal.sym(Nat,mass(A,List.sort.pairs(A,le,xs)),M.len(A,xs),pairs_mass(A,le,xs)) : N.le(_,M.len(A,xs))
  N.le_refl(M.len(A,xs))

def order(~A: Data, ~le: A -> A -> Bool, ~flip: @x: A -> @y: A -> {le(x,y) == False{} : Bool} -> {le(y,x) == True{} : Bool},
    xs: List<&2,A>) -> M.Sorted(A,le,List.sort(A,le,xs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x,+t}:
      +n = M.len(A,x <> t)
      go_order(A,le,flip,n,n,List.sort.pairs(A,le,x <> t),pairs_order(A,le,flip,x <> t),
        pairs_count(A,le,x <> t),pairs_fit(A,le,x <> t))
