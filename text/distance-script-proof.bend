import Base
import ./distance-model-proof.bend as D
import ./distance-metric-proof.bend as M
import ./distance-recurrence-proof.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N

type Script is Data:
  EndStep{}
  DropStep{old: Char,tail: Script}
  AddStep{new: Char,tail: Script}
  AlignStep{old: Char,new: Char,tail: Script}

def source(s: Script) -> List<&2,Char>:
  match s:
    case EndStep{}: Nil{}
    case DropStep{x,t}: x <> source(t)
    case AddStep{_,t}: source(t)
    case AlignStep{x,_,t}: x <> source(t)

def target(s: Script) -> List<&2,Char>:
  match s:
    case EndStep{}: Nil{}
    case DropStep{_,t}: target(t)
    case AddStep{x,t}: x <> target(t)
    case AlignStep{_,x,t}: x <> target(t)

def cost(+a: Char,+b: Char) -> Nat: D.cost(Char.is_eq(a,b))

def price(s: Script) -> Nat:
  match s:
    case EndStep{}: 0n
    case DropStep{_,t}: 1n+price(t)
    case AddStep{_,t}: 1n+price(t)
    case AlignStep{x,y,t}: Nat.add(price(t),cost(x,y))

def Witness(+a: List<&2,Char>,+b: List<&2,Char>,+k: Nat) -> Type:
  &s: Script -> {source(s) == a : List<&2,Char>} & {target(s) == b : List<&2,Char>} & {price(s) == k : Nat}

def cons(+x: Char,+a: List<&2,Char>,+b: List<&2,Char>,e: {a == b : List<&2,Char>}) -> {x <> a == x <> b : List<&2,Char>}:
  Equal.cong(List<&2,Char>,List<&2,Char>,t => x <> t,a,b,e)

def del(+x: Char,+a: List<&2,Char>,+b: List<&2,Char>,+k: Nat,r: Witness(a,b,k)) -> Witness(x <> a,b,1n+k):
  match r:
    case Tuple{+s,Tuple{e,Tuple{f,g}}}:
      (DropStep{x,s},(cons(x,source(s),a,e),(f,Equal.cong(Nat,Nat,n => 1n+n,price(s),k,g))))

def ins(+x: Char,+a: List<&2,Char>,+b: List<&2,Char>,+k: Nat,r: Witness(a,b,k)) -> Witness(a,x <> b,1n+k):
  match r:
    case Tuple{+s,Tuple{e,Tuple{f,g}}}:
      (AddStep{x,s},(e,(cons(x,target(s),b,f),Equal.cong(Nat,Nat,n => 1n+n,price(s),k,g))))

def pair(+x: Char,+y: Char,+a: List<&2,Char>,+b: List<&2,Char>,+k: Nat,r: Witness(a,b,k)) -> Witness(x <> a,y <> b,Nat.add(k,cost(x,y))):
  match r:
    case Tuple{+s,Tuple{e,Tuple{f,g}}}:
      (AlignStep{x,y,s},(cons(x,source(s),a,e),(cons(y,target(s),b,f),Equal.cong(Nat,Nat,n => Nat.add(n,cost(x,y)),price(s),k,g))))

def insert_all(+b: List<&2,Char>) -> Witness(Nil{},b,List.length(&2,Char,b)):
  match b:
    case Nil{}: (EndStep{},({==},({==},{==})))
    case Con{+y,+t}: ins(y,Nil{},t,List.length(&2,Char,t),insert_all(t))

def delete_all(+a: List<&2,Char>) -> Witness(a,Nil{},List.length(&2,Char,a)):
  match a:
    case Nil{}: (EndStep{},({==},({==},{==})))
    case Con{+x,+t}: del(x,t,Nil{},List.length(&2,Char,t),delete_all(t))

def Choice(+a: Nat,+b: Nat) -> Type:
  &first: Bool -> {Nat.min(a,b) == Bool.pick(Nat,first,a,b) : Nat}

def choose_up(first: Bool,+a: Nat,+b: Nat,e: {Nat.min(a,b) == Bool.pick(Nat,first,a,b) : Nat}) -> Choice(1n+a,1n+b):
  match first:
    case False{}: (False{},Equal.cong(Nat,Nat,x => 1n+x,Nat.min(a,b),b,e))
    case True{}: (True{},Equal.cong(Nat,Nat,x => 1n+x,Nat.min(a,b),a,e))

def rise(+a: Nat,+b: Nat,c: Choice(a,b)) -> Choice(1n+a,1n+b):
  (first,e) = c
  choose_up(first,a,b,e)

def choice(+a: Nat,+b: Nat) -> Choice(a,b):
  match a b:
    case 0n _: (True{},{==})
    case 1n+a 0n: (False{},{==})
    case 1n++p 1n++q: rise(p,q,choice(p,q))

def select(first: Bool,+a: List<&2,Char>,+b: List<&2,Char>,+p: Nat,+q: Nat,e: {Nat.min(p,q) == Bool.pick(Nat,first,p,q) : Nat},
  l: Unit -> Witness(a,b,p),r: Unit -> Witness(a,b,q)) -> Witness(a,b,Nat.min(p,q)):
  match first:
    case True{}:
      %Equal.sym(Nat,Nat.min(p,q),p,e) : Witness(a,b,_)
      l(Unit{})
    case False{}:
      %Equal.sym(Nat,Nat.min(p,q),q,e) : Witness(a,b,_)
      r(Unit{})

def choose(+a: List<&2,Char>,+b: List<&2,Char>,+p: Nat,+q: Nat,c: Choice(p,q),l: Unit -> Witness(a,b,p),r: Unit -> Witness(a,b,q)) -> Witness(a,b,Nat.min(p,q)):
  (first,e) = c
  select(first,a,b,p,q,e,l,r)

def best(+a: List<&2,Char>,+b: List<&2,Char>) -> Witness(a,b,M.opt(a,b)):
  match a b:
    case Nil{} Nil{}: insert_all(Nil{})
    case Nil{} Con{y,t}: insert_all(y <> t)
    case Con{+x,+xs} Nil{}: delete_all(x <> xs)
    case Con{+x,+xs} Con{+y,+ys}:
      +s : List<&2,Char> = x <> xs
      +t : List<&2,Char> = y <> ys
      +p = M.opt(xs,t)
      +q = M.opt(s,ys)
      +r = M.opt(xs,ys)
      +u = Nat.min(1n+p,1n+q)
      +v = Nat.add(r,cost(x,y))
      choose(s,t,u,v,choice(u,v),
        _ => choose(s,t,1n+p,1n+q,choice(1n+p,1n+q),_ => del(x,xs,t,p,best(xs,t)),_ => ins(y,s,ys,q,best(s,ys))),
        _ => pair(x,y,xs,ys,r,best(xs,ys)))

def del_sound(+x: Char,+a: List<&2,Char>,+b: List<&2,Char>) -> N.le(M.opt(x <> a,b),1n+M.opt(a,b)):
  match b:
    case Nil{}:
      +n = List.length(&2,Char,a)
      %Equal.sym(Nat,M.opt(a,Nil{}),n,R.empty_right(~Char,~Char.is_eq,a)) : N.le(M.opt(x <> a,Nil{}),1n+_)
      N.le_refl(1n+n)
    case Con{+y,+t}:
      +u : Nat = 1n+M.opt(a,y <> t)
      +v : Nat = 1n+M.opt(x <> a,t)
      +w = Nat.add(M.opt(a,t),cost(x,y))
      N.le_trans(Nat.min(Nat.min(u,v),w),Nat.min(u,v),u,N.min_le_left(Nat.min(u,v),w),N.min_le_left(u,v))

def ins_sound(+y: Char,+a: List<&2,Char>,+b: List<&2,Char>) -> N.le(M.opt(a,y <> b),1n+M.opt(a,b)):
  %Equal.sym(Nat,M.opt(a,y <> b),M.opt(y <> b,a),M.symmetry(a,y <> b)) : N.le(_,1n+M.opt(a,b))
  %Equal.sym(Nat,M.opt(a,b),M.opt(b,a),M.symmetry(a,b)) : N.le(M.opt(y <> b,a),1n+_)
  del_sound(y,b,a)

def pair_sound(+x: Char,+y: Char,+a: List<&2,Char>,+b: List<&2,Char>) -> N.le(M.opt(x <> a,y <> b),Nat.add(M.opt(a,b),cost(x,y))):
  N.min_le_right(Nat.min(1n+M.opt(a,y <> b),1n+M.opt(x <> a,b)),Nat.add(M.opt(a,b),cost(x,y)))

def sound(+s: Script) -> N.le(M.opt(source(s),target(s)),price(s)):
  match s:
    case EndStep{}: {==}
    case DropStep{+x,+t}:
      +a = source(t)
      +b = target(t)
      +d = M.opt(a,b)
      N.le_trans(M.opt(x <> a,b),1n+d,1n+price(t),del_sound(x,a,b),N.succ_le_succ(d,price(t),sound(t)))
    case AddStep{+x,+t}:
      +a = source(t)
      +b = target(t)
      +d = M.opt(a,b)
      N.le_trans(M.opt(a,x <> b),1n+d,1n+price(t),ins_sound(x,a,b),N.succ_le_succ(d,price(t),sound(t)))
    case AlignStep{+x,+y,+t}:
      +a = source(t)
      +b = target(t)
      +d = M.opt(a,b)
      +c = cost(x,y)
      N.le_trans(M.opt(x <> a,y <> b),Nat.add(d,c),Nat.add(price(t),c),pair_sound(x,y,a,b),N.add_le_add_right(d,price(t),c,sound(t)))
