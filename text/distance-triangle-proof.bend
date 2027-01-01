import Base
import ./distance-model-proof.bend as D
import ./distance-metric-proof.bend as M
import ./distance-script-proof.bend as S
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def tail(xs: List<&2,Char>) -> List<&2,Char>:
  match xs:
    case Nil{}: Nil{}
    case Con{_,t}: t

def head(xs: List<&2,Char>) -> Char:
  match xs:
    case Nil{}: Chr{0}
    case Con{x,_}: x

def nonempty(xs: List<&2,Char>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{_,_}: True{}

def nil_cons(+x: Char,+t: List<&2,Char>,e: {Nil{} == x <> t : List<&2,Char>}) -> Empty:
  P.ft(Equal.cong(List<&2,Char>,Bool,nonempty,Nil{},x <> t,e))

def cost_bound(same: Bool) -> N.le(D.cost(same),1n):
  match same:
    case False{}: {==}
    case True{}: {==}

def cost_step(xy: Bool,yz: Bool,+x: Char,+y: Char,+z: Char,
  exy: {Char.is_eq(x,y) == xy : Bool},eyz: {Char.is_eq(y,z) == yz : Bool}) -> N.le(S.cost(x,z),Nat.add(D.cost(xy),D.cost(yz))):
  match xy yz:
    case True{} True{}:
      +a = M.char_true(x,y,exy)
      +b = M.char_true(y,z,eyz)
      %Equal.sym(Char,x,z,Equal.trans(Char,x,y,z,a,b)) : N.le(S.cost(_,z),0n)
      %Equal.sym(Bool,Char.is_eq(z,z),True{},M.char_refl(z)) : N.le(D.cost(_),0n)
      {==}
    case True{} False{}: cost_bound(Char.is_eq(x,z))
    case False{} True{}: cost_bound(Char.is_eq(x,z))
    case False{} False{}: N.le_trans(S.cost(x,z),1n,2n,cost_bound(Char.is_eq(x,z)),{==})

def char_triangle(+x: Char,+y: Char,+z: Char) -> N.le(S.cost(x,z),Nat.add(S.cost(x,y),S.cost(y,z))):
  cost_step(Char.is_eq(x,y),Char.is_eq(y,z),x,y,z,{==},{==})

def four(+l: Nat,+r: Nat,+p: Nat,+q: Nat) -> {Nat.add(Nat.add(l,r),Nat.add(p,q)) == Nat.add(Nat.add(l,p),Nat.add(r,q)) : Nat}:
  +z = Nat.add(p,q)
  +pq = Nat.add(r,q)
  +at = Nat.add(Nat.add(l,p),pq)
  +e = Equal.trans(Nat,Nat.add(r,z),Nat.add(Nat.add(r,p),q),Nat.add(p,pq),Equal.sym(Nat,Nat.add(Nat.add(r,p),q),Nat.add(r,z),N.add_assoc(r,p,q)),
    Equal.trans(Nat,Nat.add(Nat.add(r,p),q),Nat.add(Nat.add(p,r),q),Nat.add(p,pq),
      Equal.cong(Nat,Nat,x => Nat.add(x,q),Nat.add(r,p),Nat.add(p,r),N.add_comm(r,p)),N.add_assoc(p,r,q)))
  Equal.trans(Nat,Nat.add(Nat.add(l,r),z),Nat.add(l,Nat.add(r,z)),at,N.add_assoc(l,r,z),
    Equal.trans(Nat,Nat.add(l,Nat.add(r,z)),Nat.add(l,Nat.add(p,pq)),at,
      Equal.cong(Nat,Nat,x => Nat.add(l,x),Nat.add(r,z),Nat.add(p,pq),e),Equal.sym(Nat,at,Nat.add(l,Nat.add(p,pq)),N.add_assoc(l,p,pq))))

def budget(+p: Nat,+q: Nat,+l: Nat,+r: Nat,+k: Nat,h: N.le(k,Nat.add(l,r))) -> N.le(Nat.add(k,Nat.add(p,q)),Nat.add(Nat.add(l,p),Nat.add(r,q))):
  %four(l,r,p,q) : N.le(Nat.add(k,Nat.add(p,q)),_)
  N.add_le_add_right(k,Nat.add(l,r),Nat.add(p,q),h)

def budget_right(+p: Nat,+q: Nat,+l: Nat,+r: Nat,+k: Nat,h: N.le(k,Nat.add(l,r))) -> N.le(Nat.add(k,Nat.add(p,q)),Nat.add(Nat.add(l,p),Nat.add(q,r))):
  %N.add_comm(r,q) : N.le(Nat.add(k,Nat.add(p,q)),Nat.add(Nat.add(l,p),_))
  budget(p,q,l,r,k,h)

def budget_left(+p: Nat,+q: Nat,+l: Nat,+r: Nat,+k: Nat,h: N.le(k,Nat.add(l,r))) -> N.le(Nat.add(k,Nat.add(p,q)),Nat.add(Nat.add(p,l),Nat.add(r,q))):
  %N.add_comm(l,p) : N.le(Nat.add(k,Nat.add(p,q)),Nat.add(_,Nat.add(r,q)))
  budget(p,q,l,r,k,h)

def budget_pair(+p: Nat,+q: Nat,+l: Nat,+r: Nat,+k: Nat,h: N.le(k,Nat.add(l,r))) -> N.le(Nat.add(k,Nat.add(p,q)),Nat.add(Nat.add(p,l),Nat.add(q,r))):
  %N.add_comm(l,p) : N.le(Nat.add(k,Nat.add(p,q)),Nat.add(_,Nat.add(q,r)))
  budget_right(p,q,l,r,k,h)

def AtMost(+a: List<&2,Char>,+b: List<&2,Char>,+k: Nat) -> Type:
  &s: S.Script -> {S.source(s) == a : List<&2,Char>} & {S.target(s) == b : List<&2,Char>} & N.le(S.price(s),k)

def add_limit(+n: Nat,+k: Nat,+c: Nat,+out: Nat,hn: N.le(n,k),h: N.le(Nat.add(c,k),out)) -> N.le(Nat.add(c,n),out):
  N.le_trans(Nat.add(c,n),Nat.add(c,k),out,N.add_le_add_left(n,k,c,hn),h)

def weaken(+a: List<&2,Char>,+b: List<&2,Char>,+k: Nat,+lim: Nat,h: N.le(k,lim),r: AtMost(a,b,k)) -> AtMost(a,b,lim):
  match r:
    case Tuple{+s,Tuple{e,Tuple{f,g}}}: (s,(e,(f,N.le_trans(S.price(s),k,lim,g,h))))

def drop(+x: Char,+a: List<&2,Char>,+b: List<&2,Char>,+k: Nat,+lim: Nat,h: N.le(1n+k,lim),r: AtMost(a,b,k)) -> AtMost(x <> a,b,lim):
  match r:
    case Tuple{+s,Tuple{e,Tuple{f,g}}}: (S.DropStep{x,s},(S.cons(x,S.source(s),a,e),(f,add_limit(S.price(s),k,1n,lim,g,h))))

def add(+x: Char,+a: List<&2,Char>,+b: List<&2,Char>,+k: Nat,+lim: Nat,h: N.le(1n+k,lim),r: AtMost(a,b,k)) -> AtMost(a,x <> b,lim):
  match r:
    case Tuple{+s,Tuple{e,Tuple{f,g}}}: (S.AddStep{x,s},(e,(S.cons(x,S.target(s),b,f),add_limit(S.price(s),k,1n,lim,g,h))))

def align_limit(+n: Nat,+k: Nat,+c: Nat,+out: Nat,hn: N.le(n,k),h: N.le(Nat.add(c,k),out)) -> N.le(Nat.add(n,c),out):
  %N.add_comm(c,n) : N.le(_,out)
  add_limit(n,k,c,out,hn,h)

def pair(+x: Char,+y: Char,+a: List<&2,Char>,+b: List<&2,Char>,+k: Nat,+lim: Nat,h: N.le(Nat.add(S.cost(x,y),k),lim),r: AtMost(a,b,k)) -> AtMost(x <> a,y <> b,lim):
  match r:
    case Tuple{+s,Tuple{e,Tuple{f,g}}}: (S.AlignStep{x,y,s},(S.cons(x,S.source(s),a,e),(S.cons(y,S.target(s),b,f),align_limit(S.price(s),k,S.cost(x,y),lim,g,h))))

def Consistent(+l: S.Script,+r: S.Script) -> Type:
  AtMost(S.source(l),S.target(r),Nat.add(S.price(l),S.price(r)))

def tail_eq(+x: Char,+y: Char,+l: S.Script,+r: S.Script,h: {x <> S.target(l) == y <> S.source(r) : List<&2,Char>}) -> {S.target(l) == S.source(r) : List<&2,Char>}:
  Equal.cong(List<&2,Char>,List<&2,Char>,tail,x <> S.target(l),y <> S.source(r),h)

def align_triangle(+x: Char,+y: Char,+u: Char,+z: Char,+l: S.Script,+r: S.Script,h: {y <> S.target(l) == u <> S.source(r) : List<&2,Char>}) ->
  N.le(S.cost(x,z),Nat.add(S.cost(x,y),S.cost(u,z))):
  %Equal.cong(List<&2,Char>,Char,head,y <> S.target(l),u <> S.source(r),h) : N.le(S.cost(x,z),Nat.add(S.cost(x,y),S.cost(_,z)))
  char_triangle(x,y,z)

def compose(+l: S.Script,+r: S.Script,+h: {S.target(l) == S.source(r) : List<&2,Char>}) -> Consistent(l,r):
  match l r:
    case S.DropStep{+x,+s} _:
      +p = S.price(s)
      +q = S.price(r)
      +k = Nat.add(p,q)
      drop(x,S.source(s),S.target(r),k,1n+k,N.le_refl(1n+k),compose(s,r,h))
    case _ S.AddStep{+z,+t}:
      +p = S.price(l)
      +q = S.price(t)
      +k = Nat.add(p,q)
      add(z,S.source(l),S.target(t),k,Nat.add(p,1n+q),(%P.add_succ(p,q) : N.le(1n+k,_); N.le_refl(1n+k)),compose(l,t,h))
    case S.EndStep{} S.EndStep{}: (S.EndStep{},({==},({==},{==})))
    case S.EndStep{} S.DropStep{x,t}:
      Empty.absurd(Consistent(S.EndStep{},S.DropStep{x,t}),nil_cons(x,S.source(t),h))
    case S.EndStep{} S.AlignStep{x,y,t}:
      Empty.absurd(Consistent(S.EndStep{},S.AlignStep{x,y,t}),nil_cons(x,S.source(t),h))
    case S.AddStep{x,s} S.EndStep{}:
      Empty.absurd(Consistent(S.AddStep{x,s},S.EndStep{}),nil_cons(x,S.target(s),Equal.sym(List<&2,Char>,x <> S.target(s),Nil{},h)))
    case S.AlignStep{x,y,s} S.EndStep{}:
      Empty.absurd(Consistent(S.AlignStep{x,y,s},S.EndStep{}),nil_cons(y,S.target(s),Equal.sym(List<&2,Char>,y <> S.target(s),Nil{},h)))
    case S.AddStep{+x,+s} S.DropStep{+y,+t}:
      +p = S.price(s)
      +q = S.price(t)
      weaken(S.source(s),S.target(t),Nat.add(p,q),Nat.add(1n+p,1n+q),budget(p,q,1n,1n,0n,{==}),compose(s,t,tail_eq(x,y,s,t,h)))
    case S.AddStep{+x,+s} S.AlignStep{+y,+z,+t}:
      +p = S.price(s)
      +q = S.price(t)
      +k = S.cost(y,z)
      add(z,S.source(s),S.target(t),Nat.add(p,q),Nat.add(1n+p,Nat.add(q,k)),budget_right(p,q,1n,k,1n,N.succ_le_succ(0n,k,N.zero_le(k))),compose(s,t,tail_eq(x,y,s,t,h)))
    case S.AlignStep{+x,+y,+s} S.DropStep{+z,+t}:
      +p = S.price(s)
      +q = S.price(t)
      +k = S.cost(x,y)
      drop(x,S.source(s),S.target(t),Nat.add(p,q),Nat.add(Nat.add(p,k),1n+q),budget_left(p,q,k,1n,1n,N.le_add_left(1n,k)),compose(s,t,tail_eq(y,z,s,t,h)))
    case S.AlignStep{+x,+y,+s} S.AlignStep{+u,+z,+t}:
      +p = S.price(s)
      +q = S.price(t)
      +a = S.cost(x,y)
      +b = S.cost(u,z)
      pair(x,z,S.source(s),S.target(t),Nat.add(p,q),Nat.add(Nat.add(p,a),Nat.add(q,b)),
        budget_pair(p,q,a,b,S.cost(x,z),align_triangle(x,y,u,z,s,t,h)),compose(s,t,tail_eq(y,u,s,t,h)))

def compose_sound(+a: List<&2,Char>,+c: List<&2,Char>,+n: Nat,r: AtMost(a,c,n)) -> N.le(M.opt(a,c),n):
  match r:
    case Tuple{+s,Tuple{e,Tuple{f,g}}}:
      %e : N.le(M.opt(_,c),n)
      %f : N.le(M.opt(S.source(s),_),n)
      N.le_trans(M.opt(S.source(s),S.target(s)),S.price(s),n,S.sound(s),g)

def right(+b: List<&2,Char>,+c: List<&2,Char>,+l: S.Script,eq: {S.target(l) == b : List<&2,Char>},
  r: S.Witness(b,c,M.opt(b,c))) -> AtMost(S.source(l),c,Nat.add(S.price(l),M.opt(b,c))):
  match r:
    case Tuple{+s,Tuple{e,Tuple{f,g}}}:
      %f : AtMost(S.source(l),_,Nat.add(S.price(l),M.opt(b,c)))
      %g : AtMost(S.source(l),S.target(s),Nat.add(S.price(l),_))
      compose(l,s,Equal.trans(List<&2,Char>,S.target(l),b,S.source(s),eq,Equal.sym(List<&2,Char>,S.source(s),b,e)))

def both(+a: List<&2,Char>,+b: List<&2,Char>,+c: List<&2,Char>,l: S.Witness(a,b,M.opt(a,b)),r: S.Witness(b,c,M.opt(b,c))) ->
  N.le(M.opt(a,c),Nat.add(M.opt(a,b),M.opt(b,c))):
  match l:
    case Tuple{+s,Tuple{e,Tuple{f,g}}}:
      %e : N.le(M.opt(_,c),Nat.add(M.opt(a,b),M.opt(b,c)))
      %g : N.le(M.opt(S.source(s),c),Nat.add(_,M.opt(b,c)))
      compose_sound(S.source(s),c,Nat.add(S.price(s),M.opt(b,c)),right(b,c,s,f,r))

def triangle(+a: List<&2,Char>,+b: List<&2,Char>,+c: List<&2,Char>) -> N.le(M.opt(a,c),Nat.add(M.opt(a,b),M.opt(b,c))):
  both(a,b,c,S.best(a,b),S.best(b,c))
