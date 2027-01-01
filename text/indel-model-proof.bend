import Base
import ./text.bend as T
import ./distance-script-proof.bend as D
import bend-mathlib@0.8.0.0/nat.bend as N

def cell(equal: Bool,+del: Nat,+ins: Nat,+both: Nat) -> Nat:
  match equal:
    case True{}: Nat.min(Nat.min(1n+del,1n+ins),both)
    case False{}: Nat.min(1n+del,1n+ins)

# A reference distance without substitutions. The diagonal is legal only for equal items.
def optimal(+a: List<&2,Char>,+b: List<&2,Char>) -> Nat:
  match a b:
    case Nil{} _: List.length(&2,Char,b)
    case Con{x,xs} Nil{}: List.length(&2,Char,x <> xs)
    case Con{+x,+xs} Con{+y,+ys}:
      cell(Char.is_eq(x,y),optimal(xs,y <> ys),optimal(x <> xs,ys),optimal(xs,ys))

def Aligned(es: List<&2,T.Edit<Char>>) -> Type:
  match es:
    case Nil{}: Unit
    case Con{T.Del{_},t}: Aligned(t)
    case Con{T.Ins{_},t}: Aligned(t)
    case Con{T.Same{x,y},t}: {Char.is_eq(x,y) == True{} : Bool} & Aligned(t)

def cell_del(equal: Bool,+d: Nat,+i: Nat,+s: Nat) -> N.le(cell(equal,d,i,s),1n+d):
  match equal:
    case False{}: N.min_le_left(1n+d,1n+i)
    case True{}: N.le_trans(Nat.min(Nat.min(1n+d,1n+i),s),Nat.min(1n+d,1n+i),1n+d,
      N.min_le_left(Nat.min(1n+d,1n+i),s),N.min_le_left(1n+d,1n+i))

def cell_ins(equal: Bool,+d: Nat,+i: Nat,+s: Nat) -> N.le(cell(equal,d,i,s),1n+i):
  match equal:
    case False{}: N.min_le_right(1n+d,1n+i)
    case True{}: N.le_trans(Nat.min(Nat.min(1n+d,1n+i),s),Nat.min(1n+d,1n+i),1n+i,
      N.min_le_left(Nat.min(1n+d,1n+i),s),N.min_le_right(1n+d,1n+i))

def empty_right(a: List<&2,Char>) -> {optimal(a,Nil{}) == List.length(&2,Char,a) : Nat}:
  match a:
    case Nil{}: {==}
    case Con{_,_}: {==}

def del_bound(+x: Char,+a: List<&2,Char>,b: List<&2,Char>) -> N.le(optimal(x <> a,b),1n+optimal(a,b)):
  match b:
    case Nil{}:
      %Equal.sym(Nat,optimal(a,Nil{}),List.length(&2,Char,a),empty_right(a)) : N.le(1n+List.length(&2,Char,a),1n+_)
      N.le_refl(1n+List.length(&2,Char,a))
    case Con{+y,+ys}:
      cell_del(Char.is_eq(x,y),optimal(a,y <> ys),optimal(x <> a,ys),optimal(a,ys))

def ins_bound(+y: Char,a: List<&2,Char>,+b: List<&2,Char>) -> N.le(optimal(a,y <> b),1n+optimal(a,b)):
  match a:
    case Nil{}: N.le_refl(1n+List.length(&2,Char,b))
    case Con{+x,+xs}:
      cell_ins(Char.is_eq(x,y),optimal(xs,y <> b),optimal(x <> xs,b),optimal(xs,b))

def align_bound(+x: Char,+y: Char,+a: List<&2,Char>,+b: List<&2,Char>,h: {Char.is_eq(x,y) == True{} : Bool}) ->
  N.le(optimal(x <> a,y <> b),optimal(a,b)):
  %Equal.sym(Bool,Char.is_eq(x,y),True{},h) : N.le(cell(_,optimal(a,y <> b),optimal(x <> a,b),optimal(a,b)),optimal(a,b))
  N.min_le_right(Nat.min(1n+optimal(a,y <> b),1n+optimal(x <> a,b)),optimal(a,b))

def price(es: List<&2,T.Edit<Char>>) -> Nat:
  match es:
    case Nil{}: 0n
    case Con{T.Same{_,_},t}: price(t)
    case Con{_,t}: 1n+price(t)

def lower_bound(es: List<&2,T.Edit<Char>>,h: Aligned(es)) -> N.le(optimal(T.before(Char,es),T.after(Char,es)),price(es)):
  match es:
    case Nil{}: {==}
    case Con{T.Del{+x},+t}:
      +a = T.before(Char,t)
      +b = T.after(Char,t)
      +d = optimal(a,b)
      N.le_trans(optimal(x <> a,b),1n+d,1n+price(t),del_bound(x,a,b),N.succ_le_succ(d,price(t),lower_bound(t,h)))
    case Con{T.Ins{+y},+t}:
      +a = T.before(Char,t)
      +b = T.after(Char,t)
      +d = optimal(a,b)
      N.le_trans(optimal(a,y <> b),1n+d,1n+price(t),ins_bound(y,a,b),N.succ_le_succ(d,price(t),lower_bound(t,h)))
    case Con{T.Same{+x,+y},+t}:
      (e,rest) = h
      +a = T.before(Char,t)
      +b = T.after(Char,t)
      N.le_trans(optimal(x <> a,y <> b),optimal(a,b),price(t),align_bound(x,y,a,b,e),lower_bound(t,rest))

def Witness(+a: List<&2,Char>,+b: List<&2,Char>,+k: Nat) -> Type:
  &es: List<&2,T.Edit<Char>> ->
    {T.before(Char,es) == a : List<&2,Char>} & {T.after(Char,es) == b : List<&2,Char>} &
    {price(es) == k : Nat} & Aligned(es)

def add_del(+x: Char,+a: List<&2,Char>,+b: List<&2,Char>,+k: Nat,w: Witness(a,b,k)) -> Witness(x <> a,b,1n+k):
  match w:
    case Tuple{+es,Tuple{e,Tuple{f,Tuple{g,h}}}}:
      (T.Del{x} <> es,(D.cons(x,T.before(Char,es),a,e),(f,(Equal.cong(Nat,Nat,n => 1n+n,price(es),k,g),h))))

def add_ins(+y: Char,+a: List<&2,Char>,+b: List<&2,Char>,+k: Nat,w: Witness(a,b,k)) -> Witness(a,y <> b,1n+k):
  match w:
    case Tuple{+es,Tuple{e,Tuple{f,Tuple{g,h}}}}:
      (T.Ins{y} <> es,(e,(D.cons(y,T.after(Char,es),b,f),(Equal.cong(Nat,Nat,n => 1n+n,price(es),k,g),h))))

def add_same(+x: Char,+y: Char,+a: List<&2,Char>,+b: List<&2,Char>,+k: Nat,
  ok: {Char.is_eq(x,y) == True{} : Bool},w: Witness(a,b,k)) -> Witness(x <> a,y <> b,k):
  match w:
    case Tuple{+es,Tuple{e,Tuple{f,Tuple{g,h}}}}:
      (T.Same{x,y} <> es,(D.cons(x,T.before(Char,es),a,e),(D.cons(y,T.after(Char,es),b,f),(g,(ok,h)))))

def all_del(a: List<&2,Char>) -> Witness(a,Nil{},List.length(&2,Char,a)):
  match a:
    case Nil{}: (Nil{},({==},({==},({==},Unit{}))))
    case Con{+x,+t}: add_del(x,t,Nil{},List.length(&2,Char,t),all_del(t))

def all_ins(b: List<&2,Char>) -> Witness(Nil{},b,List.length(&2,Char,b)):
  match b:
    case Nil{}: (Nil{},({==},({==},({==},Unit{}))))
    case Con{+y,+t}: add_ins(y,Nil{},t,List.length(&2,Char,t),all_ins(t))

def choose_at(first: Bool,+a: List<&2,Char>,+b: List<&2,Char>,+m: Nat,+n: Nat,e: {Nat.min(m,n) == Bool.pick(Nat,first,m,n) : Nat},
  left: Unit -> Witness(a,b,m),right: Unit -> Witness(a,b,n)) -> Witness(a,b,Nat.min(m,n)):
  match first:
    case True{}:
      %Equal.sym(Nat,Nat.min(m,n),m,e) : Witness(a,b,_)
      left(Unit{})
    case False{}:
      %Equal.sym(Nat,Nat.min(m,n),n,e) : Witness(a,b,_)
      right(Unit{})

def choose(+a: List<&2,Char>,+b: List<&2,Char>,+m: Nat,+n: Nat,p: D.Choice(m,n),
  left: Unit -> Witness(a,b,m),right: Unit -> Witness(a,b,n)) -> Witness(a,b,Nat.min(m,n)):
  (first,e) = p
  choose_at(first,a,b,m,n,e,left,right)

def choose_cell(equal: Bool,+x: Char,+y: Char,+a: List<&2,Char>,+b: List<&2,Char>,+del: Nat,+ins: Nat,+both: Nat,
  e: {Char.is_eq(x,y) == equal : Bool},left: Unit -> Witness(x <> a,y <> b,1n+del),
  right: Unit -> Witness(x <> a,y <> b,1n+ins),diagonal: Unit -> Witness(a,b,both)) ->
  Witness(x <> a,y <> b,cell(equal,del,ins,both)):
  match equal:
    case False{}: choose(x <> a,y <> b,1n+del,1n+ins,D.choice(1n+del,1n+ins),left,right)
    case True{}:
      +k = Nat.min(1n+del,1n+ins)
      choose(x <> a,y <> b,k,both,D.choice(k,both),
        _ => choose(x <> a,y <> b,1n+del,1n+ins,D.choice(1n+del,1n+ins),left,right),
        _ => add_same(x,y,a,b,both,e,diagonal(Unit{})))

def attained(+a: List<&2,Char>,+b: List<&2,Char>) -> Witness(a,b,optimal(a,b)):
  match a b:
    case Nil{} _: all_ins(b)
    case Con{+x,+t} Nil{}: all_del(x <> t)
    case Con{+x,+xs} Con{+y,+ys}:
      +d = optimal(xs,y <> ys)
      +i = optimal(x <> xs,ys)
      choose_cell(Char.is_eq(x,y),x,y,xs,ys,d,i,optimal(xs,ys),{==},
        _ => add_del(x,xs,y <> ys,d,attained(xs,y <> ys)),
        _ => add_ins(y,x <> xs,ys,i,attained(x <> xs,ys)),
        _ => attained(xs,ys))
