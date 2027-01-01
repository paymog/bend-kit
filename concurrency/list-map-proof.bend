import Base
import ./concurrency.bend as C

def joined(~A: Type,~B: Type,~f: A -> B,lr: List<A> & List<A>) -> List<B>:
  (l,r) = lr
  List.append(&1,B,List.map(~A,~B,~f,l),List.map(~A,~B,~f,r))

def Cut(~A: Type,~B: Type,~f: A -> B,-xs: List<A>,-n: Nat) -> Type:
  &lr: (List<A> & List<A>) -> {C.split(A,xs,n) == lr : List<A> & List<A>} & {joined(~A,~B,~f,lr) == List.map(~A,~B,~f,xs) : List<B>}

def cut.cons(~A: Type,~B: Type,~f: A -> B,h: A,-t: List<A>,+n: Nat,w: Cut(~A,~B,~f,t,n)) -> Cut(~A,~B,~f,h <> t,1n+n):
  match w:
    case Tuple{Tuple{l,r},Tuple{split_eq,map_eq}}:
      ((h <> l,r),
       Equal.cong(List<A> & List<A>,List<A> & List<A>,p => C.split.cons(A,h,p),C.split(A,t,n),(l,r),split_eq),
       Equal.cong(List<B>,List<B>,ys => f(h) <> ys,joined(~A,~B,~f,(l,r)),List.map(~A,~B,~f,t),map_eq))

def cut(~A: Type,~B: Type,~f: A -> B,xs: List<A>,n: Nat) -> Cut(~A,~B,~f,xs,n):
  match xs n:
    case Nil{} _: ((Nil{},Nil{}),{==},{==})
    case h <> t 0n: ((Nil{},h <> t),{==},{==})
    case h <> t 1n+ +k: cut.cons(~A,~B,~f,h,t,k,cut(~A,~B,~f,t,k))

def at.cut(~A: Type,~B: Type,~f: A -> B,+d: Nat,+m: Nat,+n: Nat,-xs: List<A>,w: Cut(~A,~B,~f,xs,m),
  k: @lr: (List<A> & List<A>) -> {C.par_map.list.go(~A,~B,~f,d,m,n,lr) == joined(~A,~B,~f,lr) : List<B>}) ->
  {C.par_map.list.go(~A,~B,~f,d,m,n,C.split(A,xs,m)) == List.map(~A,~B,~f,xs) : List<B>}:
  match w:
    case Tuple{lr,Tuple{split_eq,map_eq}}:
      %Equal.sym(List<A> & List<A>,C.split(A,xs,m),lr,split_eq) : {C.par_map.list.go(~A,~B,~f,d,m,n,_) == List.map(~A,~B,~f,xs) : List<B>}
      Equal.trans(List<B>,C.par_map.list.go(~A,~B,~f,d,m,n,lr),joined(~A,~B,~f,lr),List.map(~A,~B,~f,xs),k(lr),map_eq)

def both(-B: Type,-a: List<B>,-x: List<B>,-b: List<B>,-y: List<B>,
  ae: {a == x : List<B>},be: {b == y : List<B>}) -> {List.append(&1,B,a,b) == List.append(&1,B,x,y) : List<B>}:
  %Equal.sym(List<B>,a,x,ae) : {List.append(&1,B,_,b) == List.append(&1,B,x,y) : List<B>}
  %Equal.sym(List<B>,b,y,be) : {List.append(&1,B,x,_) == List.append(&1,B,x,y) : List<B>}
  {==}

def go(~A: Type,~B: Type,~f: A -> B,d: Nat,+nl: Nat,+nr: Nat,lr: List<A> & List<A>) ->
  {C.par_map.list.go(~A,~B,~f,d,nl,nr,lr) == joined(~A,~B,~f,lr) : List<B>}:
  match d:
    case 0n:
      (l,r) = lr
      {==}
    case 1n+ +p:
      (l,r) = lr
      +hl = Nat.div(nl,2n)
      +hr = Nat.div(nr,2n)
      both(B,
        C.par_map.list.go(~A,~B,~f,p,hl,Nat.sub(nl,hl),C.split(A,l,hl)),List.map(~A,~B,~f,l),
        C.par_map.list.go(~A,~B,~f,p,hr,Nat.sub(nr,hr),C.split(A,r,hr)),List.map(~A,~B,~f,r),
        at.cut(~A,~B,~f,p,hl,Nat.sub(nl,hl),l,cut(~A,~B,~f,l,hl),go(~A,~B,~f,p,hl,Nat.sub(nl,hl))),
        at.cut(~A,~B,~f,p,hr,Nat.sub(nr,hr),r,cut(~A,~B,~f,r,hr),go(~A,~B,~f,p,hr,Nat.sub(nr,hr))))

def Counted(-A: Type,-xs: List<A>) -> Type:
  &nx: (Nat & List<A>) -> {C.count(A,xs) == nx : Nat & List<A>} & {xs == kept(A,nx) : List<A>}

def kept(-A: Type,nx: Nat & List<A>) -> List<A>:
  (n,xs) = nx
  xs

def count.cons(~A: Type,h: A,-t: List<A>,w: Counted(A,t)) -> Counted(A,h <> t):
  match w:
    case Tuple{Tuple{n,r},Tuple{count_eq,keep_eq}}:
      ((1n+n,h <> r),
       Equal.cong(Nat & List<A>,Nat & List<A>,p => C.count.cons(A,h,p),C.count(A,t),(n,r),count_eq),
       Equal.cong(List<A>,List<A>,s => h <> s,t,r,keep_eq))

def count(~A: Type,xs: List<A>) -> Counted(A,xs):
  match xs:
    case Nil{}: ((0n,Nil{}),{==},{==})
    case h <> t: count.cons(~A,h,t,count(~A,t))

def top(~A: Type,~B: Type,~f: A -> B,d: Nat,nx: Nat & List<A>) ->
  {C.par_map.list.top(~A,~B,~f,d,nx) == List.map(~A,~B,~f,kept(A,nx)) : List<B>}:
  match d:
    case 0n:
      (n,xs) = nx
      {==}
    case 1n+ +p:
      (+n,xs) = nx
      +h = Nat.div(n,2n)
      at.cut(~A,~B,~f,p,h,Nat.sub(n,h),xs,cut(~A,~B,~f,xs,h),go(~A,~B,~f,p,h,Nat.sub(n,h)))

def run.counted(~A: Type,~B: Type,~f: A -> B,+workers: U32,-xs: List<A>,w: Counted(A,xs)) ->
  {C.par_map(~A,~B,~f,workers,xs) == List.map(~A,~B,~f,xs) : List<B>}:
  match w:
    case Tuple{nx,Tuple{count_eq,keep_eq}}:
      %Equal.sym(Nat & List<A>,C.count(A,xs),nx,count_eq) : {C.par_map.list.top(~A,~B,~f,U32.log2(workers),_) == List.map(~A,~B,~f,xs) : List<B>}
      %Equal.sym(List<A>,xs,kept(A,nx),keep_eq) : {C.par_map.list.top(~A,~B,~f,U32.log2(workers),nx) == List.map(~A,~B,~f,_) : List<B>}
      top(~A,~B,~f,U32.log2(workers),nx)

def run(~A: Type,~B: Type,~f: A -> B,+workers: U32,xs: List<A>) ->
  {C.par_map(~A,~B,~f,workers,xs) == List.map(~A,~B,~f,xs) : List<B>}:
  run.counted(~A,~B,~f,workers,xs,count(~A,xs))
