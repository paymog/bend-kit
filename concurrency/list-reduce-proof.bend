import Base
import ./concurrency.bend as C

def Assoc(~A: Type,~f: A -> A -> A) -> Type:
  @a:A -> @b:A -> @c:A -> {f(f(a,b),c) == f(a,f(b,c)) : A}

def Left(~A: Type,~f: A -> A -> A,-z: A) -> Type:
  @a:A -> {f(z,a) == a : A}

def Right(~A: Type,~f: A -> A -> A,-z: A) -> Type:
  @a:A -> {f(a,z) == a : A}

def linear(-A: Data,xs: List<&2,A>) -> List<A>:
  match xs:
    case Nil{}: Nil{}
    case h <> t: h <> linear(A,t)

def Snapshot(-A: Data,-xs: List<A>) -> Type:
  &ys: List<&2,A> -> {linear(A,ys) == xs : List<A>} & Unit

def snapshot.cons(-A: Data,+h: A,-t: List<A>,w: Snapshot(A,t)) -> Snapshot(A,h <> t):
  match w:
    case Tuple{+ys,Tuple{e,u}}:
      (h <> ys,Equal.cong(List<A>,List<A>,xs => h <> xs,linear(A,ys),t,e),Unit{})

def snapshot(-A: Data,xs: List<A>) -> Snapshot(A,xs):
  match xs:
    case Nil{}: (Nil{},{==},Unit{})
    case +h <> t: snapshot.cons(A,h,t,snapshot(A,t))

def join(-A: Data,ls: List<&2,A> & List<&2,A>) -> List<&2,A>:
  (l,r) = ls
  List.append(&2,A,l,r)

def view(-A: Data,p: List<&2,A> & List<&2,A>) -> List<A> & List<A>:
  (l,r) = p
  (linear(A,l),linear(A,r))

def Cut(-A: Data,-xs: List<&2,A>,-n: Nat) -> Type:
  &p: (List<&2,A> & List<&2,A>) -> {C.split(A,linear(A,xs),n) == view(A,p) : List<A> & List<A>} & {join(A,p) == xs : List<&2,A>}

def cut.cons(-A: Data,+h: A,+t: List<&2,A>,+n: Nat,w: Cut(A,t,n)) -> Cut(A,h <> t,1n+n):
  match w:
    case Tuple{Tuple{l,r},Tuple{split_eq,join_eq}}:
      ((h <> l,r),
       Equal.cong(List<A> & List<A>,List<A> & List<A>,p => C.split.cons(A,h,p),C.split(A,linear(A,t),n),view(A,(l,r)),split_eq),
       Equal.cong(List<&2,A>,List<&2,A>,p => h <> p,join(A,(l,r)),t,join_eq))

def cut(-A: Data,+xs: List<&2,A>,n: Nat) -> Cut(A,xs,n):
  match xs n:
    case Nil{} _: ((Nil{},Nil{}),{==},{==})
    case +h <> +t 0n: ((Nil{},h <> t),{==},{==})
    case +h <> +t 1n+ +p: cut.cons(A,h,t,p,cut(A,t,p))

def fold(~A: Data,~f: A -> A -> A,xs: List<&2,A>,z: A) -> A:
  C.fold(~A,~f,linear(A,xs),z)

def append(~A: Data,~f: A -> A -> A,xs: List<&2,A>,+ys: List<&2,A>,+z: A) ->
  {fold(~A,~f,List.append(&2,A,xs,ys),z) == fold(~A,~f,ys,fold(~A,~f,xs,z)) : A}:
  match xs:
    case Nil{}: {==}
    case h <> t: append(~A,~f,t,ys,f(z,h))

def shift(~A: Data,~f: A -> A -> A,~assoc: Assoc(~A,~f),+xs: List<&2,A>,+a: A,+b: A) ->
  {fold(~A,~f,xs,f(a,b)) == f(a,fold(~A,~f,xs,b)) : A}:
  match xs:
    case Nil{}: {==}
    case +h <> +t:
      %Equal.sym(A,f(f(a,b),h),f(a,f(b,h)),assoc(a,b,h)) : {fold(~A,~f,t,_) == f(a,fold(~A,~f,t,f(b,h))) : A}
      shift(~A,~f,~assoc,t,a,f(b,h))

def merged(~A: Data,~f: A -> A -> A,~z: A,~assoc: Assoc(~A,~f),~unit: @a:A -> {f(a,z) == a : A},+l: List<&2,A>,+r: List<&2,A>) ->
  {f(fold(~A,~f,l,z),fold(~A,~f,r,z)) == fold(~A,~f,List.append(&2,A,l,r),z) : A}:
  +x = fold(~A,~f,l,z)
  %Equal.sym(A,fold(~A,~f,List.append(&2,A,l,r),z),fold(~A,~f,r,x),append(~A,~f,l,r,z)) : {f(x,fold(~A,~f,r,z)) == _ : A}
  Equal.trans(A,f(x,fold(~A,~f,r,z)),fold(~A,~f,r,f(x,z)),fold(~A,~f,r,x),
    Equal.sym(A,fold(~A,~f,r,f(x,z)),f(x,fold(~A,~f,r,z)),shift(~A,~f,~assoc,r,x,z)),
    Equal.cong(A,A,v => fold(~A,~f,r,v),f(x,z),x,unit(x)))

def at.cut(~A: Data,~f: A -> A -> A,+z: A,+d: Nat,+m: Nat,+n: Nat,+xs: List<&2,A>,w: Cut(A,xs,m),
  k: @+l:List<&2,A> -> @+r:List<&2,A> -> {C.par_reduce.list.go(~A,~f,d,m,n,z,view(A,(l,r))) == fold(~A,~f,List.append(&2,A,l,r),z) : A}) ->
  {C.par_reduce.list.go(~A,~f,d,m,n,z,C.split(A,linear(A,xs),m)) == fold(~A,~f,xs,z) : A}:
  match w:
    case Tuple{Tuple{l,r},Tuple{split_eq,join_eq}}:
      %Equal.sym(List<A> & List<A>,C.split(A,linear(A,xs),m),view(A,(l,r)),split_eq) : {C.par_reduce.list.go(~A,~f,d,m,n,z,_) == fold(~A,~f,xs,z) : A}
      %join_eq : {C.par_reduce.list.go(~A,~f,d,m,n,z,view(A,(l,r))) == fold(~A,~f,_,z) : A}
      k(l,r)

def both(~A: Data,~f: A -> A -> A,~z: A,~assoc: Assoc(~A,~f),~unit: @a:A -> {f(a,z) == a : A},+l: List<&2,A>,+r: List<&2,A>,+a: A,+b: A,
  ae: {a == fold(~A,~f,l,z) : A},be: {b == fold(~A,~f,r,z) : A}) -> {f(a,b) == fold(~A,~f,List.append(&2,A,l,r),z) : A}:
  %Equal.sym(A,a,fold(~A,~f,l,z),ae) : {f(_,b) == fold(~A,~f,List.append(&2,A,l,r),z) : A}
  %Equal.sym(A,b,fold(~A,~f,r,z),be) : {f(fold(~A,~f,l,z),_) == fold(~A,~f,List.append(&2,A,l,r),z) : A}
  merged(~A,~f,~z,~assoc,~unit,l,r)

def go(~A: Data,~f: A -> A -> A,~z: A,~assoc: Assoc(~A,~f),~unit: @a:A -> {f(a,z) == a : A},d: Nat,+nl: Nat,+nr: Nat,+l: List<&2,A>,+r: List<&2,A>) ->
  {C.par_reduce.list.go(~A,~f,d,nl,nr,z,view(A,(l,r))) == fold(~A,~f,List.append(&2,A,l,r),z) : A}:
  match d:
    case 0n: merged(~A,~f,~z,~assoc,~unit,l,r)
    case 1n+ +p:
      +hl = Nat.div(nl,2n)
      +hr = Nat.div(nr,2n)
      +tl = Nat.sub(nl,hl)
      +tr = Nat.sub(nr,hr)
      +a = C.par_reduce.list.go(~A,~f,p,hl,tl,z,C.split(A,linear(A,l),hl))
      +b = C.par_reduce.list.go(~A,~f,p,hr,tr,z,C.split(A,linear(A,r),hr))
      both(~A,~f,~z,~assoc,~unit,l,r,a,b,
        at.cut(~A,~f,z,p,hl,tl,l,cut(A,l,hl),go(~A,~f,~z,~assoc,~unit,p,hl,tl)),
        at.cut(~A,~f,z,p,hr,tr,r,cut(A,r,hr),go(~A,~f,~z,~assoc,~unit,p,hr,tr)))

def count(-A: Data,+xs: List<&2,A>) -> {C.count(A,linear(A,xs)) == (List.length(&2,A,xs),linear(A,xs)) : Nat & List<A>}:
  match xs:
    case Nil{}: {==}
    case +h <> +t:
      Equal.cong(Nat & List<A>,Nat & List<A>,p => C.count.cons(A,h,p),C.count(A,linear(A,t)),(List.length(&2,A,t),linear(A,t)),count(A,t))

def top(~A: Data,~f: A -> A -> A,~z: A,~assoc: Assoc(~A,~f),~unit: @a:A -> {f(a,z) == a : A},d: Nat,+n: Nat,+xs: List<&2,A>) ->
  {C.par_reduce.list.top(~A,~f,d,z,(n,linear(A,xs))) == fold(~A,~f,xs,z) : A}:
  match d:
    case 0n: {==}
    case 1n+ +p:
      +h = Nat.div(n,2n)
      +t = Nat.sub(n,h)
      at.cut(~A,~f,z,p,h,t,xs,cut(A,xs,h),go(~A,~f,~z,~assoc,~unit,p,h,t))

def model(~A: Data,~f: A -> A -> A,~z: A,~assoc: Assoc(~A,~f),~unit: @a:A -> {f(a,z) == a : A},+workers: U32,+xs: List<&2,A>) ->
  {C.par_reduce(~A,~f,workers,z,linear(A,xs)) == fold(~A,~f,xs,z) : A}:
  +n = List.length(&2,A,xs)
  %Equal.sym(Nat & List<A>,C.count(A,linear(A,xs)),(n,linear(A,xs)),count(A,xs)) : {C.par_reduce.list.top(~A,~f,U32.log2(workers),z,_) == fold(~A,~f,xs,z) : A}
  top(~A,~f,~z,~assoc,~unit,U32.log2(workers),n,xs)

def from.snapshot(~A: Data,~f: A -> A -> A,~z: A,~assoc: Assoc(~A,~f),~unit: @a:A -> {f(a,z) == a : A},+workers: U32,-xs: List<A>,w: Snapshot(A,xs)) ->
  {C.par_reduce(~A,~f,workers,z,xs) == C.fold(~A,~f,xs,z) : A}:
  match w:
    case Tuple{+ys,Tuple{e,u}}:
      %e : {C.par_reduce(~A,~f,workers,z,_) == C.fold(~A,~f,_,z) : A}
      model(~A,~f,~z,~assoc,~unit,workers,ys)

def run(~A: Data,~f: A -> A -> A,~z: A,~assoc: Assoc(~A,~f),~unit: @a:A -> {f(a,z) == a : A},+workers: U32,xs: List<A>) ->
  {C.par_reduce(~A,~f,workers,z,xs) == C.fold(~A,~f,xs,z) : A}:
  from.snapshot(~A,~f,~z,~assoc,~unit,workers,xs,snapshot(A,xs))
