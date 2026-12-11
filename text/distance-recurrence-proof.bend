import Base
import ./distance-model-proof.bend as D

# The three choices are deletion, insertion, and pairing the leading items.
def optimal(~A: Data,~eq: A -> A -> Bool,+a: List<&2,A>,+b: List<&2,A>) -> Nat:
  match a b:
    case Nil{} _: List.length(&2,A,b)
    case _ Nil{}: List.length(&2,A,a)
    case Con{+x,+xs} Con{+y,+ys}:
      D.cell(optimal(~A,~eq,xs,y <> ys),optimal(~A,~eq,x <> xs,ys),optimal(~A,~eq,xs,ys),eq(x,y))

def reverse_onto(-A: Data,xs: List<&2,A>,out: List<&2,A>) -> List<&2,A>:
  match xs:
    case Nil{}: out
    case Con{x,t}: reverse_onto(A,t,x <> out)

def columns(~A: Data,~eq: A -> A -> Bool,+a: List<&2,A>,b: List<&2,A>,+prefix: List<&2,A>) -> List<&2,Nat>:
  match b:
    case Nil{}: Nil{}
    case Con{+y,t}:
      +next : List<&2,A> = y <> prefix
      optimal(~A,~eq,a,next) <> columns(~A,~eq,a,t,next)

def matrix_row(~A: Data,~eq: A -> A -> Bool,+a: List<&2,A>,+prefix: List<&2,A>,b: List<&2,A>) -> List<&2,Nat>:
  optimal(~A,~eq,a,prefix) <> columns(~A,~eq,a,b,prefix)

def next_columns(~A: Data,~eq: A -> A -> Bool,+x: A,+a: List<&2,A>,+b: List<&2,A>,+prefix: List<&2,A>) ->
  {D.row(~A,~eq,b,columns(~A,~eq,a,b,prefix),x,optimal(~A,~eq,a,prefix),optimal(~A,~eq,x <> a,prefix)) == columns(~A,~eq,x <> a,b,prefix) : List<&2,Nat>}:
  match b:
    case Nil{}: {==}
    case Con{+y,+t}:
      +q : List<&2,A> = y <> prefix
      +c = optimal(~A,~eq,x <> a,q)
      Equal.cong(List<&2,Nat>,List<&2,Nat>,r => c <> r,
        D.row(~A,~eq,t,columns(~A,~eq,a,t,q),x,optimal(~A,~eq,a,q),c),columns(~A,~eq,x <> a,t,q),next_columns(~A,~eq,x,a,t,q))

def last_column(~A: Data,~eq: A -> A -> Bool,+a: List<&2,A>,+b: List<&2,A>,+prefix: List<&2,A>) ->
  {D.last(columns(~A,~eq,a,b,prefix),optimal(~A,~eq,a,prefix)) == optimal(~A,~eq,a,reverse_onto(A,b,prefix)) : Nat}:
  match b:
    case Nil{}: {==}
    case Con{+y,t}: last_column(~A,~eq,a,t,y <> prefix)

def empty_left(~A: Data,~eq: A -> A -> Bool,+xs: List<&2,A>) -> {optimal(~A,~eq,Nil{},xs) == List.length(&2,A,xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{x,t}: {==}

def empty_right(~A: Data,~eq: A -> A -> Bool,+xs: List<&2,A>) -> {optimal(~A,~eq,xs,Nil{}) == List.length(&2,A,xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{x,t}: {==}

def initial(~A: Data,~eq: A -> A -> Bool,+b: List<&2,A>,+prefix: List<&2,A>) ->
  {D.initial(List.length(&2,A,b),List.length(&2,A,prefix)) == matrix_row(~A,~eq,Nil{},prefix,b) : List<&2,Nat>}:
  match b:
    case Nil{}:
      %Equal.sym(Nat,optimal(~A,~eq,Nil{},prefix),List.length(&2,A,prefix),empty_left(~A,~eq,prefix)) :
        {D.initial(0n,List.length(&2,A,prefix)) == _ <> Nil{} : List<&2,Nat>}
      {==}
    case Con{+y,+t}:
      +n = List.length(&2,A,prefix)
      +next : List<&2,A> = y <> prefix
      +a = D.initial(List.length(&2,A,t),1n+n)
      +b = matrix_row(~A,~eq,Nil{},next,t)
      +start = optimal(~A,~eq,Nil{},prefix)
      %Equal.sym(Nat,start,n,empty_left(~A,~eq,prefix)) :
        {n <> a == _ <> b : List<&2,Nat>}
      Equal.cong(List<&2,Nat>,List<&2,Nat>,r => n <> r,a,b,initial(~A,~eq,t,next))

def all_rows(~A: Data,~eq: A -> A -> Bool,+a: List<&2,A>,+ar: List<&2,A>,+b: List<&2,A>) ->
  {D.go(~A,~eq,a,b,matrix_row(~A,~eq,ar,Nil{},b),List.length(&2,A,ar)) == optimal(~A,~eq,reverse_onto(A,a,ar),reverse_onto(A,b,Nil{})) : Nat}:
  match a:
    case Nil{}: last_column(~A,~eq,ar,b,Nil{})
    case Con{+x,+t}:
      +q : List<&2,A> = x <> ar
      +n = List.length(&2,A,q)
      +c = D.row(~A,~eq,b,columns(~A,~eq,ar,b,Nil{}),x,optimal(~A,~eq,ar,Nil{}),n)
      +d = columns(~A,~eq,q,b,Nil{})
      +z = optimal(~A,~eq,reverse_onto(A,t,q),reverse_onto(A,b,Nil{}))
      +next = optimal(~A,~eq,q,Nil{})
      +en = empty_right(~A,~eq,q)
      +ec : {c == d : List<&2,Nat>} =
        (%en : {D.row(~A,~eq,b,columns(~A,~eq,ar,b,Nil{}),x,optimal(~A,~eq,ar,Nil{}),_) == d : List<&2,Nat>}
         next_columns(~A,~eq,x,ar,b,Nil{}))
      +er : {n <> c == next <> d : List<&2,Nat>} =
        (%en : {n <> c == _ <> d : List<&2,Nat>}
         Equal.cong(List<&2,Nat>,List<&2,Nat>,r => n <> r,c,d,ec))
      Equal.trans(Nat,D.go(~A,~eq,t,b,n <> c,n),D.go(~A,~eq,t,b,next <> d,n),z,
        Equal.cong(List<&2,Nat>,Nat,r => D.go(~A,~eq,t,b,r,n),n <> c,next <> d,er),all_rows(~A,~eq,t,q,b))

def distance(~A: Data,~eq: A -> A -> Bool,+a: List<&2,A>,+b: List<&2,A>) ->
  {D.distance(~A,~eq,a,b) == optimal(~A,~eq,reverse_onto(A,a,Nil{}),reverse_onto(A,b,Nil{})) : Nat}:
  +p = D.initial(List.length(&2,A,b),0n)
  +q = matrix_row(~A,~eq,Nil{},Nil{},b)
  Equal.trans(Nat,D.distance(~A,~eq,a,b),D.go(~A,~eq,a,b,q,0n),optimal(~A,~eq,reverse_onto(A,a,Nil{}),reverse_onto(A,b,Nil{})),
    Equal.cong(List<&2,Nat>,Nat,r => D.go(~A,~eq,a,b,r,0n),p,q,initial(~A,~eq,b,Nil{})),all_rows(~A,~eq,a,Nil{},b))
