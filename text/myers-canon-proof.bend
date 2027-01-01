import Base
import ./text.bend as T

def drop(~A: Data,n: Nat,xs: List<&2,A>) -> List<&2,A>:
  match n xs:
    case 0n _: xs
    case 1n+p Nil{}: Nil{}
    case 1n+p Con{_,t}: drop(~A,p,t)

def drop_nil(~A: Data,n: Nat) -> {drop(~A,n,Nil{}) == Nil{} : List<&2,A>}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def paired_del(~A: Data,~eq: A -> A -> Bool,+ms: List<&2,T.Move>,a: List<&2,A>,+b: List<&2,A>) ->
  {T.paired(~A,~eq,T.MDel{} <> ms,a,b) == T.paired(~A,~eq,ms,drop(~A,1n,a),b) : Bool}:
  match a:
    case Nil{}: {==}
    case Con{_,_}: {==}

def paired_ins(~A: Data,~eq: A -> A -> Bool,+ms: List<&2,T.Move>,+a: List<&2,A>,b: List<&2,A>) ->
  {T.paired(~A,~eq,T.MIns{} <> ms,a,b) == T.paired(~A,~eq,ms,a,drop(~A,1n,b)) : Bool}:
  match b:
    case Nil{}: {==}
    case Con{_,_}: {==}

def dels(~A: Data,~eq: A -> A -> Bool,d: Nat,+ms: List<&2,T.Move>,+a: List<&2,A>,+b: List<&2,A>) ->
  {T.paired(~A,~eq,List.append(&2,T.Move,List.replicate(T.Move,d,T.MDel{}),ms),a,b) == T.paired(~A,~eq,ms,drop(~A,d,a),b) : Bool}:
  match d a:
    case 0n _: {==}
    case 1n+ +p Nil{}:
      +pre = List.append(&2,T.Move,List.replicate(T.Move,p,T.MDel{}),ms)
      %Equal.sym(Bool,T.paired(~A,~eq,T.MDel{} <> pre,Nil{},b),T.paired(~A,~eq,pre,Nil{},b),paired_del(~A,~eq,pre,Nil{},b)) : {_ == T.paired(~A,~eq,ms,Nil{},b) : Bool}
      %drop_nil(~A,p) : {T.paired(~A,~eq,pre,Nil{},b) == T.paired(~A,~eq,ms,_,b) : Bool}
      dels(~A,~eq,p,ms,Nil{},b)
    case 1n+p Con{_,xs}: dels(~A,~eq,p,ms,xs,b)

def ins(~A: Data,~eq: A -> A -> Bool,i: Nat,+ms: List<&2,T.Move>,+a: List<&2,A>,+b: List<&2,A>) ->
  {T.paired(~A,~eq,List.append(&2,T.Move,List.replicate(T.Move,i,T.MIns{}),ms),a,b) == T.paired(~A,~eq,ms,a,drop(~A,i,b)) : Bool}:
  match i b:
    case 0n _: {==}
    case 1n+ +p Nil{}:
      +pre = List.append(&2,T.Move,List.replicate(T.Move,p,T.MIns{}),ms)
      %Equal.sym(Bool,T.paired(~A,~eq,T.MIns{} <> pre,a,Nil{}),T.paired(~A,~eq,pre,a,Nil{}),paired_ins(~A,~eq,pre,a,Nil{})) : {_ == T.paired(~A,~eq,ms,a,Nil{}) : Bool}
      %drop_nil(~A,p) : {T.paired(~A,~eq,pre,a,Nil{}) == T.paired(~A,~eq,ms,a,_) : Bool}
      ins(~A,~eq,p,ms,a,Nil{})
    case 1n+p Con{_,ys}: ins(~A,~eq,p,ms,a,ys)

def flush(~A: Data,~eq: A -> A -> Bool,+d: Nat,+i: Nat,+ms: List<&2,T.Move>,+a: List<&2,A>,+b: List<&2,A>) ->
  {T.paired(~A,~eq,T.canon.flush(d,i,ms),a,b) == T.paired(~A,~eq,ms,drop(~A,d,a),drop(~A,i,b)) : Bool}:
  +tail = List.append(&2,T.Move,List.replicate(T.Move,i,T.MIns{}),ms)
  +a2 = drop(~A,d,a)
  Equal.trans(Bool,T.paired(~A,~eq,T.canon.flush(d,i,ms),a,b),T.paired(~A,~eq,tail,a2,b),T.paired(~A,~eq,ms,a2,drop(~A,i,b)),
    dels(~A,~eq,d,tail,a,b),ins(~A,~eq,i,ms,a2,b))

def drop_next(~A: Data,n: Nat,+xs: List<&2,A>) -> {drop(~A,1n+n,xs) == drop(~A,1n,drop(~A,n,xs)) : List<&2,A>}:
  match n xs:
    case 0n _: {==}
    case 1n+_ Nil{}: {==}
    case 1n+p Con{_,t}: drop_next(~A,p,t)

def same_step(~A: Data,~eq: A -> A -> Bool,+ms: List<&2,T.Move>,+t: List<&2,T.Move>,a: List<&2,A>,b: List<&2,A>,
  ih: @+x: List<&2,A> -> @+y: List<&2,A> -> {T.paired(~A,~eq,ms,x,y) == T.paired(~A,~eq,t,x,y) : Bool}) ->
  {T.paired(~A,~eq,T.MSame{} <> ms,a,b) == T.paired(~A,~eq,T.MSame{} <> t,a,b) : Bool}:
  match a b:
    case Con{+x,+xs} Con{+y,+ys}:
      Equal.cong(Bool,Bool,p => Bool.and(eq(x,y),p),T.paired(~A,~eq,ms,xs,ys),T.paired(~A,~eq,t,xs,ys),ih(xs,ys))
    case Nil{} _: ih(Nil{},b)
    case Con{+x,+xs} Nil{}: ih(x <> xs,Nil{})

def paired_canon(~A: Data,~eq: A -> A -> Bool,ms: List<&2,T.Move>,+d: Nat,+i: Nat,+a: List<&2,A>,+b: List<&2,A>) ->
  {T.paired(~A,~eq,T.canon(ms,d,i),a,b) == T.paired(~A,~eq,ms,drop(~A,d,a),drop(~A,i,b)) : Bool}:
  match ms:
    case Nil{}: flush(~A,~eq,d,i,Nil{},a,b)
    case Con{T.MSame{},+t}:
      +ms2 : List<&2,T.Move> = T.MSame{} <> T.canon(t,0n,0n)
      +a2 = drop(~A,d,a)
      +b2 = drop(~A,i,b)
      %Equal.sym(Bool,T.paired(~A,~eq,T.canon.flush(d,i,ms2),a,b),T.paired(~A,~eq,ms2,a2,b2),flush(~A,~eq,d,i,ms2,a,b)) :
        {_ == T.paired(~A,~eq,T.MSame{} <> t,a2,b2) : Bool}
      same_step(~A,~eq,T.canon(t,0n,0n),t,a2,b2,x => y => paired_canon(~A,~eq,t,0n,0n,x,y))
    case Con{T.MDel{},+t}:
      +a2 = drop(~A,d,a)
      +b2 = drop(~A,i,b)
      %Equal.sym(Bool,T.paired(~A,~eq,T.MDel{} <> t,a2,b2),T.paired(~A,~eq,t,drop(~A,1n,a2),b2),paired_del(~A,~eq,t,a2,b2)) :
        {T.paired(~A,~eq,T.canon(t,1n+d,i),a,b) == _ : Bool}
      %drop_next(~A,d,a) : {T.paired(~A,~eq,T.canon(t,1n+d,i),a,b) == T.paired(~A,~eq,t,_,b2) : Bool}
      paired_canon(~A,~eq,t,1n+d,i,a,b)
    case Con{T.MIns{},+t}:
      +a2 = drop(~A,d,a)
      +b2 = drop(~A,i,b)
      %Equal.sym(Bool,T.paired(~A,~eq,T.MIns{} <> t,a2,b2),T.paired(~A,~eq,t,a2,drop(~A,1n,b2)),paired_ins(~A,~eq,t,a2,b2)) :
        {T.paired(~A,~eq,T.canon(t,d,1n+i),a,b) == _ : Bool}
      %drop_next(~A,i,b) : {T.paired(~A,~eq,T.canon(t,d,1n+i),a,b) == T.paired(~A,~eq,t,a2,_) : Bool}
      paired_canon(~A,~eq,t,d,1n+i,a,b)
