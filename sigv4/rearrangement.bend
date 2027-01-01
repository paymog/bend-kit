import Base

# Adjacent exchanges and pointwise substitutions generate the allowed rearrangements.
type Change is Data:
  Same{}
  Prefix{rest: Change}
  Exchange{}
  Steps{first: Change, second: Change}

def prefix(~A: Data, ~Rename: A -> A -> Data, a: List<&2,A>, b: List<&2,A>,
    tail: List<&2,A> -> List<&2,A> -> Data) -> Data:
  match a b:
    case Con{x,+xs} Con{y,+ys}:
      +Sigma<Rename(x,y), _ => tail(xs,ys)>
    case _ _:
      Empty

def exchange(~A: Data, ~Across: A -> A -> Data, a: List<&2,A>, b: List<&2,A>) -> Data:
  match a:
    case Con{+x,Con{+y,+t}}:
      +Sigma<Across(x,y), _ => {b == y <> x <> t : List<&2,A>}>
    case _:
      Empty

def Rearrange(~A: Data, ~Rename: A -> A -> Data, ~Across: A -> A -> Data, s: Change, +a: List<&2,A>, +b: List<&2,A>) -> Data:
  match s:
    case Same{}:
      {a == b : List<&2,A>}
    case Prefix{rest}:
      prefix(A,Rename,a,b,(x => y => Rearrange(A,Rename,Across,rest,x,y)))
    case Exchange{}:
      exchange(A,Across,a,b)
    case Steps{+left,+right}:
      +Sigma<List<&2,A>, m => +Sigma<Rearrange(A,Rename,Across,left,a,m), _ => Rearrange(A,Rename,Across,right,m,b)>>

def Field() -> Data:
  +Sigma<String, _ => String>

def lower_name(h: Field()) -> String:
  (n,v) = h
  String.to_lower(n)

def field_value(h: Field()) -> String:
  (n,v) = h
  v

def HeaderSpelling(x: Field(), y: Field()) -> Data:
  +p = x
  +q = y
  +Sigma<{lower_name(p) == lower_name(q) : String}, _ => {field_value(p) == field_value(q) : String}>

def HeaderAcross(x: Field(), y: Field()) -> Data:
  {Cmp.is_eq(String.order(lower_name(x),lower_name(y))) == False{} : Bool}

def QuerySpelling(x: String, y: String) -> Data:
  {x == y : String}

def QueryAcross(x: String, y: String) -> Data:
  Unit
