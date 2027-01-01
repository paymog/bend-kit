import Base

def Lower(~A: Data, ~le: A -> A -> Bool, x: A, ys: List<&2, A>) -> Data:
  match ys:
    case Nil{}:
      Unit
    case Con{y, t}:
      {le(x, y) == True{} : Bool}

def Sorted(~A: Data, ~le: A -> A -> Bool, xs: List<&2, A>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, +t}:
      +Sigma<Lower(A, le, x, t), _ => Sorted(A, le, t)>

def select.if(~A: Data, yes: Bool, x: A, t: List<&2, A>) -> List<&2, A>:
  match yes:
    case True{}:
      x <> t
    case False{}:
      t

def select(~A: Data, ~key: A -> A -> Bool, +k: A, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, t}:
      select.if(A, key(k, x), x, select(A, key, k, t))

def append(~A: Data, +xs: List<&2, A>, +ys: List<&2, A>) -> List<&2, A>:
  List.append(&2, A, xs, ys)

def len(~A: Data, xs: List<&2, A>) -> Nat:
  List.length(&2, A, xs)
