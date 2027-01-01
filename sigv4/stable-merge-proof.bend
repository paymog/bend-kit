import Base

# The production merge accumulates the output in reverse. Expose its head
# recurrence without assuming sorted inputs or sufficient merge fuel.
def merge(~A: Data, ~le: A -> A -> Bool, +f: Nat, a: List<&2, A>, b: List<&2, A>) -> List<&2, A>:
  List.merge.go(A, le, f, (Nil{}, a, b))

def rev.append(~A: Data, xs: List<&2, A>, +a: List<&2, A>, +b: List<&2, A>) ->
    {List.reverse.go(&2, A, List.append(&2, A, xs, a), b) == List.reverse.go(&2, A, a, List.reverse.go(&2, A, xs, b)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      rev.append(A, t, a, h <> b)

def hoist.branch(~A: Data, ~le: A -> A -> Bool, choose: Bool, +f: Nat, +prefix: List<&2, A>, +acc: List<&2, A>, +x: A, +a: List<&2, A>, +y: A, +b: List<&2, A>,
    left: {List.merge.go(A, le, f, (x <> List.append(&2, A, prefix, acc), a, y <> b)) == List.reverse.go(&2, A, acc, List.merge.go(A, le, f, (x <> prefix, a, y <> b))) : List<&2, A>},
    right: {List.merge.go(A, le, f, (y <> List.append(&2, A, prefix, acc), x <> a, b)) == List.reverse.go(&2, A, acc, List.merge.go(A, le, f, (y <> prefix, x <> a, b))) : List<&2, A>}) ->
    {List.merge.go(A, le, f, List.merge.step(A, List.append(&2, A, prefix, acc), x, a, y, b, choose)) ==
      List.reverse.go(&2, A, acc, List.merge.go(A, le, f, List.merge.step(A, prefix, x, a, y, b, choose))) : List<&2, A>}:
  match choose:
    case True{}:
      left
    case False{}:
      right

def hoist(~A: Data, ~le: A -> A -> Bool, f: Nat, +prefix: List<&2, A>, +acc: List<&2, A>, +a: List<&2, A>, +b: List<&2, A>) ->
    {List.merge.go(A, le, f, (List.append(&2, A, prefix, acc), a, b)) ==
      List.reverse.go(&2, A, acc, List.merge.go(A, le, f, (prefix, a, b))) : List<&2, A>}:
  match f a b:
    case 0n _ _:
      rev.append(A, prefix, acc, List.append(&2, A, a, b))
    case 1n+_ Nil{} Nil{}:
      rev.append(A, prefix, acc, Nil{})
    case 1n+_ Nil{} Con{+y, +bt}:
      rev.append(A, prefix, acc, y <> bt)
    case 1n+_ Con{+x, +at} Nil{}:
      rev.append(A, prefix, acc, x <> at)
    case 1n+ +k Con{+x, +at} Con{+y, +bt}:
      hoist.branch(A, le, le(x, y), k, prefix, acc, x, at, y, bt,
        hoist(A, le, k, x <> prefix, acc, at, y <> bt), hoist(A, le, k, y <> prefix, acc, x <> at, bt))

def head.left(~A: Data, ~le: A -> A -> Bool, +f: Nat, +x: A, +a: List<&2, A>, +y: A, +b: List<&2, A>, h: {le(x, y) == True{} : Bool}) ->
    {merge(A, le, 1n+f, x <> a, y <> b) == x <> merge(A, le, f, a, y <> b) : List<&2, A>}:
  %Equal.sym(Bool, le(x, y), True{}, h) :
    {List.merge.go(A, le, f, List.merge.step(A, Nil{}, x, a, y, b, _)) == x <> merge(A, le, f, a, y <> b) : List<&2, A>}
  hoist(A, le, f, Nil{}, [x], a, y <> b)

def head.right(~A: Data, ~le: A -> A -> Bool, +f: Nat, +x: A, +a: List<&2, A>, +y: A, +b: List<&2, A>, h: {le(x, y) == False{} : Bool}) ->
    {merge(A, le, 1n+f, x <> a, y <> b) == y <> merge(A, le, f, x <> a, b) : List<&2, A>}:
  %Equal.sym(Bool, le(x, y), False{}, h) :
    {List.merge.go(A, le, f, List.merge.step(A, Nil{}, x, a, y, b, _)) == y <> merge(A, le, f, x <> a, b) : List<&2, A>}
  hoist(A, le, f, Nil{}, [y], x <> a, b)
