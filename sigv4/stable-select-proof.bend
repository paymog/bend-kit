import Base
import ./stable-sort-model.bend as M
import ./stable-merge-proof.bend as Merge
import ./ordered-merge-proof.bend as Ordered

def empty.if(~A: Data, yes: Bool, +x: A, +t: List<&2, A>, h: {yes == False{} : Bool}, e: {t == Nil{} : List<&2, A>}) ->
    {M.select.if(A, yes, x, t) == Nil{} : List<&2, A>}:
  %Equal.sym(Bool, yes, False{}, h) : {M.select.if(A, _, x, t) == Nil{} : List<&2, A>}
  e

def left_bin(~A: Data, ~key: A -> A -> Bool, yes: Bool, +x: A, +a: List<&2, A>, +b: List<&2, A>) ->
    {M.select.if(A, yes, x, M.append(A, a, b)) == M.append(A, M.select.if(A, yes, x, a), b) : List<&2, A>}:
  match yes:
    case True{}:
      {==}
    case False{}:
      {==}

def select_append(~A: Data, ~key: A -> A -> Bool, +k: A, a: List<&2, A>, +b: List<&2, A>) ->
    {M.select(A, key, k, M.append(A, a, b)) == M.append(A, M.select(A, key, k, a), M.select(A, key, k, b)) : List<&2, A>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %Equal.sym(List<&2, A>, M.select(A, key, k, M.append(A, t, b)), M.append(A, M.select(A, key, k, t), M.select(A, key, k, b)),
        select_append(A, key, k, t, b)) : {M.select.if(A, key(k, x), x, _) == M.append(A, M.select(A, key, k, x <> t), M.select(A, key, k, b)) : List<&2, A>}
      left_bin(A, key, key(k, x), x, M.select(A, key, k, t), M.select(A, key, k, b))

def append_nil(~A: Data, xs: List<&2, A>) -> {M.append(A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, A>, List<&2, A>, zs => x <> zs, M.append(A, t, Nil{}), t, append_nil(A, t))

def beyond.step(~A: Data, ~le: A -> A -> Bool, ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    test: Bool, +x: A, +y: A, +k: A, xy: {le(x,y) == True{} : Bool}, xk: {le(x,k) == False{} : Bool}, e: {le(y,k) == test : Bool}) -> {le(y,k) == False{} : Bool}:
  match test:
    case False{}:
      e
    case True{}:
      Empty.absurd({le(y,k) == False{} : Bool}, Ordered.false_true(Equal.trans(Bool, False{}, le(x,k), True{}, Equal.sym(Bool, le(x,k), False{}, xk), trans(x,y,k,xy,e))))

def Above(~A: Data, ~le: A -> A -> Bool, k: A, xs: List<&2, A>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, t}:
      {le(x,k) == False{} : Bool}

def above.tail(~A: Data, ~le: A -> A -> Bool,
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    +k: A, +x: A, xs: List<&2, A>, hx: {le(x,k) == False{} : Bool}, h: M.Lower(A, le, x, xs)) -> Above(A, le, k, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+y, t}:
      beyond.step(A, le, trans, le(y,k), x,y,k,h,hx,{==})

def none_cons(~A: Data, ~le: A -> A -> Bool, ~key: A -> A -> Bool,
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    ~disc: @x: A -> @k: A -> {le(x,k) == False{} : Bool} -> {key(k,x) == False{} : Bool},
    +k: A, +x: A, +t: List<&2, A>, s: M.Sorted(A, le, x <> t), +q: {le(x,k) == False{} : Bool},
    ih: M.Sorted(A, le, t) -> Above(A, le, k, t) -> {M.select(A, key, k, t) == Nil{} : List<&2, A>}) ->
    {M.select(A, key, k, x <> t) == Nil{} : List<&2, A>}:
  (h, st) = s
  empty.if(A, key(k,x), x, M.select(A, key, k, t), disc(x,k,q), ih(st, above.tail(A, le, trans, k,x,t,q,h)))

def none_after(~A: Data, ~le: A -> A -> Bool, ~key: A -> A -> Bool,
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    ~disc: @x: A -> @k: A -> {le(x,k) == False{} : Bool} -> {key(k,x) == False{} : Bool},
    +k: A, xs: List<&2, A>, sorted: M.Sorted(A, le, xs), q: Above(A, le, k, xs)) ->
    {M.select(A, key, k, xs) == Nil{} : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      none_cons(A, le, key, trans, disc, k, x, t, sorted, q, st => qt => none_after(A, le, key, trans, disc, k, t, st, qt))

def right_bin(~A: Data, yes: Bool, +y: A, +a: List<&2, A>, +b: List<&2, A>,
    empty: {yes == True{} : Bool} -> {a == Nil{} : List<&2, A>}) ->
    {M.select.if(A, yes, y, M.append(A, a, b)) == M.append(A, a, M.select.if(A, yes, y, b)) : List<&2, A>}:
  match yes:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(List<&2, A>, a, Nil{}, empty({==})) : {y <> M.append(A, _, b) == M.append(A, _, y <> b) : List<&2, A>}
      {==}

def pick_left(~A: Data, ~le: A -> A -> Bool, ~key: A -> A -> Bool, +f: Nat,
    +k: A, +x: A, +a: List<&2, A>, +y: A, +b: List<&2, A>, e: {le(x,y) == True{} : Bool},
    ih: {M.select(A, key, k, Merge.merge(A, le, f, a, y <> b)) == M.append(A, M.select(A, key, k, a), M.select(A, key, k, y <> b)) : List<&2, A>}) ->
    {M.select(A, key, k, Merge.merge(A, le, 1n+f, x <> a, y <> b)) == M.append(A, M.select(A, key, k, x <> a), M.select(A, key, k, y <> b)) : List<&2, A>}:
  +ar = M.select(A, key, k, a)
  +br = M.select(A, key, k, y <> b)
  +m = Merge.merge(A, le, f, a, y <> b)
  %Equal.sym(List<&2, A>, Merge.merge(A, le, 1n+f, x <> a, y <> b), x <> m, Merge.head.left(A, le, f, x,a,y,b,e)) :
    {M.select(A, key, k, _) == M.append(A, M.select(A, key, k, x <> a), br) : List<&2, A>}
  %Equal.sym(List<&2, A>, M.select(A, key, k, m), M.append(A, ar, br), ih) :
    {M.select.if(A, key(k,x), x, _) == M.append(A, M.select(A, key, k, x <> a), br) : List<&2, A>}
  left_bin(A, key, key(k,x), x, ar, br)

def pick_right(~A: Data, ~le: A -> A -> Bool, ~key: A -> A -> Bool, +f: Nat,
    +k: A, +x: A, +a: List<&2, A>, +y: A, +b: List<&2, A>, e: {le(x,y) == False{} : Bool},
    empty: {key(k,y) == True{} : Bool} -> {M.select(A, key, k, x <> a) == Nil{} : List<&2, A>},
    ih: {M.select(A, key, k, Merge.merge(A, le, f, x <> a, b)) == M.append(A, M.select(A, key, k, x <> a), M.select(A, key, k, b)) : List<&2, A>}) ->
    {M.select(A, key, k, Merge.merge(A, le, 1n+f, x <> a, y <> b)) == M.append(A, M.select(A, key, k, x <> a), M.select(A, key, k, y <> b)) : List<&2, A>}:
  +ar = M.select(A, key, k, x <> a)
  +br = M.select(A, key, k, b)
  +m = Merge.merge(A, le, f, x <> a, b)
  %Equal.sym(List<&2, A>, Merge.merge(A, le, 1n+f, x <> a, y <> b), y <> m, Merge.head.right(A, le, f, x,a,y,b,e)) :
    {M.select(A, key, k, _) == M.append(A, ar, M.select(A, key, k, y <> b)) : List<&2, A>}
  %Equal.sym(List<&2, A>, M.select(A, key, k, m), M.append(A, ar, br), ih) :
    {M.select.if(A, key(k,y), y, _) == M.append(A, ar, M.select(A, key, k, y <> b)) : List<&2, A>}
  right_bin(A, key(k,y), y, ar, br, empty)

def stable.branch(~A: Data, ~le: A -> A -> Bool, ~key: A -> A -> Bool, choose: Bool, +f: Nat,
    +k: A, +x: A, +a: List<&2, A>, +y: A, +b: List<&2, A>, e: {le(x,y) == choose : Bool},
    empty: {le(x,y) == False{} : Bool} -> {key(k,y) == True{} : Bool} -> {M.select(A, key, k, x <> a) == Nil{} : List<&2, A>},
    il: {M.select(A, key, k, Merge.merge(A, le, f, a, y <> b)) == M.append(A, M.select(A, key, k, a), M.select(A, key, k, y <> b)) : List<&2, A>},
    ir: {M.select(A, key, k, Merge.merge(A, le, f, x <> a, b)) == M.append(A, M.select(A, key, k, x <> a), M.select(A, key, k, b)) : List<&2, A>}) ->
    {M.select(A, key, k, Merge.merge(A, le, 1n+f, x <> a, y <> b)) == M.append(A, M.select(A, key, k, x <> a), M.select(A, key, k, y <> b)) : List<&2, A>}:
  match choose:
    case True{}:
      pick_left(A, le, key, f, k, x,a,y,b,e,il)
    case False{}:
      +no = e
      pick_right(A, le, key, f, k, x,a,y,b,no,empty(no),ir)

def stable(~A: Data, ~le: A -> A -> Bool, ~key: A -> A -> Bool,
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    ~disc: @x: A -> @k: A -> {le(x,k) == False{} : Bool} -> {key(k,x) == False{} : Bool},
    ~moves: @k: A -> @x: A -> @y: A -> {key(k,y) == True{} : Bool} -> {le(x,y) == False{} : Bool} -> {le(x,k) == False{} : Bool},
    f: Nat, +k: A, +a: List<&2, A>, +b: List<&2, A>, +sa: M.Sorted(A, le, a)) ->
    {M.select(A, key, k, Merge.merge(A, le, f, a, b)) == M.append(A, M.select(A, key, k, a), M.select(A, key, k, b)) : List<&2, A>}:
  match f a b:
    case 0n _ _:
      select_append(A, key, k, a,b)
    case 1n+_ Nil{} Nil{}:
      {==}
    case 1n+_ Nil{} Con{y, bt}:
      {==}
    case 1n+_ Con{+x, +at} Nil{}:
      Equal.sym(List<&2, A>, M.append(A, M.select(A, key, k, x <> at), Nil{}), M.select(A, key, k, x <> at), append_nil(A, M.select(A, key, k, x <> at)))
    case 1n+ +p Con{+x, +at} Con{+y, +bt}:
      (+xa, +sat) = sa
      stable.branch(A, le, key, le(x,y), p, k, x,at,y,bt,{==},
        xy => ky => none_after(A, le, key, trans, disc, k, x <> at, (xa, sat), moves(k,x,y,ky,xy)),
        stable(A, le, key, trans, disc, moves, p, k, at, y <> bt, sat),
        stable(A, le, key, trans, disc, moves, p, k, x <> at, bt, (xa, sat)))
