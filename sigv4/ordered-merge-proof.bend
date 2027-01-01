import Base
import ./stable-sort-model.bend as M
import ./stable-merge-proof.bend as Merge
import bend-mathlib@0.8.0.0/nat.bend as N

def fits(~A: Data, +f: Nat, +a: List<&2, A>, +b: List<&2, A>) -> Data:
  N.le(Nat.add(M.len(A, a), M.len(A, b)), f)

def add_succ(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a,b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 1n+b), 1n+Nat.add(p,b), add_succ(p,b))

def right_fuel(+a: Nat, +b: Nat, +f: Nat, q: N.le(Nat.add(a, 1n+b), f)) -> N.le(1n+Nat.add(a,b), f):
  %add_succ(a,b) : N.le(_, f)
  q

def absurd_at(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def false_true(q: {False{} == True{} : Bool}) -> Empty:
  %q : absurd_at(_)
  Unit{}

def lower.step(~A: Data, ~le: A -> A -> Bool, choose: Bool, +f: Nat,
    +k: A, +x: A, +a: List<&2, A>, +y: A, +b: List<&2, A>,
    hx: {le(k, x) == True{} : Bool}, hy: {le(k, y) == True{} : Bool}, e: {le(x, y) == choose : Bool}) ->
    M.Lower(A, le, k, Merge.merge(A, le, 1n+f, x <> a, y <> b)):
  match choose:
    case True{}:
      %Equal.sym(List<&2, A>, Merge.merge(A, le, 1n+f, x <> a, y <> b), x <> Merge.merge(A, le, f, a, y <> b),
        Merge.head.left(A, le, f, x, a, y, b, e)) : M.Lower(A, le, k, _)
      hx
    case False{}:
      %Equal.sym(List<&2, A>, Merge.merge(A, le, 1n+f, x <> a, y <> b), y <> Merge.merge(A, le, f, x <> a, b),
        Merge.head.right(A, le, f, x, a, y, b, e)) : M.Lower(A, le, k, _)
      hy

def lower(~A: Data, ~le: A -> A -> Bool, +k: A, f: Nat, +a: List<&2, A>, +b: List<&2, A>,
    hx: M.Lower(A, le, k, a), hy: M.Lower(A, le, k, b)) -> M.Lower(A, le, k, Merge.merge(A, le, f, a, b)):
  match f a b:
    case 0n Nil{} _:
      hy
    case 0n Con{x, at} _:
      hx
    case 1n+_ Nil{} Nil{}:
      hy
    case 1n+_ Nil{} Con{y, bt}:
      hy
    case 1n+_ Con{x, at} Nil{}:
      hx
    case 1n+ +p Con{+x, +at} Con{+y, +bt}:
      lower.step(A, le, le(x, y), p, k, x, at, y, bt, hx, hy, {==})

def sorted.left(~A: Data, ~le: A -> A -> Bool, +f: Nat, +x: A, +a: List<&2, A>, +y: A, +b: List<&2, A>,
    xa: M.Lower(A, le, x, a), +xy: {le(x, y) == True{} : Bool}, r: M.Sorted(A, le, Merge.merge(A, le, f, a, y <> b))) ->
    M.Sorted(A, le, Merge.merge(A, le, 1n+f, x <> a, y <> b)):
  %Equal.sym(List<&2, A>, Merge.merge(A, le, 1n+f, x <> a, y <> b), x <> Merge.merge(A, le, f, a, y <> b),
    Merge.head.left(A, le, f, x, a, y, b, xy)) : M.Sorted(A, le, _)
  (lower(A, le, x, f, a, y <> b, xa, xy), r)

def sorted.right(~A: Data, ~le: A -> A -> Bool, +f: Nat, +x: A, +a: List<&2, A>, +y: A, +b: List<&2, A>,
    yb: M.Lower(A, le, y, b), xy: {le(x, y) == False{} : Bool}, yx: {le(y, x) == True{} : Bool},
    r: M.Sorted(A, le, Merge.merge(A, le, f, x <> a, b))) ->
    M.Sorted(A, le, Merge.merge(A, le, 1n+f, x <> a, y <> b)):
  %Equal.sym(List<&2, A>, Merge.merge(A, le, 1n+f, x <> a, y <> b), y <> Merge.merge(A, le, f, x <> a, b),
    Merge.head.right(A, le, f, x, a, y, b, xy)) : M.Sorted(A, le, _)
  (lower(A, le, y, f, x <> a, b, yx, yb), r)

def sorted.branch(~A: Data, ~le: A -> A -> Bool, choose: Bool, +f: Nat, +x: A, +a: List<&2, A>, +y: A, +b: List<&2, A>,
    e: {le(x, y) == choose : Bool},
    left: {le(x, y) == True{} : Bool} -> M.Sorted(A, le, Merge.merge(A, le, 1n+f, x <> a, y <> b)),
    right: {le(x, y) == False{} : Bool} -> M.Sorted(A, le, Merge.merge(A, le, 1n+f, x <> a, y <> b))) ->
    M.Sorted(A, le, Merge.merge(A, le, 1n+f, x <> a, y <> b)):
  match choose:
    case True{}:
      left(e)
    case False{}:
      right(e)

def sorted(~A: Data, ~le: A -> A -> Bool, ~flip: @x: A -> @y: A -> {le(x, y) == False{} : Bool} -> {le(y, x) == True{} : Bool},
    f: Nat, +a: List<&2, A>, +b: List<&2, A>, +sa: M.Sorted(A, le, a), +sb: M.Sorted(A, le, b), +ok: fits(A, f, a, b)) ->
    M.Sorted(A, le, Merge.merge(A, le, f, a, b)):
  match f a b:
    case 0n Nil{} _:
      sb
    case 0n Con{+x, +at} _:
      Empty.absurd(M.Sorted(A, le, Merge.merge(A, le, 0n, x <> at, b)), false_true(ok))
    case 1n+_ Nil{} Nil{}:
      sb
    case 1n+_ Nil{} Con{y, bt}:
      sb
    case 1n+_ Con{x, at} Nil{}:
      sa
    case 1n+ +p Con{+x, +at} Con{+y, +bt}:
      (+xa, +sat) = sa
      (+yb, +sbt) = sb
      sorted.branch(A, le, le(x, y), p, x, at, y, bt, {==},
        e => sorted.left(A, le, p, x, at, y, bt, xa, e,
          sorted(A, le, flip, p, at, y <> bt, sat, (yb, sbt), ok)),
        +e => sorted.right(A, le, p, x, at, y, bt, yb, e, flip(x, y, e),
          sorted(A, le, flip, p, x <> at, bt, (xa, sat), sbt,
            right_fuel(M.len(A, at), M.len(A, bt), p, ok))))

def append_len(~A: Data, a: List<&2, A>, +b: List<&2, A>) ->
    {M.len(A, M.append(A, a, b)) == Nat.add(M.len(A, a), M.len(A, b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{h, +t}:
      Equal.cong(Nat, Nat, n => 1n+n, M.len(A, M.append(A, t, b)), Nat.add(M.len(A, t), M.len(A, b)), append_len(A, t, b))

def len.branch(~A: Data, ~le: A -> A -> Bool, choose: Bool, +f: Nat, +x: A, +a: List<&2, A>, +y: A, +b: List<&2, A>,
    e: {le(x, y) == choose : Bool},
    il: {M.len(A, Merge.merge(A, le, f, a, y <> b)) == Nat.add(M.len(A, a), 1n+M.len(A, b)) : Nat},
    ir: {M.len(A, Merge.merge(A, le, f, x <> a, b)) == 1n+Nat.add(M.len(A, a), M.len(A, b)) : Nat}) ->
    {M.len(A, Merge.merge(A, le, 1n+f, x <> a, y <> b)) == 1n+Nat.add(M.len(A, a), 1n+M.len(A, b)) : Nat}:
  match choose:
    case True{}:
      %Equal.sym(List<&2, A>, Merge.merge(A, le, 1n+f, x <> a, y <> b), x <> Merge.merge(A, le, f, a, y <> b),
        Merge.head.left(A, le, f, x, a, y, b, e)) : {M.len(A, _) == 1n+Nat.add(M.len(A, a), 1n+M.len(A, b)) : Nat}
      Equal.cong(Nat, Nat, n => 1n+n, M.len(A, Merge.merge(A, le, f, a, y <> b)), Nat.add(M.len(A, a), 1n+M.len(A, b)), il)
    case False{}:
      %Equal.sym(List<&2, A>, Merge.merge(A, le, 1n+f, x <> a, y <> b), y <> Merge.merge(A, le, f, x <> a, b),
        Merge.head.right(A, le, f, x, a, y, b, e)) : {M.len(A, _) == 1n+Nat.add(M.len(A, a), 1n+M.len(A, b)) : Nat}
      Equal.cong(Nat, Nat, n => 1n+n, M.len(A, Merge.merge(A, le, f, x <> a, b)), Nat.add(M.len(A, a), 1n+M.len(A, b)),
        Equal.trans(Nat, M.len(A, Merge.merge(A, le, f, x <> a, b)), 1n+Nat.add(M.len(A, a), M.len(A, b)), Nat.add(M.len(A, a), 1n+M.len(A, b)), ir,
          Equal.sym(Nat, Nat.add(M.len(A, a), 1n+M.len(A, b)), 1n+Nat.add(M.len(A, a), M.len(A, b)), add_succ(M.len(A, a), M.len(A, b)))))

def length(~A: Data, ~le: A -> A -> Bool, f: Nat, +a: List<&2, A>, +b: List<&2, A>) ->
    {M.len(A, Merge.merge(A, le, f, a, b)) == Nat.add(M.len(A, a), M.len(A, b)) : Nat}:
  match f a b:
    case 0n _ _:
      append_len(A, a, b)
    case 1n+_ Nil{} Nil{}:
      {==}
    case 1n+_ Nil{} Con{y, bt}:
      {==}
    case 1n+_ Con{+x, +at} Nil{}:
      Equal.sym(Nat, Nat.add(M.len(A, x <> at), 0n), M.len(A, x <> at), N.add_zero(M.len(A, x <> at)))
    case 1n+ +p Con{+x, +at} Con{+y, +bt}:
      len.branch(A, le, le(x, y), p, x, at, y, bt, {==}, length(A, le, p, at, y <> bt), length(A, le, p, x <> at, bt))
