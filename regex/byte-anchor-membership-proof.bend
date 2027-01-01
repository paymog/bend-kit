import Base
import ./regex.bend as R
import ./byte-mask-proof.bend as Mask
import ./byte-literal-proof.bend as Lit
import ../encoding/utf8-arithmetic-proof.bend as A
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/bool.bend as B

def Member(+xs: List<&2, U32>, +b: U32) -> Data:
  +Sigma<Nat, n => Mask.At(xs, n, b)>

def later(+x: U32, +xs: List<&2, U32>, +b: U32, in: Member(xs, b)) -> Member(x <> xs, b):
  (j, ok) = in
  (1n+j, ok)

def member.head(same: Bool, +x: U32, +xs: List<&2, U32>, +b: U32,
    eq: {U32.is_eq(x, b) == same : Bool}, h: {same || R.pts.has(xs, b) == True{} : Bool},
    tail: {R.pts.has(xs, b) == True{} : Bool} -> Member(xs, b)) -> Member(x <> xs, b):
  match same:
    case True{}:
      (0n, A.eq.word(x, b, eq))
    case False{}:
      later(x, xs, b, tail(h))

def member(+xs: List<&2, U32>, +b: U32, h: {R.pts.has(xs, b) == True{} : Bool}) -> Member(xs, b):
  match xs:
    case Nil{}:
      Empty.absurd(Member(Nil{}, b), B.false_ne_true()(h))
    case Con{+x, +tail}:
      member.head(U32.is_eq(x, b), x, tail, b, {==}, h, proof => member(tail, b, proof))

def in.left(+xs: List<&2, U32>, +ys: List<&2, U32>, j: Nat, +b: U32, h: Mask.At(xs, j, b)) ->
    Mask.At(List.append(&2, U32, xs, ys), j, b):
  match xs j:
    case Nil{} _:
      Empty.absurd(Mask.At(ys, j, b), h)
    case Con{_, _} 0n:
      h
    case Con{_, tail} 1n+k:
      in.left(tail, ys, k, b, h)

def in.right(+xs: List<&2, U32>, +ys: List<&2, U32>, +j: Nat, +b: U32, h: Mask.At(ys, j, b)) ->
    Mask.At(List.append(&2, U32, xs, ys), Nat.add(List.length(&2, U32, xs), j), b):
  match xs:
    case Nil{}:
      h
    case Con{_, tail}:
      in.right(tail, ys, j, b, h)

def prepend(+x: List<&2, U32>, +acc: List<&2, U32>, +b: U32, in: Member(x, b)) ->
    Member(List.append(&2, U32, x, acc), b):
  (+j, h) = in
  (j, in.left(x, acc, j, b, h))

def append(+x: List<&2, U32>, +acc: List<&2, U32>, +b: U32, in: Member(acc, b)) ->
    Member(List.append(&2, U32, x, acc), b):
  (+j, h) = in
  (Nat.add(List.length(&2, U32, x), j), in.right(x, acc, j, b, h))

def keep(+xs: List<&2, R.Anc>, +acc: List<&2, U32>, +b: U32, in: Member(acc, b)) ->
    Member(R.ancs.sets(xs, acc), b):
  match xs:
    case Nil{}:
      in
    case Con{R.Anc{_, +set, _, _}, +tail}:
      keep(tail, List.append(&2, U32, set, acc), b, append(set, acc, b, in))

# This proof indexes a particular emitted anchor, not merely any equal byte.
def At(+xs: List<&2, R.Anc>, +n: Nat, +a: R.Anc) -> Data:
  match xs n:
    case Nil{} _:
      Empty
    case Con{x, _} 0n:
      {x == a : R.Anc}
    case Con{_, t} 1n+p:
      At(t, p, a)

def anchor.set(a: R.Anc) -> List<&2, U32>:
  R.Anc{_, xs, _, _} = a
  xs

def lift.member(+xs: List<&2, R.Anc>, n: Nat, +a: R.Anc, +acc: List<&2, U32>, +b: U32,
    at: At(xs, n, a), in: Member(anchor.set(a), b)) -> Member(R.ancs.sets(xs, acc), b):
  match xs n:
    case Nil{} _:
      Empty.absurd(Member(R.ancs.sets(Nil{}, acc), b), at)
    case Con{R.Anc{+off, +set, +l, +t}, +tail} 0n:
      cast : @x:Member(anchor.set(a), b) -> Member(R.ancs.sets(tail, List.append(&2, U32, set, acc)), b) = (
        %at : @x:Member(anchor.set(_), b) -> Member(R.ancs.sets(tail, List.append(&2, U32, set, acc)), b)
        x => keep(tail, List.append(&2, U32, set, acc), b, prepend(set, acc, b, x)))
      cast(in)
    case Con{R.Anc{_, +set, _, _}, +tail} 1n+p:
      lift.member(tail, p, a, List.append(&2, U32, set, acc), b, at, in)

def any.true(+ls: List<&2, R.Anc>, +t: T.Tree<U32>, +len: U32, +k: U32) ->
    {Lit.any(ls, t, len, k, True{}) == True{} : Bool}:
  match ls:
    case Nil{}:
      {==}
    case Con{_, rest}:
      any.true(rest, t, len, k)

def any.take(ok: Bool, +ls: List<&2, R.Anc>, +t: T.Tree<U32>, +len: U32, +k: U32,
    below: {Lit.any(ls, t, len, k, False{}) == True{} : Bool}) -> {Lit.any(ls, t, len, k, ok) == True{} : Bool}:
  match ok:
    case True{}:
      any.true(ls, t, len, k)
    case False{}:
      below

def lift.any(+xs: List<&2, R.Anc>, n: Nat, +a: R.Anc, +t: T.Tree<U32>, +len: U32, +k: U32,
    at: At(xs, n, a), h: {Lit.at(a, t, len, k) == True{} : Bool}) ->
    {Lit.any(xs, t, len, k, False{}) == True{} : Bool}:
  match xs n:
    case Nil{} _:
      Empty.absurd({False{} == True{} : Bool}, at)
    case Con{+x, +rest} 0n:
      %Equal.sym(R.Anc, x, a, at) : {Lit.any(rest, t, len, k, Lit.at(_, t, len, k)) == True{} : Bool}
      %Equal.sym(Bool, Lit.at(a, t, len, k), True{}, h) : {Lit.any(rest, t, len, k, _) == True{} : Bool}
      any.true(rest, t, len, k)
    case Con{+x, +rest} 1n+p:
      any.take(Lit.at(x, t, len, k), rest, t, len, k, lift.any(rest, p, a, t, len, k, at, h))
