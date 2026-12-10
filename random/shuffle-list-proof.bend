import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ../collections/vec-list-model.bend as M

def mass(~T: Data, ~w: T -> Nat, xs: List<&2, T>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case x <> tail:
      Nat.add(w(x), mass(~T, ~w, tail))

def len(-T: Data, xs: List<&2, T>) -> Nat:
  List.length(&2, T, xs)

def swap(-T: Data, +seed: T, +i: Nat, +j: Nat, +xs: List<&2, T>) -> List<&2, T>:
  M.write(T, seed, j, M.write(T, seed, i, xs, M.at(T, seed, xs, j)), M.at(T, seed, xs, i))

def write.length(-T: Data, +seed: T, i: Nat, +xs: List<&2, T>, +v: T, h: N.lt(i, len(T, xs))) ->
  {len(T, M.write(T, seed, i, xs, v)) == len(T, xs) : Nat}:
  match i xs:
    case _ Nil{}:
      Empty.absurd({len(T, M.write(T, seed, i, Nil{}, v)) == 0n : Nat}, N.lt_zero(i)(h))
    case 0n Con{x, tail}:
      {==}
    case 1n+ +p Con{x, +tail}:
      Equal.cong(Nat, Nat, n => 1n+n, len(T, M.write(T, seed, p, tail, v)), len(T, tail),
        write.length(T, seed, p, tail, v, N.lt_of_succ_lt_succ(p, len(T, tail), h)))

def at.kept(-T: Data, +seed: T, i: Nat, j: Nat, +xs: List<&2, T>) ->
  {M.at(T, seed, M.write(T, seed, i, xs, M.at(T, seed, xs, j)), j) == M.at(T, seed, xs, j) : T}:
  match i j xs:
    case 0n 0n Nil{}:
      {==}
    case 0n 0n Con{x, tail}:
      {==}
    case 0n 1n+q Nil{}:
      {==}
    case 0n 1n+q Con{x, tail}:
      {==}
    case 1n+p 0n Nil{}:
      {==}
    case 1n+p 0n Con{x, tail}:
      {==}
    case 1n+p 1n+q Nil{}:
      at.kept(T, seed, p, q, Nil{})
    case 1n+p 1n+q Con{x, tail}:
      at.kept(T, seed, p, q, tail)

def rotate(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(c, b), a) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(c, b), a), N.add_assoc(a, b, c),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(b, c), a), Nat.add(Nat.add(c, b), a), N.add_comm(a, Nat.add(b, c)),
      Equal.cong(Nat, Nat, x => Nat.add(x, a), Nat.add(b, c), Nat.add(c, b), N.add_comm(b, c))))

def add.fixed(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, h: {Nat.add(b, c) == Nat.add(d, e) : Nat}) ->
  {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(a, d), e) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, d), e), N.add_assoc(a, b, c),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(a, Nat.add(d, e)), Nat.add(Nat.add(a, d), e),
      Equal.cong(Nat, Nat, x => Nat.add(a, x), Nat.add(b, c), Nat.add(d, e), h), N.add_assoc_sym(a, d, e)))

def write.mass(~T: Data, ~w: T -> Nat, +seed: T, i: Nat, +xs: List<&2, T>, +v: T, h: N.lt(i, len(T, xs))) ->
  {Nat.add(mass(~T, ~w, M.write(T, seed, i, xs, v)), w(M.at(T, seed, xs, i))) == Nat.add(mass(~T, ~w, xs), w(v)) : Nat}:
  match i xs:
    case _ Nil{}:
      Empty.absurd({Nat.add(mass(~T, ~w, M.write(T, seed, i, Nil{}, v)), w(seed)) == w(v) : Nat}, N.lt_zero(i)(h))
    case 0n Con{+x, +tail}:
      rotate(w(v), mass(~T, ~w, tail), w(x))
    case 1n+ +p Con{+x, +tail}:
      add.fixed(w(x), mass(~T, ~w, M.write(T, seed, p, tail, v)), w(M.at(T, seed, tail, p)), mass(~T, ~w, tail), w(v),
        write.mass(~T, ~w, seed, p, tail, v, N.lt_of_succ_lt_succ(p, len(T, tail), h)))

def swap.length(-T: Data, +seed: T, +i: Nat, +j: Nat, +xs: List<&2, T>, hi: N.lt(i, len(T, xs)), hj: N.lt(j, len(T, xs))) ->
  {len(T, swap(T, seed, i, j, xs)) == len(T, xs) : Nat}:
  +a = M.at(T, seed, xs, i)
  +b = M.at(T, seed, xs, j)
  +tmp = M.write(T, seed, i, xs, b)
  +e = write.length(T, seed, i, xs, b, hi)
  +bound : N.lt(j, len(T, tmp)) = (%Equal.sym(Nat, len(T, tmp), len(T, xs), e) : N.lt(j, _); hj)
  Equal.trans(Nat, len(T, swap(T, seed, i, j, xs)), len(T, tmp), len(T, xs), write.length(T, seed, j, tmp, a, bound), e)

def swap.mass(~T: Data, ~w: T -> Nat, +seed: T, +i: Nat, +j: Nat, +xs: List<&2, T>, +hi: N.lt(i, len(T, xs)), hj: N.lt(j, len(T, xs))) ->
  {mass(~T, ~w, swap(T, seed, i, j, xs)) == mass(~T, ~w, xs) : Nat}:
  +a = M.at(T, seed, xs, i)
  +b = M.at(T, seed, xs, j)
  +tmp = M.write(T, seed, i, xs, b)
  +e = write.length(T, seed, i, xs, b, hi)
  +bound : N.lt(j, len(T, tmp)) = (%Equal.sym(Nat, len(T, tmp), len(T, xs), e) : N.lt(j, _); hj)
  +out = mass(~T, ~w, swap(T, seed, i, j, xs))
  +mid = Nat.add(mass(~T, ~w, tmp), w(a))
  +base = mass(~T, ~w, xs)
  +second : {Nat.add(out, w(b)) == mid : Nat} = (%at.kept(T, seed, i, j, xs) : {Nat.add(out, w(_)) == mid : Nat}; write.mass(~T, ~w, seed, j, tmp, a, bound))
  N.add_right_cancel(out, w(b), base, Equal.trans(Nat, Nat.add(out, w(b)), mid, Nat.add(base, w(b)), second, write.mass(~T, ~w, seed, i, xs, b, hi)))
