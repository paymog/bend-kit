import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def at(-T: Data, seed: T, xs: List<&2, T>, i: Nat) -> T:
  match xs:
    case Nil{}:
      seed
    case Con{x, t}:
      match i:
        case 0n:
          x
        case 1n+p:
          at(T, seed, t, p)

def drop(-T: Data, k: Nat, xs: List<&2, T>) -> List<&2, T>:
  match k xs:
    case 0n _:
      xs
    case 1n+p Nil{}:
      Nil{}
    case 1n+p Con{x, t}:
      drop(T, p, t)

def drop_nil(-T: Data, k: Nat) -> {drop(T, k, Nil{}) == Nil{} : List<&2, T>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      {==}

# Missing backing slots contain the seed. Writing there extends the model.
def write(-T: Data, +seed: T, i: Nat, xs: List<&2, T>, +v: T) -> List<&2, T>:
  match i xs:
    case 0n Nil{}:
      [v]
    case 0n Con{x, t}:
      Con{v, t}
    case 1n+p Nil{}:
      Con{seed, write(T, seed, p, Nil{}, v)}
    case 1n+p Con{x, t}:
      Con{x, write(T, seed, p, t, v)}

def build(-T: Data, d: Nat, +seed: T, +xs: List<&2, T>) -> Array<T>:
  match d:
    case 0n:
      ALeaf{at(T, seed, xs, 0n)}
    case 1n+ +p:
      ANode{build(T, p, seed, xs), build(T, p, seed, drop(T, L.pow2(p), xs))}

def at_drop(-T: Data, +seed: T, k: Nat, +xs: List<&2, T>, +i: Nat) -> {at(T, seed, drop(T, k, xs), i) == at(T, seed, xs, Nat.add(k, i)) : T}:
  match k xs:
    case 0n _:
      {==}
    case 1n+p Nil{}:
      {==}
    case 1n+p Con{x, t}:
      at_drop(T, seed, p, t, i)

def write_drop_right(-T: Data, +seed: T, k: Nat, +xs: List<&2, T>, +i: Nat, +v: T) ->
    {drop(T, k, write(T, seed, Nat.add(k, i), xs, v)) == write(T, seed, i, drop(T, k, xs), v) : List<&2, T>}:
  match k xs:
    case 0n _:
      {==}
    case 1n+ +p Nil{}:
      %drop_nil(T, p) : {drop(T, p, write(T, seed, Nat.add(p, i), Nil{}, v)) == write(T, seed, i, _, v) : List<&2, T>}
      write_drop_right(T, seed, p, Nil{}, i, v)
    case 1n+p Con{x, t}:
      write_drop_right(T, seed, p, t, i, v)

def write_drop_left(-T: Data, +seed: T, k: Nat, i: Nat, +xs: List<&2, T>, +v: T, h: N.lt(i, k)) ->
    {drop(T, k, write(T, seed, i, xs, v)) == drop(T, k, xs) : List<&2, T>}:
  match k i xs:
    case 0n _ _:
      Empty.absurd({drop(T, 0n, write(T, seed, i, xs, v)) == drop(T, 0n, xs) : List<&2, T>}, N.lt_zero(i)(h))
    case 1n+k 0n Nil{}:
      drop_nil(T, k)
    case 1n+k 0n Con{x, t}:
      {==}
    case 1n+ +k 1n+ +i Nil{}:
      %drop_nil(T, k) : {drop(T, k, write(T, seed, i, Nil{}, v)) == _ : List<&2, T>}
      write_drop_left(T, seed, k, i, Nil{}, v, h)
    case 1n+k 1n+i Con{x, t}:
      write_drop_left(T, seed, k, i, t, v, h)

def write_drop_ge(-T: Data, +seed: T, +k: Nat, +xs: List<&2, T>, +i: Nat, +v: T, h: N.le(k, i)) ->
    {drop(T, k, write(T, seed, i, xs, v)) == write(T, seed, Nat.sub(i, k), drop(T, k, xs), v) : List<&2, T>}:
  %N.add_sub_of_le(k, i, h) : {drop(T, k, write(T, seed, _, xs, v)) == write(T, seed, Nat.sub(i, k), drop(T, k, xs), v) : List<&2, T>}
  write_drop_right(T, seed, k, xs, Nat.sub(i, k), v)

def half_le(+a: Nat) -> N.le(a, Nat.double(a)):
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), N.double_eq_add(a)) : N.le(a, _)
  N.le_add_right(a, a)

def right_fits(+a: Nat, +half: Nat, lower: N.le(half, a), upper: N.lt(a, Nat.double(half))) -> N.lt(Nat.sub(a, half), half):
  N.lt_of_add_lt_add_left(half, Nat.sub(a, half), half,
    (%Equal.sym(Nat, Nat.add(half, Nat.sub(a, half)), a, N.add_sub_of_le(half, a, lower)) : N.lt(_, Nat.add(half, half))
     %N.double_eq_add(half) : N.lt(a, _)
     upper))

def cancel_le(k: Nat, +a: Nat, +b: Nat, h: N.le(Nat.add(k, a), Nat.add(k, b))) -> N.le(a, b):
  match k:
    case 0n:
      h
    case 1n+p:
      cancel_le(p, a, b, h)

def right_ge(+a: Nat, +half: Nat, +h: N.le(Nat.double(half), a)) -> N.le(half, Nat.sub(a, half)):
  +lower = N.le_trans(half, Nat.double(half), a, half_le(half), h)
  cancel_le(half, half, Nat.sub(a, half),
    (%Equal.sym(Nat, Nat.add(half, Nat.sub(a, half)), a, N.add_sub_of_le(half, a, lower)) : N.le(Nat.add(half, half), _)
     %N.double_eq_add(half) : N.le(_, a)
     h))

def at_write_after(-T: Data, +seed: T, i: Nat, +xs: List<&2, T>, +v: T, h: N.le(1n, i)) ->
    {at(T, seed, write(T, seed, i, xs, v), 0n) == at(T, seed, xs, 0n) : T}:
  match i xs:
    case 0n _:
      Empty.absurd({at(T, seed, write(T, seed, 0n, xs, v), 0n) == at(T, seed, xs, 0n) : T}, N.lt_zero(0n)(h))
    case 1n+p Nil{}:
      {==}
    case 1n+p Con{x, t}:
      {==}

def build_write_after(-T: Data, d: Nat, +seed: T, +xs: List<&2, T>, +i: Nat, +v: T, +h: N.le(L.pow2(d), i)) ->
    {build(T, d, seed, write(T, seed, i, xs, v)) == build(T, d, seed, xs) : Array<T>}:
  match d:
    case 0n:
      Equal.cong(T, Array<T>, x => ALeaf{x}, at(T, seed, write(T, seed, i, xs, v), 0n), at(T, seed, xs, 0n), at_write_after(T, seed, i, xs, v, h))
    case 1n+ +p:
      +half = L.pow2(p)
      +lower = N.le_trans(half, Nat.double(half), i, half_le(half), h)
      %Equal.sym(List<&2, T>, drop(T, half, write(T, seed, i, xs, v)), write(T, seed, Nat.sub(i, half), drop(T, half, xs), v), write_drop_ge(T, seed, half, xs, i, v, lower)) :
        {ANode{build(T, p, seed, write(T, seed, i, xs, v)), build(T, p, seed, _)} == build(T, 1n+p, seed, xs) : Array<T>}
      %Equal.sym(Array<T>, build(T, p, seed, write(T, seed, i, xs, v)), build(T, p, seed, xs), build_write_after(T, p, seed, xs, i, v, lower)) :
        {ANode{_, build(T, p, seed, write(T, seed, Nat.sub(i, half), drop(T, half, xs), v))} == build(T, 1n+p, seed, xs) : Array<T>}
      %Equal.sym(Array<T>, build(T, p, seed, write(T, seed, Nat.sub(i, half), drop(T, half, xs), v)), build(T, p, seed, drop(T, half, xs)), build_write_after(T, p, seed, drop(T, half, xs), Nat.sub(i, half), v, right_ge(i, half, h))) :
        {ANode{build(T, p, seed, xs), _} == build(T, 1n+p, seed, xs) : Array<T>}
      {==}
