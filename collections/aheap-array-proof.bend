import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./aheap.bend as A
import ./vec-array-proof.bend as V
import ./vec-list-model.bend as M

def Sized(-T: Data, +d: Nat, +xs: List<&2, T>) -> Data:
  {M.drop(T, L.pow2(d), xs) == Nil{} : List<&2, T>}

def new(~T: Data, d: Nat, +s: T) -> {Array.new(T, d, s) == M.build(T, d, s, Nil{}) : Array<T>}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      %Equal.sym(List<&2, T>, M.drop(T, L.pow2(p), Nil{}), Nil{}, M.drop_nil(T, L.pow2(p))) :
        {Array.new(T, 1n+p, s) == ANode{M.build(T, p, s, Nil{}), M.build(T, p, s, _)} : Array<T>}
      %Equal.sym(Array<T>, Array.new(T, p, s), M.build(T, p, s, Nil{}), new(~T, p, s)) :
        {ANode{_, _} == ANode{M.build(T, p, s, Nil{}), M.build(T, p, s, Nil{})} : Array<T>}
      {==}

def grow(~T: Data, +d: Nat, +s: T, +xs: List<&2, T>, h: Sized(T, d, xs)) ->
    {ANode{M.build(T, d, s, xs), Array.new(T, d, s)} == M.build(T, 1n+d, s, xs) : Array<T>}:
  %Equal.sym(List<&2, T>, M.drop(T, L.pow2(d), xs), Nil{}, h) :
    {ANode{M.build(T, d, s, xs), Array.new(T, d, s)} == ANode{M.build(T, d, s, xs), M.build(T, d, s, _)} : Array<T>}
  Equal.cong(Array<T>, Array<T>, a => ANode{M.build(T, d, s, xs), a}, Array.new(T, d, s), M.build(T, d, s, Nil{}), new(~T, d, s))

def drop_more(-T: Data, k: Nat, +xs: List<&2, T>, +n: Nat, h: {M.drop(T, k, xs) == Nil{} : List<&2, T>}) ->
    {M.drop(T, Nat.add(k, n), xs) == Nil{} : List<&2, T>}:
  match k xs:
    case 0n _:
      %Equal.sym(List<&2, T>, xs, Nil{}, h) : {M.drop(T, n, _) == Nil{} : List<&2, T>}
      M.drop_nil(T, n)
    case 1n+p Nil{}:
      {==}
    case 1n+p Con{x, t}:
      drop_more(T, p, t, n, h)

def grow_size(-T: Data, +d: Nat, +xs: List<&2, T>, h: Sized(T, d, xs)) -> Sized(T, 1n+d, xs):
  +k = L.pow2(d)
  %Equal.sym(Nat, Nat.double(k), Nat.add(k, k), N.double_eq_add(k)) : {M.drop(T, _, xs) == Nil{} : List<&2, T>}
  drop_more(T, k, xs, k, h)

def write_size(-T: Data, +d: Nat, +s: T, +xs: List<&2, T>, +i: Nat, +x: T, h: Sized(T, d, xs), hi: N.lt(i, L.pow2(d))) ->
    Sized(T, d, M.write(T, s, i, xs, x)):
  Equal.trans(List<&2, T>, M.drop(T, L.pow2(d), M.write(T, s, i, xs, x)), M.drop(T, L.pow2(d), xs), Nil{},
    M.write_drop_left(T, s, L.pow2(d), i, xs, x, hi), h)

def pow_le(d: Nat, k: Nat, h: N.le(d, k)) -> N.le(L.pow2(d), L.pow2(k)):
  match d k:
    case 0n 0n:
      {==}
    case 0n 1n+ +p:
      N.le_trans(1n, L.pow2(p), Nat.double(L.pow2(p)), pow_le(0n, p, N.zero_le(p)), M.half_le(L.pow2(p)))
    case 1n+p 0n:
      Empty.absurd(N.le(L.pow2(1n+p), 1n), N.lt_zero(0n)(h))
    case 1n+ +i 1n+ +j:
      +a = L.pow2(i)
      +b = L.pow2(j)
      +e = pow_le(i, j, h)
      %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), N.double_eq_add(a)) : N.le(_, Nat.double(b))
      %Equal.sym(Nat, Nat.double(b), Nat.add(b, b), N.double_eq_add(b)) : N.le(Nat.add(a, a), _)
      N.add_le_add(a, a, b, b, e, e)

def index(+i: Nat, +d: Nat, hd: N.lt(d, 32n), hi: N.lt(i, L.pow2(d))) -> {U32.to_nat(U32.from_nat(i)) == i : Nat}:
  L.u32_to_from_nat(i, N.lt_of_lt_of_le(i, L.pow2(d), L.pow2(32n), hi, pow_le(d, 32n, N.le_of_lt(d, 32n, hd))))

def get(~T: Data, +d: Nat, +s: T, +xs: List<&2, T>, +i: Nat, +hd: N.lt(d, 32n), +hi: N.lt(i, L.pow2(d))) ->
    {A.get(~T, M.build(T, d, s, xs), i) == (M.build(T, d, s, xs), M.at(T, s, xs, i)) : Array<T> & T}:
  +j = U32.from_nat(i)
  +eq = index(i, d, hd, hi)
  %eq : {A.get(~T, M.build(T, d, s, xs), i) == (M.build(T, d, s, xs), M.at(T, s, xs, _)) : Array<T> & T}
  V.get(T, d, s, xs, j, hd, (%Equal.sym(Nat, U32.to_nat(j), i, eq) : N.lt(_, L.pow2(d)) hi))

def put(~T: Data, +d: Nat, +s: T, +xs: List<&2, T>, +i: Nat, +x: T, +hd: N.lt(d, 32n), +hi: N.lt(i, L.pow2(d))) ->
    {A.put(~T, M.build(T, d, s, xs), i, x) == M.build(T, d, s, M.write(T, s, i, xs, x)) : Array<T>}:
  +j = U32.from_nat(i)
  +eq = index(i, d, hd, hi)
  %eq : {A.put(~T, M.build(T, d, s, xs), i, x) == M.build(T, d, s, M.write(T, s, _, xs, x)) : Array<T>}
  V.set(T, d, s, xs, j, x, hd, (%Equal.sym(Nat, U32.to_nat(j), i, eq) : N.lt(_, L.pow2(d)) hi))
