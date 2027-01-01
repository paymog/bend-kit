import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./array-proof.bend as A

def shadow_go(+t: A.Tree, +n: U32, +i: U32, +a: U32, +b: U32, z: Bool) ->
    {A.set.go(A.set.go(t, n, i, a, z), n, i, b, z) == A.set.go(t, n, i, b, z) : A.Tree}:
  match t z:
    case A.Leaf{v} _:
      {==}
    case A.Node{+l, +r} True{}:
      +h = U32.shr(n)
      +src = A.set.go(l, h, i, a, U32.is_lt(i, U32.shr(h)))
      +lo = U32.is_lt(i, U32.shr(h))
      Equal.cong(A.Tree, A.Tree, x => A.Node{x, r}, A.set.go(src, h, i, b, lo), A.set.go(l, h, i, b, lo), shadow_go(l, h, i, a, b, lo))
    case A.Node{+l, +r} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      +src = A.set.go(r, h, j, a, U32.is_lt(j, U32.shr(h)))
      +lo = U32.is_lt(j, U32.shr(h))
      Equal.cong(A.Tree, A.Tree, x => A.Node{l, x}, A.set.go(src, h, j, b, lo), A.set.go(r, h, j, b, lo), shadow_go(r, h, j, a, b, lo))

def shadow(+t: A.Tree, +i: U32, +a: U32, +b: U32) ->
    {A.set(A.set(t, i, a), i, b) == A.set(t, i, b) : A.Tree}:
  +n = A.size(t)
  +k = U32.and(i, U32.sub(n, 1))
  %Equal.sym(U32, A.size(A.set(t, i, a)), n, A.set_size(t, i, a)) :
    {A.set.go(A.set(t, i, a), _, U32.and(i, U32.sub(_, 1)), b, U32.is_lt(U32.and(i, U32.sub(_, 1)), U32.shr(_))) == A.set(t, i, b) : A.Tree}
  shadow_go(t, n, k, a, b, U32.is_lt(k, U32.shr(n)))

def commute_go(+d: Nat, +t: A.Tree, +n: U32, +i: U32, +j: U32, +a: U32, +b: U32, zi: Bool, zj: Bool,
    h: A.shape(d, t), sep: A.separate(d, n, i, j, zi, zj)) ->
    {A.set.go(A.set.go(t, n, i, a, zi), n, j, b, zj) == A.set.go(A.set.go(t, n, j, b, zj), n, i, a, zi) : A.Tree}:
  match d t zi zj:
    case 0n _ _ _:
      match sep:
    case 1n+p A.Leaf{v} _ _:
      match h:
    case 1n+ +p A.Node{+l, +r} True{} True{}:
      (hl, hr) = h
      +half = U32.shr(n)
      +x = U32.is_lt(i, U32.shr(half))
      +y = U32.is_lt(j, U32.shr(half))
      Equal.cong(A.Tree, A.Tree, t => A.Node{t, r}, A.set.go(A.set.go(l, half, i, a, x), half, j, b, y),
        A.set.go(A.set.go(l, half, j, b, y), half, i, a, x), commute_go(p, l, half, i, j, a, b, x, y, hl, sep))
    case 1n+p A.Node{l, r} True{} False{}:
      {==}
    case 1n+p A.Node{l, r} False{} True{}:
      {==}
    case 1n+ +p A.Node{+l, +r} False{} False{}:
      (hl, hr) = h
      +half = U32.shr(n)
      +ii = U32.sub(i, half)
      +jj = U32.sub(j, half)
      +x = U32.is_lt(ii, U32.shr(half))
      +y = U32.is_lt(jj, U32.shr(half))
      Equal.cong(A.Tree, A.Tree, t => A.Node{l, t}, A.set.go(A.set.go(r, half, ii, a, x), half, jj, b, y),
        A.set.go(A.set.go(r, half, jj, b, y), half, ii, a, x), commute_go(p, r, half, ii, jj, a, b, x, y, hr, sep))

def commute_at(+d: Nat, +t: A.Tree, +i: U32, +j: U32, +a: U32, +b: U32, h: A.shape(d, t),
    sep: A.separate(d, A.size(t), U32.and(i, U32.sub(A.size(t), 1)), U32.and(j, U32.sub(A.size(t), 1)),
      U32.is_lt(U32.and(i, U32.sub(A.size(t), 1)), U32.shr(A.size(t))), U32.is_lt(U32.and(j, U32.sub(A.size(t), 1)), U32.shr(A.size(t))))) ->
    {A.set(A.set(t, i, a), j, b) == A.set(A.set(t, j, b), i, a) : A.Tree}:
  +n = A.size(t)
  +x = U32.and(i, U32.sub(n, 1))
  +y = U32.and(j, U32.sub(n, 1))
  %Equal.sym(U32, A.size(A.set(t, i, a)), n, A.set_size(t, i, a)) :
    {A.set.go(A.set(t, i, a), _, U32.and(j, U32.sub(_, 1)), b, U32.is_lt(U32.and(j, U32.sub(_, 1)), U32.shr(_))) == A.set(A.set(t, j, b), i, a) : A.Tree}
  %Equal.sym(U32, A.size(A.set(t, j, b)), n, A.set_size(t, j, b)) :
    {A.set.go(A.set(t, i, a), n, y, b, U32.is_lt(y, U32.shr(n))) ==
      A.set.go(A.set(t, j, b), _, U32.and(i, U32.sub(_, 1)), a, U32.is_lt(U32.and(i, U32.sub(_, 1)), U32.shr(_))) : A.Tree}
  commute_go(d, t, n, x, y, a, b, U32.is_lt(x, U32.shr(n)), U32.is_lt(y, U32.shr(n)), h, sep)

def commute(+d: Nat, +t: A.Tree, +i: U32, +j: U32, +a: U32, +b: U32, sh: A.shape(d, t) & A.shape(d, t), hd: N.lt(d, 32n),
    hi: N.lt(U32.to_nat(i), L.pow2(d)), hj: N.lt(U32.to_nat(j), L.pow2(d)), ne: {U32.is_eq(i, j) == False{} : Bool}) ->
    {A.set(A.set(t, i, a), j, b) == A.set(A.set(t, j, b), i, a) : A.Tree}:
  (sx, sy) = sh
  commute_at(d, t, i, j, a, b, sx, A.separate_in_range(d, A.size(t), i, j, hd, hi, hj, ne, A.shape_size(d, t, sy)))
