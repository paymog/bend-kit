import Base
import ./show-word-proof.bend as W
import ../bits/field-proof.bend as F
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def add.fit.left(+a: Nat, +b: Nat, +cap: Nat, h: N.lt(Nat.add(a, b), cap)) -> N.lt(a, cap):
  N.lt_of_le_of_lt(a, Nat.add(a, b), cap, N.le_add_right(a, b), h)

def add.fit.right(+a: Nat, +b: Nat, +cap: Nat, h: N.lt(Nat.add(a, b), cap)) -> N.lt(b, cap):
  N.lt_of_le_of_lt(b, Nat.add(a, b), cap, N.le_add_left(b, a), h)

def add.modelfit(+a: U32, +b: U32, +x: Nat, +y: Nat, ex: {U32.to_nat(a) == x : Nat}, ey: {U32.to_nat(b) == y : Nat},
  +cap: Nat, h: N.lt(Nat.add(x, y), cap)) -> N.lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), cap):
  %Equal.sym(Nat, U32.to_nat(a), x, ex) : N.lt(Nat.add(_, U32.to_nat(b)), cap)
  %Equal.sym(Nat, U32.to_nat(b), y, ey) : N.lt(Nat.add(x, _), cap)
  h

def add.model(+a: U32, +b: U32, +x: Nat, +y: Nat, +ex: {U32.to_nat(a) == x : Nat}, +ey: {U32.to_nat(b) == y : Nat},
  h: N.lt(Nat.add(x, y), L.pow2(32n))) -> {U32.to_nat(U32.add(a, b)) == Nat.add(x, y) : Nat}:
  %ex : {U32.to_nat(U32.add(a, b)) == Nat.add(_, y) : Nat}
  %ey : {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), _) : Nat}
  L.u32_add_nat(a, b, add.modelfit(a, b, x, y, ex, ey, L.pow2(32n), h))

def mul.model(+a: U32, +b: U32, +scale: Nat, +e: {U32.to_nat(b) == scale : Nat}, h: N.lt(Nat.mul(U32.to_nat(a), scale), L.pow2(32n))) ->
  {U32.to_nat(U32.mul(a, b)) == Nat.mul(U32.to_nat(a), scale) : Nat}:
  +n = U32.to_nat(a)
  %e : {U32.to_nat(U32.mul(a, b)) == Nat.mul(n, _) : Nat}
  L.u32_mul_nat(a, b, L.lt_rw(Nat.mul(n, U32.to_nat(b)), Nat.mul(n, scale), L.pow2(32n),
    Equal.cong(Nat, Nat, k => Nat.mul(n, k), U32.to_nat(b), scale, e), h))

def eval(+a: U32, +b: U32, +c: U32, +d: U32, +w: U32, +s: U32, +t: U32, +u: U32,
  +p: Nat, +q: Nat, +r: Nat, es: {U32.to_nat(s) == p : Nat}, et: {U32.to_nat(t) == q : Nat}, eu: {U32.to_nat(u) == r : Nat},
  +h: {Nat.add(Nat.add(Nat.add(Nat.mul(U32.to_nat(a), p), Nat.mul(U32.to_nat(b), q)), Nat.mul(U32.to_nat(c), r)), U32.to_nat(d)) == U32.to_nat(w) : Nat}) ->
  {U32.add(U32.add(U32.add(U32.mul(a, s), U32.mul(b, t)), U32.mul(c, u)), d) == w : U32}:
  +x = Nat.mul(U32.to_nat(a), p)
  +y = Nat.mul(U32.to_nat(b), q)
  +z = Nat.mul(U32.to_nat(c), r)
  +v = U32.to_nat(d)
  +p1 = Nat.add(x, y)
  +p2 = Nat.add(p1, z)
  +cap = L.pow2(32n)
  +fit = L.lt_rw(Nat.add(p2, v), U32.to_nat(w), cap, h, L.u32_to_nat_lt(w))
  +f2 = add.fit.left(p2, v, cap, fit)
  +f1 = add.fit.left(p1, z, cap, f2)
  +a1 = U32.mul(a, s)
  +b1 = U32.mul(b, t)
  +c1 = U32.mul(c, u)
  +a0 = mul.model(a, s, p, es, add.fit.left(x, y, cap, f1))
  +b0 = mul.model(b, t, q, et, add.fit.right(x, y, cap, f1))
  +c0 = mul.model(c, u, r, eu, add.fit.right(p1, z, cap, f2))
  +v1 = U32.add(a1, b1)
  +v2 = U32.add(v1, c1)
  +e1 = add.model(a1, b1, x, y, a0, b0, f1)
  +e2 = add.model(v1, c1, p1, z, e1, c0, f2)
  +e3 = add.model(v2, d, p2, v, e2, {==}, fit)
  L.u32_to_nat_inj(U32.add(v2, d), w, Equal.trans(Nat, U32.to_nat(U32.add(v2, d)), Nat.add(p2, v), U32.to_nat(w), e3, h))

def spread(+a: Nat, +b: Nat, +p: Nat, +q: Nat, +m: Nat, +u: Nat, +v: Nat,
  ea: {Nat.mul(p, m) == u : Nat}, eb: {Nat.mul(q, m) == v : Nat}) ->
  {Nat.mul(Nat.add(Nat.mul(a, p), Nat.mul(b, q)), m) == Nat.add(Nat.mul(a, u), Nat.mul(b, v)) : Nat}:
  %Equal.sym(Nat, Nat.mul(Nat.add(Nat.mul(a, p), Nat.mul(b, q)), m), Nat.add(Nat.mul(Nat.mul(a, p), m), Nat.mul(Nat.mul(b, q), m)), N.add_mul(Nat.mul(a, p), Nat.mul(b, q), m)) :
    {_ == Nat.add(Nat.mul(a, u), Nat.mul(b, v)) : Nat}
  %Equal.sym(Nat, Nat.mul(Nat.mul(a, p), m), Nat.mul(a, Nat.mul(p, m)), N.mul_assoc(a, p, m)) :
    {Nat.add(_, Nat.mul(Nat.mul(b, q), m)) == Nat.add(Nat.mul(a, u), Nat.mul(b, v)) : Nat}
  %Equal.sym(Nat, Nat.mul(Nat.mul(b, q), m), Nat.mul(b, Nat.mul(q, m)), N.mul_assoc(b, q, m)) :
    {Nat.add(Nat.mul(a, Nat.mul(p, m)), _) == Nat.add(Nat.mul(a, u), Nat.mul(b, v)) : Nat}
  %Equal.sym(Nat, Nat.mul(p, m), u, ea) : {Nat.add(Nat.mul(a, _), Nat.mul(b, Nat.mul(q, m))) == Nat.add(Nat.mul(a, u), Nat.mul(b, v)) : Nat}
  %Equal.sym(Nat, Nat.mul(q, m), v, eb) : {Nat.add(Nat.mul(a, u), Nat.mul(b, _)) == Nat.add(Nat.mul(a, u), Nat.mul(b, v)) : Nat}
  {==}

def pack.nat(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +r: Nat, +s: Nat, +t: Nat, +h1: Nat, +h2: Nat, +w: Nat,
  +sq: {Nat.mul(r, r) == s : Nat}, cu: {Nat.mul(s, r) == t : Nat},
  e2: {Nat.add(Nat.mul(a, r), b) == h2 : Nat}, e1: {Nat.add(Nat.mul(h2, r), c) == h1 : Nat}, e0: {Nat.add(Nat.mul(h1, r), d) == w : Nat}) ->
  {Nat.add(Nat.add(Nat.add(Nat.mul(a, t), Nat.mul(b, s)), Nat.mul(c, r)), d) == w : Nat}:
  +x = Nat.mul(a, r)
  +y = Nat.add(Nat.mul(a, s), Nat.mul(b, r))
  +z = Nat.add(Nat.mul(a, t), Nat.mul(b, s))
  +first : {Nat.mul(h2, r) == y : Nat} =
    (%e2 : {Nat.mul(_, r) == y : Nat};
     %Equal.sym(Nat, Nat.mul(Nat.add(x, b), r), Nat.add(Nat.mul(x, r), Nat.mul(b, r)), N.add_mul(x, b, r)) : {_ == y : Nat};
     %Equal.sym(Nat, Nat.mul(x, r), Nat.mul(a, Nat.mul(r, r)), N.mul_assoc(a, r, r)) : {Nat.add(_, Nat.mul(b, r)) == y : Nat};
     %Equal.sym(Nat, Nat.mul(r, r), s, sq) : {Nat.add(Nat.mul(a, _), Nat.mul(b, r)) == y : Nat}; {==})
  +next : {Nat.add(y, c) == h1 : Nat} = (%first : {Nat.add(_, c) == h1 : Nat}; e1)
  +second : {Nat.mul(h1, r) == Nat.add(z, Nat.mul(c, r)) : Nat} =
    (%next : {Nat.mul(_, r) == Nat.add(z, Nat.mul(c, r)) : Nat};
     %Equal.sym(Nat, Nat.mul(Nat.add(y, c), r), Nat.add(Nat.mul(y, r), Nat.mul(c, r)), N.add_mul(y, c, r)) : {_ == Nat.add(z, Nat.mul(c, r)) : Nat};
     Equal.cong(Nat, Nat, v => Nat.add(v, Nat.mul(c, r)), Nat.mul(y, r), z, spread(a, b, s, r, r, t, s, cu, sq)))
  %second : {Nat.add(_, d) == w : Nat}
  e0

def byte.split(+w: U32) -> {Nat.add(Nat.mul(U32.to_nat(W.hi(w, 8)), L.pow2(8n)), U32.to_nat(W.lo(w, 8))) == U32.to_nat(w) : Nat}:
  %F.shln_one_nat(8n, {==}) : {Nat.add(Nat.mul(U32.to_nat(W.hi(w, 8)), _), U32.to_nat(W.lo(w, 8))) == U32.to_nat(w) : Nat}
  W.split.nat(w, 8, {==})

def byte.parts.at(+a: U32, +b: U32, +c: U32, +w: U32, +p8: U32, +p16: U32, +p24: U32, +r: Nat, +s: Nat, +t: Nat,
  er: {U32.to_nat(p8) == r : Nat}, es: {U32.to_nat(p16) == s : Nat}, et: {U32.to_nat(p24) == t : Nat},
  sq: {Nat.mul(r, r) == s : Nat}, cu: {Nat.mul(s, r) == t : Nat},
  e2: {Nat.add(Nat.mul(U32.to_nat(a), r), U32.to_nat(W.lo(b, 8))) == U32.to_nat(b) : Nat},
  e1: {Nat.add(Nat.mul(U32.to_nat(b), r), U32.to_nat(W.lo(c, 8))) == U32.to_nat(c) : Nat},
  e0: {Nat.add(Nat.mul(U32.to_nat(c), r), U32.to_nat(W.lo(w, 8))) == U32.to_nat(w) : Nat}) ->
  {U32.add(U32.add(U32.add(U32.mul(a, p24), U32.mul(W.lo(b, 8), p16)), U32.mul(W.lo(c, 8), p8)), W.lo(w, 8)) == w : U32}:
  eval(a, W.lo(b, 8), W.lo(c, 8), W.lo(w, 8), w, p24, p16, p8, t, s, r, et, es, er,
    pack.nat(U32.to_nat(a), U32.to_nat(W.lo(b, 8)), U32.to_nat(W.lo(c, 8)), U32.to_nat(W.lo(w, 8)),
      r, s, t, U32.to_nat(c), U32.to_nat(b), U32.to_nat(w), sq, cu, e2, e1, e0))

def scale.times(+a: Nat, +b: Nat, +c: Nat, e: {Nat.add(a, b) == c : Nat}) -> {Nat.mul(L.pow2(a), L.pow2(b)) == L.pow2(c) : Nat}:
  %e : {Nat.mul(L.pow2(a), L.pow2(b)) == L.pow2(_) : Nat}
  Equal.sym(Nat, L.pow2(Nat.add(a, b)), Nat.mul(L.pow2(a), L.pow2(b)), F.pow2_add(a, b))

def scale.nat(+k: Nat, +v: U32, h: N.lt(k, 32n), e: {U32.shln(1, k) == v : U32}) ->
  {U32.to_nat(v) == L.pow2(k) : Nat}:
  %e : {U32.to_nat(_) == L.pow2(k) : Nat}
  F.shln_one_nat(k, h)

def byte.parts(+a: U32, +b: U32, +c: U32, +w: U32,
  e2: {Nat.add(Nat.mul(U32.to_nat(a), L.pow2(8n)), U32.to_nat(W.lo(b, 8))) == U32.to_nat(b) : Nat},
  e1: {Nat.add(Nat.mul(U32.to_nat(b), L.pow2(8n)), U32.to_nat(W.lo(c, 8))) == U32.to_nat(c) : Nat},
  e0: {Nat.add(Nat.mul(U32.to_nat(c), L.pow2(8n)), U32.to_nat(W.lo(w, 8))) == U32.to_nat(w) : Nat}) ->
  {U32.add(U32.add(U32.add(U32.mul(a, 16777216), U32.mul(W.lo(b, 8), 65536)), U32.mul(W.lo(c, 8), 256)), W.lo(w, 8)) == w : U32}:
  byte.parts.at(a, b, c, w, 256, 65536, 16777216, L.pow2(8n), L.pow2(16n), L.pow2(24n),
    scale.nat(8n, 256, {==}, {==}), scale.nat(16n, 65536, {==}, {==}), scale.nat(24n, 16777216, {==}, {==}),
    scale.times(8n, 8n, 16n, {==}), scale.times(16n, 8n, 24n, {==}), e2, e1, e0)

def split.after(+w: U32, +k: Nat) ->
  {Nat.add(Nat.mul(U32.to_nat(U32.shrn(w, Nat.add(8n, k))), L.pow2(8n)), U32.to_nat(W.lo(U32.shrn(w, k), 8))) == U32.to_nat(U32.shrn(w, k)) : Nat}:
  %Packed.shrn_add(w, k, 8n) : {Nat.add(Nat.mul(U32.to_nat(_), L.pow2(8n)), U32.to_nat(W.lo(U32.shrn(w, k), 8))) == U32.to_nat(U32.shrn(w, k)) : Nat}
  byte.split(U32.shrn(w, k))

def pack(+w: U32) -> {U32.add(U32.add(U32.add(U32.mul(U32.shrn(w, 24n), 16777216), U32.mul(U32.and(U32.shrn(w, 16n), 255), 65536)),
  U32.mul(U32.and(U32.shrn(w, 8n), 255), 256)), U32.and(w, 255)) == w : U32}:
  byte.parts(U32.shrn(w, 24n), U32.shrn(w, 16n), U32.shrn(w, 8n), w, split.after(w, 16n), split.after(w, 8n), byte.split(w))
