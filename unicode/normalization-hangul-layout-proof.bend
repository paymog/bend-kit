import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./unicode.bend as U
import ./normalization-fixed-proof.bend as F
import ./normalization-hangul-arithmetic-proof.bend as A

def multiply_small(+v: U32, +m: U32, +count: Nat, +hi: U32, e: {Nat.mul(count, U32.to_nat(m)) == U32.to_nat(hi) : Nat},
    h: N.lt(U32.to_nat(v), count)) -> {U32.to_nat(U32.mul(v, m)) == Nat.mul(U32.to_nat(v), U32.to_nat(m)) : Nat}:
  +p = Nat.mul(U32.to_nat(v), U32.to_nat(m))
  +q = Nat.mul(count, U32.to_nat(m))
  +le = N.mul_le_mul_right(U32.to_nat(v), count, U32.to_nat(m), N.le_of_lt(U32.to_nat(v), count, h))
  +room : N.lt(p, L.pow2(32n)) = N.lt_of_le_of_lt(p, q, L.pow2(32n), le,
    (%Equal.sym(Nat, q, U32.to_nat(hi), e) : N.lt(_, L.pow2(32n)); L.u32_to_nat_lt(hi)))
  L.u32_mul_nat(v, m, room)

def digit_pair(+v: U32, +t: U32, +m: U32, +count: Nat, +cap: U32, +e: {Nat.mul(count, U32.to_nat(m)) == U32.to_nat(cap) : Nat},
    +lv: N.lt(U32.to_nat(v), count), lt: N.lt(U32.to_nat(t), U32.to_nat(m))) ->
    {U32.to_nat(U32.add(U32.mul(v, m), t)) == Nat.add(Nat.mul(U32.to_nat(v), U32.to_nat(m)), U32.to_nat(t)) : Nat} &
      N.lt(U32.to_nat(U32.add(U32.mul(v, m), t)), U32.to_nat(cap)):
  +x = U32.to_nat(v)
  +y = U32.to_nat(t)
  +d = U32.to_nat(m)
  +p = U32.mul(v, m)
  +pn = U32.to_nat(p)
  +cap0 = U32.to_nat(cap)
  +s = Nat.add(Nat.mul(x, d), y)
  +z = U32.add(p, t)
  +prod_eq = multiply_small(v, m, count, cap, e, lv)
  +inside : N.lt(s, cap0) = (%e : N.lt(s, _); A.group(x, count, d, y, lv, lt))
  +no_wrap : N.lt(Nat.add(pn, y), L.pow2(32n)) = (%Equal.sym(Nat, pn, Nat.mul(x, d), prod_eq) : N.lt(Nat.add(_, y), L.pow2(32n));
    N.lt_trans(s, cap0, L.pow2(32n), inside, L.u32_to_nat_lt(cap)))
  +exact = Equal.trans(Nat, U32.to_nat(z), Nat.add(pn, y), s, L.u32_add_nat(p, t, no_wrap),
    Equal.cong(Nat, Nat, q => Nat.add(q, y), pn, Nat.mul(x, d), prod_eq))
  (exact, (%Equal.sym(Nat, U32.to_nat(z), s, exact) : N.lt(_, cap0); inside))

def bytes(+l: U32, +v: U32, +t: U32) -> String:
  +z = U32.add(4519, t)
  SCon{Chr{U32.add(4352, l)}, SCon{Chr{U32.add(4449, v)}, Bool.pick(String, U32.is_eq(t, 0), "", F.one(z))}}

def shape(+s: U32, +l: U32, +v: U32, +t: U32, +r: U32, a: {U32.div(s, 588) == l : U32} & {U32.mod(s, 588) == r : U32},
    b: {U32.div(r, 28) == v : U32} & {U32.mod(r, 28) == t : U32}, c: {U32.mod(s, 28) == t : U32}) -> {U.hangul.dec(s) == bytes(l, v, t) : String}:
  (i, rem) = a
  (j, tr) = b
  %Equal.sym(U32, U32.mod(s, 28), t, c) :
    {SCon{Chr{U32.add(4352, U32.div(s, 588))}, SCon{Chr{U32.add(4449, U32.div(U32.mod(s, 588), 28))}, Bool.pick(String, U32.is_eq(_, 0), "", F.one(U32.add(4519, _)))}} == bytes(l, v, t) : String}
  %Equal.sym(U32, U32.div(s, 588), l, i) :
    {SCon{Chr{U32.add(4352, _)}, SCon{Chr{U32.add(4449, U32.div(U32.mod(s, 588), 28))}, Bool.pick(String, U32.is_eq(t, 0), "", F.one(U32.add(4519, t)))}} == bytes(l, v, t) : String}
  %Equal.sym(U32, U32.mod(s, 588), r, rem) :
    {SCon{Chr{U32.add(4352, l)}, SCon{Chr{U32.add(4449, U32.div(_, 28))}, Bool.pick(String, U32.is_eq(t, 0), "", F.one(U32.add(4519, t)))}} == bytes(l, v, t) : String}
  %Equal.sym(U32, U32.div(r, 28), v, j) :
    {SCon{Chr{U32.add(4352, l)}, SCon{Chr{U32.add(4449, _)}, Bool.pick(String, U32.is_eq(t, 0), "", F.one(U32.add(4519, t)))}} == bytes(l, v, t) : String}
  {==}

def reassociate(+l: Nat, +v: Nat, +m: Nat, +t: Nat, +d: Nat, +row: Nat,
    e: {row == Nat.add(Nat.mul(l, m), v) : Nat}) ->
    {Nat.add(Nat.mul(row, t), d) == Nat.add(Nat.mul(l, Nat.mul(m, t)), Nat.add(Nat.mul(v, t), d)) : Nat}:
  +s = Nat.add(Nat.mul(l, m), v)
  %Equal.sym(Nat, row, s, e) : {Nat.add(Nat.mul(_, t), d) == Nat.add(Nat.mul(l, Nat.mul(m, t)), Nat.add(Nat.mul(v, t), d)) : Nat}
  %Equal.sym(Nat, Nat.mul(s, t), Nat.add(Nat.mul(Nat.mul(l, m), t), Nat.mul(v, t)), N.add_mul(Nat.mul(l, m), v, t)) :
    {Nat.add(_, d) == Nat.add(Nat.mul(l, Nat.mul(m, t)), Nat.add(Nat.mul(v, t), d)) : Nat}
  %Equal.sym(Nat, Nat.mul(Nat.mul(l, m), t), Nat.mul(l, Nat.mul(m, t)), N.mul_assoc(l, m, t)) :
    {Nat.add(Nat.add(_, Nat.mul(v, t)), d) == Nat.add(Nat.mul(l, Nat.mul(m, t)), Nat.add(Nat.mul(v, t), d)) : Nat}
  N.add_assoc(Nat.mul(l, Nat.mul(m, t)), Nat.mul(v, t), d)

def mod_at(+s: U32, +q: U32, +t: U32, rem: N.lt(U32.to_nat(t), 28n), e: {U32.to_nat(s) == Nat.add(Nat.mul(U32.to_nat(q), 28n), U32.to_nat(t)) : Nat}) -> {U32.mod(s, 28) == t : U32}:
  +x = U32.to_nat(s)
  +u = U32.to_nat(t)
  +k = U32.to_nat(q)
  +eq = L.mod_unique(k, u, x, 28n, rem, Equal.sym(Nat, x, Nat.add(Nat.mul(k, 28n), u), e))
  L.u32_to_nat_inj(U32.mod(s, 28), t, Equal.trans(Nat, U32.to_nat(U32.mod(s, 28)), Nat.mod(x, 28n), u, L.u32_mod_nat(s, 28, {==}), Equal.sym(Nat, u, Nat.mod(x, 28n), eq)))

def use_remainder(+s: U32, +l: U32, +v: U32, +t: U32, +q: U32, +r: U32, +trailing: N.lt(U32.to_nat(t), 28n),
    q_at: {U32.to_nat(q) == Nat.add(Nat.mul(U32.to_nat(l), 21n), U32.to_nat(v)) : Nat},
    +s_at: {U32.to_nat(s) == Nat.add(Nat.mul(U32.to_nat(q), 28n), U32.to_nat(t)) : Nat},
    +split: {U32.to_nat(r) == Nat.add(Nat.mul(U32.to_nat(v), 28n), U32.to_nat(t)) : Nat}, small: N.lt(U32.to_nat(r), U32.to_nat(588))) -> {U.hangul.dec(s) == bytes(l, v, t) : String}:
  +i = U32.to_nat(l)
  +j = U32.to_nat(v)
  +u = U32.to_nat(t)
  +r0 = Nat.add(Nat.mul(j, 28n), u)
  +first = Nat.add(Nat.mul(i, U32.to_nat(588)), U32.to_nat(r))
  +mid = Nat.add(Nat.mul(i, U32.to_nat(588)), r0)
  +all = Nat.add(Nat.mul(U32.to_nat(q), 28n), u)
  +e = reassociate(i, j, 21n, 28n, u, U32.to_nat(q), q_at)
  +native = U32.to_nat(s)
  +identity : {first == native : Nat} = Equal.trans(Nat, first, mid, native,
    Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(i, U32.to_nat(588)), z), U32.to_nat(r), r0, split),
    Equal.trans(Nat, mid, all, native, Equal.sym(Nat, all, mid, e), Equal.sym(Nat, native, all, s_at)))
  shape(s, l, v, t, r, A.parts(s, 588, l, r, {==}, small, identity), A.parts(r, 28, v, t, {==}, trailing, Equal.sym(Nat, U32.to_nat(r), r0, split)),
    mod_at(s, q, t, trailing, s_at))

