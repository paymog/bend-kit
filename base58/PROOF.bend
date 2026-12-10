import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/list.bend as MList
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ./LAWS.bend as Laws
import ./base58.bend as B58

def div_lt.grow(+p: Nat, +b: Nat) -> MNat.lt(1n+p, Nat.mul(1n+p, 2n+b)):
  %MNat.mul_one(1n+p) : {Nat.is_lt(_, Nat.mul(1n+p, 2n+b)) == True{} : Bool}
  MNat.mul_lt_mul_of_pos_left(1n, 2n+b, p, {==})

# Dividing 1 + p by a base of at least 2 gives at most p.
def div_lt(+p: Nat, +b: Nat) -> MNat.le(Nat.div(1n+p, 2n+b), p):
  no = Equal.trans(Bool, Nat.is_le(1n+p, Nat.div(1n+p, 2n+b)), Nat.is_le(Nat.mul(1n+p, 2n+b), 1n+p), False{},
    MNat.le_div_iff_mul_le(1n+p, 1n+p, 1n+b), MNat.not_le_of_lt(1n+p, Nat.mul(1n+p, 2n+b), div_lt.grow(p, b)))
  MNat.le_of_lt_succ(Nat.div(1n+p, 2n+b), p, MNat.lt_of_not_le(1n+p, Nat.div(1n+p, 2n+b), no))

# r + B (v m + q) = (d + B v) m + c when r + B q = d m + c.
def alg(+r: Nat, +q: Nat, +v: Nat, +m: Nat, +d: Nat, +c: Nat, +B: Nat,
  e1: {Nat.add(r, Nat.mul(B, q)) == Nat.add(Nat.mul(d, m), c) : Nat}) -> {Nat.add(r, Nat.mul(B, Nat.add(Nat.mul(v, m), q))) == Nat.add(Nat.mul(Nat.add(d, Nat.mul(B, v)), m), c) : Nat}:
  %MNat.add_mul_sym(d, Nat.mul(B, v), m) : {Nat.add(r, Nat.mul(B, Nat.add(Nat.mul(v, m), q))) == Nat.add(_, c) : Nat}
  %MNat.mul_assoc_sym(B, v, m) : {Nat.add(r, Nat.mul(B, Nat.add(Nat.mul(v, m), q))) == Nat.add(Nat.add(Nat.mul(d, m), _), c) : Nat}
  %MNat.add_assoc_sym(Nat.mul(d, m), Nat.mul(B, Nat.mul(v, m)), c) : {Nat.add(r, Nat.mul(B, Nat.add(Nat.mul(v, m), q))) == _ : Nat}
  %MNat.add_comm(c, Nat.mul(B, Nat.mul(v, m))) : {Nat.add(r, Nat.mul(B, Nat.add(Nat.mul(v, m), q))) == Nat.add(Nat.mul(d, m), _) : Nat}
  %MNat.add_assoc(Nat.mul(d, m), c, Nat.mul(B, Nat.mul(v, m))) : {Nat.add(r, Nat.mul(B, Nat.add(Nat.mul(v, m), q))) == _ : Nat}
  %e1 : {Nat.add(r, Nat.mul(B, Nat.add(Nat.mul(v, m), q))) == Nat.add(_, Nat.mul(B, Nat.mul(v, m))) : Nat}
  %MNat.add_assoc_sym(r, Nat.mul(B, q), Nat.mul(B, Nat.mul(v, m))) : {Nat.add(r, Nat.mul(B, Nat.add(Nat.mul(v, m), q))) == _ : Nat}
  %MNat.add_comm(Nat.mul(B, Nat.mul(v, m)), Nat.mul(B, q)) : {Nat.add(r, Nat.mul(B, Nat.add(Nat.mul(v, m), q))) == Nat.add(r, _) : Nat}
  %MNat.mul_add(B, Nat.mul(v, m), q) : {Nat.add(r, Nat.mul(B, Nat.add(Nat.mul(v, m), q))) == Nat.add(r, _) : Nat}
  {==}

def disc(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def no(h: {False{} == True{} : Bool}) -> Empty:
  %h : disc(_)
  Unit{}

# Every digit is below k.
def All(+k: Nat, xs: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, +t}:
      +Sigma<MNat.lt(x, k), _ => All(k, t)>

# spill writes out every digit of c while c <= f.
def spill_val(+f: Nat, +c: Nat, +b: Nat, h: MNat.le(c, f)) -> {B58.val(2n+b, B58.spill(f, 2n+b, c)) == c : Nat}:
  match f c:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({B58.val(2n+b, B58.spill(0n, 2n+b, 1n+q)) == 1n+q : Nat}, no(h))
    case 1n+g 0n:
      {==}
    case 1n+g 1n+q:
      ih = spill_val(g, Nat.div(1n+q, 2n+b), b,
        MNat.le_trans(Nat.div(1n+q, 2n+b), q, g, div_lt(q, b), MNat.le_of_succ_le_succ(q, g, h)))
      %Equal.sym(Nat, B58.val(2n+b, B58.spill(g, 2n+b, Nat.div(1n+q, 2n+b))), Nat.div(1n+q, 2n+b), ih) :
        {Nat.add(Nat.mod(1n+q, 2n+b), Nat.mul(2n+b, _)) == 1n+q : Nat}
      MNat.mod_add_div(1n+q, 2n+b)

def spill_all(+f: Nat, +c: Nat, +b: Nat) -> All(2n+b, B58.spill(f, 2n+b, c)):
  match f c:
    case 0n _:
      Unit{}
    case 1n+g 0n:
      Unit{}
    case 1n+g 1n+q:
      (MNat.mod_lt(1n+q, 1n+b), spill_all(g, Nat.div(1n+q, 2n+b), b))

# mul_add computes val(ds) * m + c.
def mul_add_val(+ds: List<&2, Nat>, +b: Nat, +m: Nat, +c: Nat) ->
  {B58.val(2n+b, B58.mul_add(ds, 2n+b, m, c)) == Nat.add(Nat.mul(B58.val(2n+b, ds), m), c) : Nat}:
  match ds:
    case Nil{}:
      spill_val(c, c, b, MNat.le_refl(c))
    case Con{+d, +t}:
      +x = Nat.add(Nat.mul(d, m), c)
      ih = mul_add_val(t, b, m, Nat.div(x, 2n+b))
      %Equal.sym(Nat, B58.val(2n+b, B58.mul_add(t, 2n+b, m, Nat.div(x, 2n+b))), Nat.add(Nat.mul(B58.val(2n+b, t), m), Nat.div(x, 2n+b)), ih) :
        {Nat.add(Nat.mod(x, 2n+b), Nat.mul(2n+b, _)) == Nat.add(Nat.mul(Nat.add(d, Nat.mul(2n+b, B58.val(2n+b, t))), m), c) : Nat}
      alg(Nat.mod(x, 2n+b), Nat.div(x, 2n+b), B58.val(2n+b, t), m, d, c, 2n+b, MNat.mod_add_div(x, 2n+b))

def mul_add_all(+ds: List<&2, Nat>, +b: Nat, +m: Nat, +c: Nat) -> All(2n+b, B58.mul_add(ds, 2n+b, m, c)):
  match ds:
    case Nil{}:
      spill_all(c, c, b)
    case Con{+d, +t}:
      +x = Nat.add(Nat.mul(d, m), c)
      (MNat.mod_lt(x, 1n+b), mul_add_all(t, b, m, Nat.div(x, 2n+b)))

# The value of big-endian digits xs, with a carried in front: vbe(m, [x, y], a) = (a m + x) m + y.
def vbe(+m: Nat, xs: List<&2, Nat>, +a: Nat) -> Nat:
  match xs:
    case Nil{}:
      a
    case Con{+x, t}:
      vbe(m, t, Nat.add(Nat.mul(a, m), x))

def convert_val(+xs: List<&2, Nat>, +b: Nat, +m: Nat, +acc: List<&2, Nat>) ->
  {B58.val(2n+b, B58.convert(xs, 2n+b, m, acc)) == vbe(m, xs, B58.val(2n+b, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %mul_add_val(acc, b, m, x) :
        {B58.val(2n+b, B58.convert(t, 2n+b, m, B58.mul_add(acc, 2n+b, m, x))) == vbe(m, t, _) : Nat}
      convert_val(t, b, m, B58.mul_add(acc, 2n+b, m, x))

def convert_all(+xs: List<&2, Nat>, +b: Nat, +m: Nat, +acc: List<&2, Nat>, h: All(2n+b, acc)) ->
  All(2n+b, B58.convert(xs, 2n+b, m, acc)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +t}:
      convert_all(t, b, m, B58.mul_add(acc, 2n+b, m, x), mul_add_all(acc, b, m, x))

# The top digit is not zero; Nil is normal.
def Norm(xs: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, Nil{}}:
      {Nat.is_eq(x, 0n) == False{} : Bool}
    case Con{+x, Con{+y, +r}}:
      Norm(Con{y, r})

def trim_cons_val(+u: List<&2, Nat>, +d: Nat, +b: Nat) ->
  {B58.val(2n+b, B58.trim.cons(u, d)) == Nat.add(d, Nat.mul(2n+b, B58.val(2n+b, u))) : Nat}:
  match u d:
    case Nil{} 0n:
      %MNat.mul_zero_sym(2n+b) : {0n == Nat.add(0n, _) : Nat}
      {==}
    case Nil{} 1n+p:
      {==}
    case Con{+h, +r} _:
      {==}

def trim_val(+ds: List<&2, Nat>, +b: Nat) -> {B58.val(2n+b, B58.trim(ds)) == B58.val(2n+b, ds) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      %trim_val(t, b) : {B58.val(2n+b, B58.trim(Con{d, t})) == Nat.add(d, Nat.mul(2n+b, _)) : Nat}
      trim_cons_val(B58.trim(t), d, b)

def trim_cons_all(+u: List<&2, Nat>, +d: Nat, +k: Nat, hd: MNat.lt(d, k), hu: All(k, u)) -> All(k, B58.trim.cons(u, d)):
  match u d:
    case Nil{} 0n:
      Unit{}
    case Nil{} 1n+p:
      (hd, Unit{})
    case Con{+h, +r} _:
      (hd, hu)

def trim_all(+ds: List<&2, Nat>, +k: Nat, h: All(k, ds)) -> All(k, B58.trim(ds)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +t}:
      (hd, ht) = h
      trim_cons_all(B58.trim(t), d, k, hd, trim_all(t, k, ht))

def trim_cons_norm(+u: List<&2, Nat>, +d: Nat, nu: Norm(u)) -> Norm(B58.trim.cons(u, d)):
  match u d:
    case Nil{} 0n:
      Unit{}
    case Nil{} 1n+p:
      {==}
    case Con{+h, +r} _:
      nu

def trim_norm(+ds: List<&2, Nat>) -> Norm(B58.trim(ds)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +t}:
      trim_cons_norm(B58.trim(t), d, trim_norm(t))

# A normal digit list that is not Nil has a positive value.
def pos(+t: List<&2, Nat>, +x: Nat, +b: Nat, n: Norm(Con{x, t})) -> MNat.lt(0n, B58.val(2n+b, Con{x, t})):
  match t:
    case Nil{}:
      %MNat.mul_zero_sym(2n+b) : {Nat.is_lt(0n, Nat.add(x, _)) == True{} : Bool}
      %MNat.add_zero_sym(x) : {Nat.is_lt(0n, _) == True{} : Bool}
      MNat.pos_of_ne_zero(x, n)
    case Con{+y, +r}:
      +v = B58.val(2n+b, Con{y, r})
      MNat.lt_of_lt_of_le(0n, v, Nat.add(x, Nat.mul(2n+b, v)), pos(r, y, b, n),
        MNat.le_trans(v, Nat.mul(2n+b, v), Nat.add(x, Nat.mul(2n+b, v)), MNat.le_mul_of_pos_left(v, 1n+b), MNat.le_add_left(Nat.mul(2n+b, v), x)))

def zero_lt_absurd(+v: Nat, e: {0n == v : Nat}, h: MNat.lt(0n, v)) -> Empty:
  MNat.lt_irrefl(0n, (%Equal.sym(Nat, 0n, v, e) : MNat.lt(0n, _); h))

def lt_zero_zero(+v: Nat, e: {0n == v : Nat}, h: MNat.lt(0n, v)) -> MNat.lt(0n, 0n):
  %Equal.sym(Nat, 0n, v, e) : MNat.lt(0n, _)
  h

def digit_div(+y: Nat, +v: Nat, +b: Nat, hy: MNat.lt(y, 2n+b)) -> {Nat.div(Nat.add(y, Nat.mul(2n+b, v)), 2n+b) == v : Nat}:
  %MNat.add_mul_div_left_sym(y, v, 1n+b) : {_ == v : Nat}
  %Equal.sym(Nat, Nat.div(y, 2n+b), 0n, MNat.div_eq_zero_of_le(y, 1n+b, MNat.le_of_lt_succ(y, 1n+b, hy))) : {Nat.add(_, v) == v : Nat}
  {==}

def digit_eq(+x: Nat, +y: Nat, +vs: Nat, +vt: Nat, +b: Nat, hx: MNat.lt(x, 2n+b), hy: MNat.lt(y, 2n+b),
  e: {Nat.add(x, Nat.mul(2n+b, vs)) == Nat.add(y, Nat.mul(2n+b, vt)) : Nat}) -> {x == y : Nat}:
  %MNat.mod_eq_of_lt(y, 2n+b, hy) : {x == _ : Nat}
  %MNat.add_mul_mod_self_left(y, 2n+b, vt) : {x == _ : Nat}
  %e : {x == Nat.mod(_, 2n+b) : Nat}
  %MNat.add_mul_mod_self_left_sym(x, 2n+b, vs) : {x == _ : Nat}
  Equal.sym(Nat, Nat.mod(x, 2n+b), x, MNat.mod_eq_of_lt(x, 2n+b, hx))

def tail_eq(+x: Nat, +y: Nat, +vs: Nat, +vt: Nat, +b: Nat, hx: MNat.lt(x, 2n+b), hy: MNat.lt(y, 2n+b),
  e: {Nat.add(x, Nat.mul(2n+b, vs)) == Nat.add(y, Nat.mul(2n+b, vt)) : Nat}) -> {vs == vt : Nat}:
  %digit_div(y, vt, b, hy) : {vs == _ : Nat}
  %e : {vs == Nat.div(_, 2n+b) : Nat}
  Equal.sym(Nat, Nat.div(Nat.add(x, Nat.mul(2n+b, vs)), 2n+b), vs, digit_div(x, vs, b, hx))

def norm_tail(+x: Nat, +s: List<&2, Nat>, n: Norm(Con{x, s})) -> Norm(s):
  match s:
    case Nil{}:
      Unit{}
    case Con{+y, +r}:
      n

# Normal digit lists below the base with equal values are equal.
def uniq(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +b: Nat, +ax: All(2n+b, xs), +ay: All(2n+b, ys),
  +nx: Norm(xs), +ny: Norm(ys), +e: {B58.val(2n+b, xs) == B58.val(2n+b, ys) : Nat}) -> {xs == ys : List<&2, Nat>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +t}:
      Empty.absurd({Nil{} == Con{y, t} : List<&2, Nat>}, MNat.lt_irrefl(0n, lt_zero_zero(B58.val(2n+b, Con{y, t}), e, pos(t, y, b, ny))))
    case Con{+x, +s} Nil{}:
      Empty.absurd({Con{x, s} == Nil{} : List<&2, Nat>}, MNat.lt_irrefl(0n, lt_zero_zero(B58.val(2n+b, Con{x, s}), Equal.sym(Nat, B58.val(2n+b, Con{x, s}), 0n, e), pos(s, x, b, nx))))
    case Con{+x, +s} Con{+y, +t}:
      (+hx, +as) = ax
      (+hy, +at) = ay
      exy = digit_eq(x, y, B58.val(2n+b, s), B58.val(2n+b, t), b, hx, hy, e)
      est = tail_eq(x, y, B58.val(2n+b, s), B58.val(2n+b, t), b, hx, hy, e)
      ih = uniq(s, t, b, as, at, norm_tail(x, s, nx), norm_tail(y, t, ny), est)
      %exy : {Con{x, s} == Con{_, t} : List<&2, Nat>}
      %ih : {Con{x, s} == Con{x, _} : List<&2, Nat>}
      {==}

def rev_cons(+d: Nat, +t: List<&2, Nat>) ->
  {List.reverse(&2, Nat, Con{d, t}) == List.append(&2, Nat, List.reverse(&2, Nat, t), [d]) : List<&2, Nat>}:
  MList.reverse_go_spec(&2, Nat, t, [d])

def vbe_snoc(+m: Nat, +xs: List<&2, Nat>, +x: Nat, +a: Nat) ->
  {vbe(m, List.append(&2, Nat, xs, [x]), a) == Nat.add(Nat.mul(vbe(m, xs, a), m), x) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      vbe_snoc(m, t, x, Nat.add(Nat.mul(a, m), y))

# Big-endian value of the reverse is the little-endian value.
def vr(+m: Nat, +ds: List<&2, Nat>) -> {vbe(m, List.reverse(&2, Nat, ds), 0n) == B58.val(m, ds) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      +v = B58.val(m, t)
      %Equal.sym(List<&2, Nat>, List.reverse(&2, Nat, Con{d, t}), List.append(&2, Nat, List.reverse(&2, Nat, t), [d]), rev_cons(d, t)) :
        {vbe(m, _, 0n) == Nat.add(d, Nat.mul(m, v)) : Nat}
      %Equal.sym(Nat, vbe(m, List.append(&2, Nat, List.reverse(&2, Nat, t), [d]), 0n), Nat.add(Nat.mul(vbe(m, List.reverse(&2, Nat, t), 0n), m), d), vbe_snoc(m, List.reverse(&2, Nat, t), d, 0n)) :
        {_ == Nat.add(d, Nat.mul(m, v)) : Nat}
      %Equal.sym(Nat, vbe(m, List.reverse(&2, Nat, t), 0n), v, vr(m, t)) :
        {Nat.add(Nat.mul(_, m), d) == Nat.add(d, Nat.mul(m, v)) : Nat}
      %MNat.mul_comm(v, m) : {Nat.add(Nat.mul(v, m), d) == Nat.add(d, _) : Nat}
      MNat.add_comm(Nat.mul(v, m), d)

def all_app(+k: Nat, +xs: List<&2, Nat>, +ys: List<&2, Nat>, +ax: All(k, xs), +ay: All(k, ys)) ->
  All(k, List.append(&2, Nat, xs, ys)):
  match xs:
    case Nil{}:
      ay
    case Con{+x, +t}:
      (+hx, +at) = ax
      (hx, all_app(k, t, ys, at, ay))

def all_rev(+k: Nat, +xs: List<&2, Nat>, +ax: All(k, xs)) -> All(k, List.reverse(&2, Nat, xs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (+hx, +at) = ax
      %Equal.sym(List<&2, Nat>, List.reverse(&2, Nat, Con{x, t}), List.append(&2, Nat, List.reverse(&2, Nat, t), [x]), rev_cons(x, t)) :
        All(k, _)
      all_app(k, List.reverse(&2, Nat, t), [x], all_rev(k, t, at), (hx, Unit{}))

# The first digit is not zero.
def HeadPos(xs: List<&2, Nat>) -> Type:
  match xs:
    case Nil{}:
      Empty
    case Con{0n, +t}:
      Empty
    case Con{1n+p, +t}:
      Unit

def no2(h: {True{} == False{} : Bool}) -> Empty:
  no(Equal.sym(Bool, True{}, False{}, h))

def hp_snoc(+xs: List<&2, Nat>, +x: Nat, h: HeadPos(xs)) -> HeadPos(List.append(&2, Nat, xs, [x])):
  match xs:
    case Nil{}:
      Empty.absurd(HeadPos([x]), h)
    case Con{0n, +t}:
      Empty.absurd(HeadPos(Con{0n, List.append(&2, Nat, t, [x])}), h)
    case Con{1n+p, +t}:
      Unit{}

def nr(+t: List<&2, Nat>, +d: Nat, +n: Norm(Con{d, t})) -> HeadPos(List.reverse(&2, Nat, Con{d, t})):
  match t:
    case Nil{}:
      match d:
        case 0n:
          Empty.absurd(HeadPos([0n]), no2(n))
        case 1n+q:
          Unit{}
    case Con{+e, +r}:
      %Equal.sym(List<&2, Nat>, List.reverse(&2, Nat, Con{d, Con{e, r}}), List.append(&2, Nat, List.reverse(&2, Nat, Con{e, r}), [d]), rev_cons(d, Con{e, r})) :
        HeadPos(_)
      hp_snoc(List.reverse(&2, Nat, Con{e, r}), d, nr(r, e, n))

def hp_of(+ds: List<&2, Nat>, +b: Nat, +n: Norm(ds), pos: MNat.lt(0n, B58.val(2n+b, ds))) -> HeadPos(List.reverse(&2, Nat, ds)):
  match ds:
    case Nil{}:
      Empty.absurd(HeadPos(Nil{}), MNat.lt_irrefl(0n, pos))
    case Con{+d, +t}:
      nr(t, d, n)

def norm_snoc(+ys: List<&2, Nat>, +p: Nat) -> Norm(List.append(&2, Nat, ys, [1n+p])):
  match ys:
    case Nil{}:
      {==}
    case Con{+y, Nil{}}:
      {==}
    case Con{+y, Con{+z, +r}}:
      norm_snoc(Con{z, r}, p)

def rn(+t: List<&2, Nat>, +p: Nat) -> Norm(List.reverse(&2, Nat, Con{1n+p, t})):
  %Equal.sym(List<&2, Nat>, List.reverse(&2, Nat, Con{1n+p, t}), List.append(&2, Nat, List.reverse(&2, Nat, t), [1n+p]), rev_cons(1n+p, t)) :
    Norm(_)
  norm_snoc(List.reverse(&2, Nat, t), p)

def le_mul_right(+a: Nat, +m: Nat) -> MNat.le(a, Nat.mul(a, 2n+m)):
  %MNat.mul_comm(2n+m, a) : MNat.le(a, _)
  MNat.le_mul_of_pos_left(a, 1n+m)

def vbe_ge(+m: Nat, +t: List<&2, Nat>, +a: Nat) -> MNat.le(a, vbe(2n+m, t, a)):
  match t:
    case Nil{}:
      MNat.le_refl(a)
    case Con{+x, +r}:
      +y = Nat.add(Nat.mul(a, 2n+m), x)
      MNat.le_trans(a, y, vbe(2n+m, r, y),
        MNat.le_trans(a, Nat.mul(a, 2n+m), y, le_mul_right(a, m), MNat.le_add_right(Nat.mul(a, 2n+m), x)),
        vbe_ge(m, r, y))

def rebase_all(+xs: List<&2, Nat>, +b: Nat, +m: Nat) -> All(2n+b, B58.rebase(xs, 2n+b, 2n+m)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{0n, +t}:
      ({==}, rebase_all(t, b, m))
    case Con{1n+p, +t}:
      all_rev(2n+b, B58.trim(B58.convert(Con{1n+p, t}, 2n+b, 2n+m, Nil{})),
        trim_all(B58.convert(Con{1n+p, t}, 2n+b, 2n+m, Nil{}), 2n+b, convert_all(Con{1n+p, t}, b, 2n+m, Nil{}, Unit{})))

def rebase_hp(+ys: List<&2, Nat>, +b: Nat, +m: Nat, h: HeadPos(ys)) ->
  {B58.rebase(ys, b, m) == List.reverse(&2, Nat, B58.trim(B58.convert(ys, b, m, Nil{}))) : List<&2, Nat>}:
  match ys:
    case Nil{}:
      Empty.absurd({Nil{} == List.reverse(&2, Nat, B58.trim(B58.convert(Nil{}, b, m, Nil{}))) : List<&2, Nat>}, h)
    case Con{0n, +t}:
      Empty.absurd({B58.rebase(Con{0n, t}, b, m) == List.reverse(&2, Nat, B58.trim(B58.convert(Con{0n, t}, b, m, Nil{}))) : List<&2, Nat>}, h)
    case Con{1n+p, +t}:
      {==}

# The value of a list after one rebase, little-endian, equals its big-endian value.
def conv_val(+xs: List<&2, Nat>, +b: Nat, +m: Nat) ->
  {B58.val(2n+b, B58.trim(B58.convert(xs, 2n+b, m, Nil{}))) == vbe(m, xs, 0n) : Nat}:
  %convert_val(xs, b, m, Nil{}) : {B58.val(2n+b, B58.trim(B58.convert(xs, 2n+b, m, Nil{}))) == _ : Nat}
  trim_val(B58.convert(xs, 2n+b, m, Nil{}), b)

# The big-endian value of a list equals the little-endian value of its reverse.
def be_val(+m: Nat, +xs: List<&2, Nat>) -> {vbe(m, xs, 0n) == B58.val(m, List.reverse(&2, Nat, xs)) : Nat}:
  %MList.reverse_reverse(&2, Nat, xs) : {vbe(m, _, 0n) == B58.val(m, List.reverse(&2, Nat, xs)) : Nat}
  vr(m, List.reverse(&2, Nat, xs))

def first_le(+t: List<&2, Nat>, +p: Nat, +b: Nat, +m: Nat) ->
  MNat.le(1n+p, B58.val(2n+b, B58.trim(B58.convert(Con{1n+p, t}, 2n+b, 2n+m, Nil{})))):
  %Equal.sym(Nat, B58.val(2n+b, B58.trim(B58.convert(Con{1n+p, t}, 2n+b, 2n+m, Nil{}))), vbe(2n+m, Con{1n+p, t}, 0n), conv_val(Con{1n+p, t}, b, 2n+m)) :
    MNat.le(1n+p, _)
  vbe_ge(m, t, 1n+p)

# Rebasing to base B and back gives every list of base-M digits back.
def rt(+xs: List<&2, Nat>, +b: Nat, +m: Nat, +ax: All(2n+m, xs)) ->
  {B58.rebase(B58.rebase(xs, 2n+b, 2n+m), 2n+m, 2n+b) == xs : List<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case Con{0n, +t}:
      (+h0, +at) = ax
      %rt(t, b, m, at) : {Con{0n, B58.rebase(B58.rebase(t, 2n+b, 2n+m), 2n+m, 2n+b)} == Con{0n, _} : List<&2, Nat>}
      {==}
    case Con{1n+p, +t}:
      +xs1 = {Con{1n+p, t} : List<&2, Nat>}
      +c1 = B58.convert(xs1, 2n+b, 2n+m, Nil{})
      +t1 = B58.trim(c1)
      +r1 = List.reverse(&2, Nat, t1)
      +c2 = B58.convert(r1, 2n+m, 2n+b, Nil{})
      +t2 = B58.trim(c2)
      pos1 = MNat.lt_of_lt_of_le(0n, 1n+p, B58.val(2n+b, t1), {==}, first_le(t, p, b, m))
      hp = hp_of(t1, b, trim_norm(c1), pos1)
      v2 = Equal.trans(Nat, B58.val(2n+m, t2), vbe(2n+b, r1, 0n), B58.val(2n+m, List.reverse(&2, Nat, xs1)),
        conv_val(r1, m, 2n+b),
        Equal.trans(Nat, vbe(2n+b, r1, 0n), B58.val(2n+b, t1), B58.val(2n+m, List.reverse(&2, Nat, xs1)),
          vr(2n+b, t1),
          Equal.trans(Nat, B58.val(2n+b, t1), vbe(2n+m, xs1, 0n), B58.val(2n+m, List.reverse(&2, Nat, xs1)),
            conv_val(xs1, b, 2n+m), be_val(2n+m, xs1))))
      same = uniq(t2, List.reverse(&2, Nat, xs1), m,
        trim_all(c2, 2n+m, convert_all(r1, m, 2n+b, Nil{}, Unit{})), all_rev(2n+m, xs1, ax),
        trim_norm(c2), rn(t, p), v2)
      %Equal.sym(List<&2, Nat>, B58.rebase(r1, 2n+m, 2n+b), List.reverse(&2, Nat, t2), rebase_hp(r1, 2n+m, 2n+b, hp)) :
        {_ == xs1 : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, t2, List.reverse(&2, Nat, xs1), same) :
        {List.reverse(&2, Nat, _) == xs1 : List<&2, Nat>}
      MList.reverse_reverse(&2, Nat, xs1)

def len(s: String) -> Nat:
  match s:
    case SNil{}:
      0n
    case SCon{+c, t}:
      1n+len(t)

def unsome(-A: Data, +d: A, m: Maybe<&2, A>) -> A:
  match m:
    case None{}:
      d
    case Some{+x}:
      x

def some_inj(-A: Data, +d: A, +a: A, +b: A, e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => unsome(A, d, m), Some{a}, Some{b}, e)

def IsSome(-A: Data, m: Maybe<&2, A>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{+x}:
      Unit

def none_some(-A: Data, +x: A, e: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  %Equal.sym(Maybe<&2, A>, None{}, Some{x}, e) : IsSome(A, _)
  Unit{}

def char_eq(+h: Char, +c: Char, e: {Char.is_eq(h, c) == True{} : Bool}) -> {h == c : Char}:
  match h c:
    case Chr{+x} Chr{+y}:
      en = Equal.trans(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(y)), U32.is_eq(x, y), True{},
        Equal.sym(Bool, U32.is_eq(x, y), Nat.is_eq(U32.to_nat(x), U32.to_nat(y)), Lemmas.u32_is_eq_nat(x, y)), e)
      %Lemmas.u32_to_nat_inj(x, y, MNat.eq_of_is_eq(U32.to_nat(x), U32.to_nat(y), en)) : {Chr{x} == Chr{_} : Char}
      {==}

def Found(+s: String, +c: Char, +x: Nat) -> Data:
  +Sigma<{B58.at(s, x) == c : Char}, _ => MNat.lt(x, len(s))>

def found_succ(+h: Char, +t: String, +c: Char, +i: Nat, f: Found(t, c, i)) -> Found(SCon{h, t}, c, 1n+i):
  (at, lt) = f
  (at, MNat.succ_lt_succ(i, len(t), lt))

def idx.step(hit: Bool, rest: Maybe<&2, Nat>, +h: Char, +t: String, +c: Char, +x: Nat,
  eh: {Char.is_eq(h, c) == hit : Bool}, er: {B58.index(t, c) == rest : Maybe<&2, Nat>},
  e: {B58.index.step(hit, rest) == Some{x} : Maybe<&2, Nat>},
  ih: @i:Nat -> {B58.index(t, c) == Some{i} : Maybe<&2, Nat>} -> Found(t, c, i)) -> Found(SCon{h, t}, c, x):
  match hit rest:
    case True{} _:
      ex = some_inj(Nat, 0n, 0n, x, e)
      %ex : Found(SCon{h, t}, c, _)
      (char_eq(h, c, eh), {==})
    case False{} None{}:
      Empty.absurd(Found(SCon{h, t}, c, x), none_some(Nat, x, e))
    case False{} Some{+i}:
      ex = some_inj(Nat, 0n, 1n+i, x, e)
      %ex : Found(SCon{h, t}, c, _)
      found_succ(h, t, c, i, ih(i, er))

# A character found in s sits at the position index gives, inside s.
def idx(+s: String, +c: Char, +x: Nat, e: {B58.index(s, c) == Some{x} : Maybe<&2, Nat>}) -> Found(s, c, x):
  match s:
    case SNil{}:
      Empty.absurd(Found(SNil{}, c, x), none_some(Nat, x, e))
    case SCon{+h, +t}:
      idx.step(Char.is_eq(h, c), B58.index(t, c), h, t, c, x, {==}, {==}, e, i => ei => idx(t, c, i, ei))

def is_at(m: Maybe<&2, Nat>, +d: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+i}:
      Nat.is_eq(i, d)

def ok_at(+d: Nat) -> Bool:
  is_at(B58.index(B58.alphabet(), B58.at(B58.alphabet(), d)), d)

# ok_at holds at d, d + 1, ..., d + k - 1.
def chk(k: Nat, +d: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+j:
      Bool.and(ok_at(d), chk(j, 1n+d))

def and_l(+a: Bool, +b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a b:
    case True{} _:
      {==}
    case False{} _:
      Empty.absurd({False{} == True{} : Bool}, no(e))

def and_r(+a: Bool, +b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a b:
    case True{} _:
      e
    case False{} _:
      Empty.absurd({b == True{} : Bool}, no(e))

def from_chk(+k: Nat, +x: Nat, +d: Nat, h: {chk(k, d) == True{} : Bool}, hx: MNat.lt(x, k)) -> {ok_at(Nat.add(x, d)) == True{} : Bool}:
  match k x:
    case 0n _:
      Empty.absurd({ok_at(Nat.add(x, d)) == True{} : Bool}, MNat.lt_zero(x, hx))
    case 1n+j 0n:
      and_l(ok_at(d), chk(j, 1n+d), h)
    case 1n+j 1n+y:
      %MNat.add_succ(y, d) : {ok_at(_) == True{} : Bool}
      from_chk(j, y, 1n+d, and_r(ok_at(d), chk(j, 1n+d), h), MNat.lt_of_succ_lt_succ(y, j, hx))

def is_at_some(m: Maybe<&2, Nat>, +d: Nat, h: {is_at(m, d) == True{} : Bool}) -> {m == Some{d} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({None{} == Some{d} : Maybe<&2, Nat>}, no(h))
    case Some{+i}:
      %MNat.eq_of_is_eq(i, d, h) : {Some{i} == Some{_} : Maybe<&2, Nat>}
      {==}

def ok_digit(+d: Nat, hd: MNat.lt(d, 58n)) -> {ok_at(d) == True{} : Bool}:
  %MNat.add_zero(d) : {ok_at(_) == True{} : Bool}
  from_chk(58n, d, 0n, {==}, hd)

# Every digit below 58 maps to a character that index maps back to it.
def idx_at(+d: Nat, hd: MNat.lt(d, 58n)) -> {B58.index(B58.alphabet(), B58.at(B58.alphabet(), d)) == Some{d} : Maybe<&2, Nat>}:
  is_at_some(B58.index(B58.alphabet(), B58.at(B58.alphabet(), d)), d, ok_digit(d, hd))

def text_digits(+ds: List<&2, Nat>, +ad: All(58n, ds)) -> {B58.digits(B58.text(ds)) == Some{ds} : Maybe<&2, List<&2, Nat>>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      (+hd, +at) = ad
      %Equal.sym(Maybe<&2, Nat>, B58.index(B58.alphabet(), B58.at(B58.alphabet(), d)), Some{d}, idx_at(d, hd)) :
        {B58.digits.cons(_, B58.digits(B58.text(t))) == Some{Con{d, t}} : Maybe<&2, List<&2, Nat>>}
      %Equal.sym(Maybe<&2, List<&2, Nat>>, B58.digits(B58.text(t)), Some{t}, text_digits(t, at)) :
        {B58.digits.cons(Some{d}, _) == Some{Con{d, t}} : Maybe<&2, List<&2, Nat>>}
      {==}

def DT(+s: String, +ds: List<&2, Nat>) -> Data:
  +Sigma<{B58.text(ds) == s : String}, _ => All(58n, ds)>

def cons_eq(+x: Nat, +u: List<&2, Nat>, +c: Char, +t: String, fa: {B58.at(B58.alphabet(), x) == c : Char}, gt: {B58.text(u) == t : String}) ->
  {B58.text(Con{x, u}) == SCon{c, t} : String}:
  %fa : {SCon{B58.at(B58.alphabet(), x), B58.text(u)} == SCon{_, t} : String}
  %gt : {SCon{B58.at(B58.alphabet(), x), B58.text(u)} == SCon{B58.at(B58.alphabet(), x), _} : String}
  {==}

def dt.build(+x: Nat, +u: List<&2, Nat>, +c: Char, +t: String, f: Found(B58.alphabet(), c, x), g: DT(t, u)) -> DT(SCon{c, t}, Con{x, u}):
  (+fa, +fl) = f
  (+gt, +ga) = g
  (cons_eq(x, u, c, t, fa, gt), (fl, ga))

def dt.step(dm: Maybe<&2, Nat>, rest: Maybe<&2, List<&2, Nat>>, +c: Char, +t: String, +ds: List<&2, Nat>,
  ed: {B58.index(B58.alphabet(), c) == dm : Maybe<&2, Nat>}, er: {B58.digits(t) == rest : Maybe<&2, List<&2, Nat>>},
  e: {B58.digits.cons(dm, rest) == Some{ds} : Maybe<&2, List<&2, Nat>>},
  ih: @u:List<&2, Nat> -> {B58.digits(t) == Some{u} : Maybe<&2, List<&2, Nat>>} -> DT(t, u)) -> DT(SCon{c, t}, ds):
  match dm rest:
    case Some{+x} Some{+u}:
      eds = some_inj(List<&2, Nat>, Nil{}, Con{x, u}, ds, e)
      %eds : DT(SCon{c, t}, _)
      dt.build(x, u, c, t, idx(B58.alphabet(), c, x, ed), ih(u, er))
    case Some{+x} None{}:
      Empty.absurd(DT(SCon{c, t}, ds), none_some(List<&2, Nat>, ds, e))
    case None{} _:
      Empty.absurd(DT(SCon{c, t}, ds), none_some(List<&2, Nat>, ds, e))

# Text that digits accepts is the text of the digits it returns, all below 58.
def digits_text(+s: String, +ds: List<&2, Nat>, e: {B58.digits(s) == Some{ds} : Maybe<&2, List<&2, Nat>>}) -> DT(s, ds):
  match s:
    case SNil{}:
      eds = some_inj(List<&2, Nat>, Nil{}, Nil{}, ds, e)
      %eds : DT(SNil{}, _)
      ({==}, Unit{})
    case SCon{+c, +t}:
      dt.step(B58.index(B58.alphabet(), c), B58.digits(t), c, t, ds, {==}, {==}, e, u => eu => digits_text(t, u, eu))

def chars_octets(+s: String) -> {B58.chars(B58.octets(s)) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      %Lemmas.u32_from_to_nat(c) : {SCon{Chr{U32.from_nat(U32.to_nat(c))}, B58.chars(B58.octets(t))} == SCon{Chr{_}, t} : String}
      %chars_octets(t) : {SCon{Chr{U32.from_nat(U32.to_nat(c))}, B58.chars(B58.octets(t))} == SCon{Chr{U32.from_nat(U32.to_nat(c))}, _} : String}
      {==}

def octets_all(+s: String, ok: Laws.Octets(s)) -> All(256n, B58.octets(s)):
  match s:
    case SNil{}:
      Unit{}
    case SCon{Chr{+c}, +t}:
      (hc, ht) = ok
      (Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), U32.to_nat(256)), U32.is_lt(c, 256), True{},
        Equal.sym(Bool, U32.is_lt(c, 256), Nat.is_lt(U32.to_nat(c), U32.to_nat(256)), Lemmas.u32_is_lt_nat(c, 256)), hc),
        octets_all(t, ht))

def octets_chars(+xs: List<&2, Nat>, +ax: All(256n, xs)) -> {B58.octets(B58.chars(xs)) == xs : List<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      (+hx, +at) = ax
      hb = MNat.lt_trans(x, U32.to_nat(256), Lemmas.pow2(32n), hx, Lemmas.u32_to_nat_lt(256))
      %Lemmas.u32_to_from_nat(x, hb) : {Con{U32.to_nat(U32.from_nat(x)), B58.octets(B58.chars(t))} == Con{_, t} : List<&2, Nat>}
      %octets_chars(t, at) : {Con{U32.to_nat(U32.from_nat(x)), B58.octets(B58.chars(t))} == Con{U32.to_nat(U32.from_nat(x)), _} : List<&2, Nat>}
      {==}

def Laws.roundtrip(s, ok):
  +o = B58.octets(s)
  +r1 = B58.rebase(o, 58n, 256n)
  %Equal.sym(Maybe<&2, List<&2, Nat>>, B58.digits(B58.text(r1)), Some{r1}, text_digits(r1, rebase_all(o, 56n, 254n))) :
    {B58.decode.of(_) == Some{s} : Maybe<&2, String>}
  %Equal.sym(List<&2, Nat>, B58.rebase(r1, 256n, 58n), o, rt(o, 56n, 254n, octets_all(s, ok))) :
    {Some{B58.chars(_)} == Some{s} : Maybe<&2, String>}
  %Equal.sym(String, B58.chars(o), s, chars_octets(s)) : {Some{_} == Some{s} : Maybe<&2, String>}
  {==}

def can.some(+ds: List<&2, Nat>, +s: String, +o: String, dt: DT(s, ds),
  h: {Some{B58.chars(B58.rebase(ds, 256n, 58n))} == Some{o} : Maybe<&2, String>}) -> {B58.encode(o) == s : String}:
  (+tx, +ad) = dt
  +r = B58.rebase(ds, 256n, 58n)
  eo = some_inj(String, "", B58.chars(r), o, h)
  %eo : {B58.encode(_) == s : String}
  %Equal.sym(List<&2, Nat>, B58.octets(B58.chars(r)), r, octets_chars(r, rebase_all(ds, 254n, 56n))) :
    {B58.text(B58.rebase(_, 58n, 256n)) == s : String}
  %Equal.sym(List<&2, Nat>, B58.rebase(r, 58n, 256n), ds, rt(ds, 254n, 56n, ad)) : {B58.text(_) == s : String}
  tx

def can.case(m: Maybe<&2, List<&2, Nat>>, +s: String, +o: String, em: {B58.digits(s) == m : Maybe<&2, List<&2, Nat>>},
  h: {B58.decode.of(m) == Some{o} : Maybe<&2, String>}) -> {B58.encode(o) == s : String}:
  match m:
    case None{}:
      Empty.absurd({B58.encode(o) == s : String}, none_some(String, o, h))
    case Some{+ds}:
      can.some(ds, s, o, digits_text(s, ds, em), h)

def Laws.canonical(s, o, h):
  can.case(B58.digits(s), s, o, {==}, h)
