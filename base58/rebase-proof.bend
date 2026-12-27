import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ./base58.bend as B58
import ./model.bend as M
import ./model-proof.bend as MP
import ./tables-proof.bend as T

def le_eq(+a: Nat, +b: Nat, e: {a == b : Nat}) -> MNat.le(a, b):
  %e : MNat.le(a, _)
  MNat.le_refl(a)

def lt_to(+d: Nat, +a: Nat, +b: Nat, e: {a == b : Nat}, h: MNat.lt(d, a)) -> MNat.lt(d, b):
  %e : MNat.lt(d, _)
  h

def div_lt(+d: Nat, +b: Nat, +p: Nat, h: MNat.lt(d, Nat.mul(2n+b, p))) -> MNat.lt(Nat.div(d, 2n+b), p):
  MNat.lt_of_mul_lt_mul_left(2n+b, Nat.div(d, 2n+b), p,
    MNat.lt_of_le_of_lt(Nat.mul(2n+b, Nat.div(d, 2n+b)), d, Nat.mul(2n+b, p),
      MNat.le_trans(Nat.mul(2n+b, Nat.div(d, 2n+b)), Nat.mul(Nat.div(d, 2n+b), 2n+b), d,
        le_eq(Nat.mul(2n+b, Nat.div(d, 2n+b)), Nat.mul(Nat.div(d, 2n+b), 2n+b), MNat.mul_comm(2n+b, Nat.div(d, 2n+b))),
        MNat.div_mul_le_self(d, 2n+b)), h))

def lt_one(d: Nat, h: MNat.lt(d, 1n)) -> {0n == d : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      Empty.absurd({0n == 1n+p : Nat}, T.not_lt_zero(p, h))

def low_val(k: Nat, +d: Nat, +b: Nat, +rest: List<&2, Nat>, h: MNat.lt(d, Nat.pow(2n+b, k))) ->
  {M.val(2n+b, B58.low(k, d, 2n+b, rest)) == Nat.add(d, Nat.mul(Nat.pow(2n+b, k), M.val(2n+b, rest))) : Nat}:
  match k:
    case 0n:
      %lt_one(d, h) : {M.val(2n+b, rest) == Nat.add(_, Nat.mul(1n, M.val(2n+b, rest))) : Nat}
      Equal.sym(Nat, Nat.mul(1n, M.val(2n+b, rest)), M.val(2n+b, rest), MNat.one_mul(M.val(2n+b, rest)))
    case 1n+ +q:
      +v = M.val(2n+b, rest)
      +P = Nat.pow(2n+b, q)
      %Equal.sym(Nat, M.val(2n+b, B58.low(q, Nat.div(d, 2n+b), 2n+b, rest)), Nat.add(Nat.div(d, 2n+b), Nat.mul(P, v)),
        low_val(q, Nat.div(d, 2n+b), b, rest, div_lt(d, b, P, h))) :
        {Nat.add(Nat.mod(d, 2n+b), Nat.mul(2n+b, _)) == Nat.add(d, Nat.mul(Nat.mul(2n+b, P), v)) : Nat}
      %MNat.mul_add_sym(2n+b, Nat.div(d, 2n+b), Nat.mul(P, v)) :
        {Nat.add(Nat.mod(d, 2n+b), _) == Nat.add(d, Nat.mul(Nat.mul(2n+b, P), v)) : Nat}
      %MNat.add_assoc(Nat.mod(d, 2n+b), Nat.mul(2n+b, Nat.div(d, 2n+b)), Nat.mul(2n+b, Nat.mul(P, v))) :
        {_ == Nat.add(d, Nat.mul(Nat.mul(2n+b, P), v)) : Nat}
      %MNat.mod_add_div_sym(d, 2n+b) : {Nat.add(_, Nat.mul(2n+b, Nat.mul(P, v))) == Nat.add(d, Nat.mul(Nat.mul(2n+b, P), v)) : Nat}
      %MNat.mul_assoc(2n+b, P, v) : {Nat.add(d, _) == Nat.add(d, Nat.mul(Nat.mul(2n+b, P), v)) : Nat}
      {==}

def low_all(k: Nat, +d: Nat, +b: Nat, +rest: List<&2, Nat>, h: MP.All(2n+b, rest)) -> MP.All(2n+b, B58.low(k, d, 2n+b, rest)):
  match k:
    case 0n:
      h
    case 1n+ +q:
      (MNat.mod_lt(d, 1n+b), low_all(q, Nat.div(d, 2n+b), b, rest, h))

def expand_val(ds: List<&2, Nat>, +k: Nat, +b: Nat, +big: Nat, +e: {big == Nat.pow(2n+b, k) : Nat}, h: MP.All(big, ds)) ->
  {M.val(2n+b, B58.expand(ds, k, 2n+b)) == M.val(big, ds) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      (hd, ht) = h
      +r = B58.expand(t, k, 2n+b)
      +ih = expand_val(t, k, b, big, e, ht)
      %Equal.sym(Nat, M.val(2n+b, B58.low(k, d, 2n+b, r)), Nat.add(d, Nat.mul(Nat.pow(2n+b, k), M.val(2n+b, r))),
        low_val(k, d, b, r, lt_to(d, big, Nat.pow(2n+b, k), e, hd))) : {_ == Nat.add(d, Nat.mul(big, M.val(big, t))) : Nat}
      %e : {Nat.add(d, Nat.mul(_, M.val(2n+b, r))) == Nat.add(d, Nat.mul(big, M.val(big, t))) : Nat}
      %ih : {Nat.add(d, Nat.mul(big, M.val(2n+b, r))) == Nat.add(d, Nat.mul(big, _)) : Nat}
      {==}

def expand_all(ds: List<&2, Nat>, +k: Nat, +b: Nat) -> MP.All(2n+b, B58.expand(ds, k, 2n+b)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +t}:
      low_all(k, d, b, B58.expand(t, k, 2n+b), expand_all(t, k, b))

def carry(+v: Nat, +p: Nat, +g: Nat, +m: Nat, +x: Nat) ->
  {Nat.add(Nat.mul(v, Nat.mul(p, m)), Nat.add(Nat.mul(g, m), x)) == Nat.add(Nat.mul(Nat.add(Nat.mul(v, p), g), m), x) : Nat}:
  %MNat.add_mul_sym(Nat.mul(v, p), g, m) : {Nat.add(Nat.mul(v, Nat.mul(p, m)), Nat.add(Nat.mul(g, m), x)) == Nat.add(_, x) : Nat}
  %MNat.mul_assoc_sym(v, p, m) : {Nat.add(Nat.mul(v, Nat.mul(p, m)), Nat.add(Nat.mul(g, m), x)) == Nat.add(Nat.add(_, Nat.mul(g, m)), x) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(v, Nat.mul(p, m)), Nat.mul(g, m)), x), Nat.add(Nat.mul(v, Nat.mul(p, m)), Nat.add(Nat.mul(g, m), x)),
    MNat.add_assoc(Nat.mul(v, Nat.mul(p, m)), Nat.mul(g, m), x))

# gather reads the same value as one digit at a time.
def gather_val(xs: List<&2, Nat>, left: Nat, +j: Nat, +m: Nat, +big: Nat, +g: Nat, +p: Nat, +acc: List<&2, Nat>) ->
  {M.val(2n+big, B58.gather(xs, left, j, m, 2n+big, g, p, acc)) == MP.vbe(m, xs, Nat.add(Nat.mul(M.val(2n+big, acc), p), g)) : Nat}:
  match xs left:
    case Nil{} _:
      MP.mul_add_val(acc, big, p, g)
    case Con{+x, +t} 0n:
      %MP.mul_add_val(acc, big, p, g) :
        {M.val(2n+big, B58.gather(t, j, j, m, 2n+big, x, m, B58.mul_add(acc, 2n+big, p, g))) == MP.vbe(m, t, Nat.add(Nat.mul(_, m), x)) : Nat}
      gather_val(t, j, j, m, big, x, m, B58.mul_add(acc, 2n+big, p, g))
    case Con{+x, +t} 1n+ +r:
      %carry(M.val(2n+big, acc), p, g, m, x) :
        {M.val(2n+big, B58.gather(t, r, j, m, 2n+big, Nat.add(Nat.mul(g, m), x), Nat.mul(p, m), acc)) == MP.vbe(m, t, _) : Nat}
      gather_val(t, r, j, m, big, Nat.add(Nat.mul(g, m), x), Nat.mul(p, m), acc)

def gather_all(xs: List<&2, Nat>, left: Nat, +j: Nat, +m: Nat, +big: Nat, +g: Nat, +p: Nat, +acc: List<&2, Nat>, h: MP.All(2n+big, acc)) ->
  MP.All(2n+big, B58.gather(xs, left, j, m, 2n+big, g, p, acc)):
  match xs left:
    case Nil{} _:
      MP.mul_add_all(acc, big, p, g)
    case Con{+x, +t} 0n:
      gather_all(t, j, j, m, big, x, m, B58.mul_add(acc, 2n+big, p, g), MP.mul_add_all(acc, big, p, g))
    case Con{+x, +t} 1n+ +r:
      gather_all(t, r, j, m, big, Nat.add(Nat.mul(g, m), x), Nat.mul(p, m), acc, h)

def limb_same(+ys: List<&2, Nat>, +b: Nat, +k: Nat, +big: Nat, +m: Nat, +j: Nat, +e: {2n+big == Nat.pow(2n+b, k) : Nat}) ->
  {B58.trim(B58.expand(B58.gather(ys, 1n+j, j, m, 2n+big, 0n, 1n, Nil{}), k, 2n+b)) == B58.trim(M.convert(ys, 2n+b, m, Nil{})) : List<&2, Nat>}:
  +g = B58.gather(ys, 1n+j, j, m, 2n+big, 0n, 1n, Nil{})
  +l = B58.expand(g, k, 2n+b)
  +c = M.convert(ys, 2n+b, m, Nil{})
  MP.uniq(B58.trim(l), B58.trim(c), b,
      MP.trim_all(l, 2n+b, expand_all(g, k, b)), MP.trim_all(c, 2n+b, MP.convert_all(ys, b, m, Nil{}, Unit{})),
      MP.trim_norm(l), MP.trim_norm(c),
      Equal.trans(Nat, M.val(2n+b, B58.trim(l)), M.val(2n+b, l), M.val(2n+b, B58.trim(c)), MP.trim_val(l, b),
        Equal.trans(Nat, M.val(2n+b, l), M.val(2n+big, g), M.val(2n+b, B58.trim(c)),
          expand_val(g, k, b, 2n+big, e, gather_all(ys, 1n+j, j, m, big, 0n, 1n, Nil{}, Unit{})),
          Equal.trans(Nat, M.val(2n+big, g), MP.vbe(m, ys, 0n), M.val(2n+b, B58.trim(c)), gather_val(ys, 1n+j, j, m, big, 0n, 1n, Nil{}),
            Equal.sym(Nat, M.val(2n+b, B58.trim(c)), MP.vbe(m, ys, 0n), MP.conv_val(ys, b, m))))))

def sub_zero(q: Nat) -> {Nat.sub(q, 0n) == q : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+r:
      {==}

def sub_two(p: Nat, h: MNat.le(2n, p)) -> {2n+Nat.sub(p, 2n) == p : Nat}:
  match p:
    case 0n:
      Empty.absurd({2n == 0n : Nat}, MP.no(h))
    case 1n:
      Empty.absurd({2n == 1n : Nat}, MP.no(h))
    case 2n+ +q:
      Equal.cong(Nat, Nat, x => 2n+x, Nat.sub(q, 0n), q, sub_zero(q))

def two_le(+b: Nat, +k: Nat) -> MNat.le(2n, Nat.pow(2n+b, 1n+k)):
  MNat.le_trans(2n, Nat.pow(2n+b, 1n), Nat.pow(2n+b, 1n+k),
    MNat.le_trans(2n, 2n+b, Nat.pow(2n+b, 1n), MNat.le_add_right(2n, b), le_eq(2n+b, Nat.pow(2n+b, 1n), MNat.pow_one_sym(2n+b))),
    MNat.pow_le_pow_right(1n+b, 1n, 1n+k, MNat.le_add_right(1n, k)))

# Both conversions give digits below b, with no zero on top and the same value, so they are the same digits.
def rebase_same(xs: List<&2, Nat>, +b: Nat, +k: Nat, +m: Nat, +j: Nat) ->
  {B58.rebase(xs, 2n+b, k, m, j) == M.rebase(xs, 2n+b, m) : List<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case Con{0n, +t}:
      Equal.cong(List<&2, Nat>, List<&2, Nat>, r => Con{0n, r}, B58.rebase(t, 2n+b, k, m, j), M.rebase(t, 2n+b, m), rebase_same(t, b, k, m, j))
    case Con{1n+ +p, +t}:
      +P = Nat.pow(2n+b, 1n+k)
      +e = sub_two(P, two_le(b, k))
      +ys : List<&2, Nat> = Con{1n+p, t}
      %e : {List.reverse(&2, Nat, B58.trim(B58.expand(B58.gather(ys, 1n+j, j, m, _, 0n, 1n, Nil{}), 1n+k, 2n+b))) == M.rebase(ys, 2n+b, m) : List<&2, Nat>}
      Equal.cong(List<&2, Nat>, List<&2, Nat>, r => List.reverse(&2, Nat, r), B58.trim(B58.expand(B58.gather(ys, 1n+j, j, m, 2n+Nat.sub(P, 2n), 0n, 1n, Nil{}), 1n+k, 2n+b)),
        B58.trim(M.convert(ys, 2n+b, m, Nil{})), limb_same(ys, b, 1n+k, Nat.sub(P, 2n), m, j, e))
