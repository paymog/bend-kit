import Base
import ./wire-model.bend as W
import ./wire-proof.bend as P
import ../bytes/copy-model.bend as Copy
import bend-mathlib@0.8.0.0/list.bend as M
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def body(n: Nat, +xs: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      W.drop(xs, 12n)
    case 1n+p:
      +k = U32.to_nat(W.field(xs))
      +buf = W.drop(xs, 12n)
      W.cat(W.take(buf, k), W.lift(p, W.drop(buf, k)))

def lift_body(n: Nat, +xs: List<&2, U32>) -> {W.lift(n, xs) == W.cat(W.header(xs), body(n, xs)) : List<&2, U32>}:
  match n xs:
    case 0n Nil{}:
      {==}
    case 0n Con{a, t}:
      {==}
    case 1n Nil{}:
      {==}
    case 2n+p Nil{}:
      {==}
    case 1n+p Con{a, t}:
      {==}

def drop_nil(n: Nat) -> {W.drop(Nil{}, n) == Nil{} : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def drop_add(a: Nat, +b: Nat, +xs: List<&2, U32>) -> {W.drop(W.drop(xs, a), b) == W.drop(xs, Nat.add(a, b)) : List<&2, U32>}:
  match a xs:
    case 0n Nil{}:
      {==}
    case 0n Con{c, t}:
      {==}
    case 1n+p Nil{}:
      drop_nil(b)
    case 1n+p Con{c, t}:
      drop_add(p, b, t)

def drop_length(n: Nat, +xs: List<&2, U32>) -> {W.len(W.drop(xs, n)) == Nat.sub(W.len(xs), n) : Nat}:
  match n xs:
    case 0n Nil{}:
      {==}
    case 0n Con{a, t}:
      {==}
    case 1n+p Nil{}:
      {==}
    case 1n+p Con{a, t}:
      drop_length(p, t)

def take_length(n: Nat, +xs: List<&2, U32>, h: N.le(n, W.len(xs))) -> {W.len(W.take(xs, n)) == n : Nat}:
  match n xs:
    case 0n Nil{}:
      {==}
    case 0n Con{a, t}:
      {==}
    case 1n+p Nil{}:
      Empty.absurd({W.len(W.take(Nil{}, 1n+p)) == 1n+p : Nat}, B.false_ne_true(h))
    case 1n+ +p Con{a, +t}:
      Equal.cong(Nat, Nat, x => 1n+x, W.len(W.take(t, p)), p, take_length(p, t, h))

def full_body(+xs: List<&2, U32>, +k: Nat, h: N.le(Nat.add(12n, k), W.len(xs))) -> N.le(k, W.len(W.drop(xs, 12n))):
  %Equal.sym(Nat, W.len(W.drop(xs, 12n)), Nat.sub(W.len(xs), 12n), drop_length(12n, xs)) : N.le(k, _)
  Copy.le_sub_of_add_le(12n, k, W.len(xs), h)

def full_header(+xs: List<&2, U32>, +k: Nat, h: N.le(Nat.add(12n, k), W.len(xs))) -> N.le(12n, W.len(xs)):
  N.le_trans(12n, Nat.add(12n, k), W.len(xs), N.le_add_right(12n, k), h)

def lifted_payload(n: Nat, +xs: List<&2, U32>, +h: N.le(Nat.add(12n, U32.to_nat(W.field(xs))), W.len(xs))) ->
    {W.take(W.drop(W.lift(n, xs), 12n), U32.to_nat(W.field(xs))) == W.take(W.drop(xs, 12n), U32.to_nat(W.field(xs))) : List<&2, U32>}:
  match n:
    case 0n:
      +k = U32.to_nat(W.field(xs))
      +s = W.drop(xs, 12n)
      %Equal.sym(List<&2, U32>, W.lift(0n, xs), W.cat(W.header(xs), s), lift_body(0n, xs)) : {W.take(W.drop(_, 12n), k) == W.take(s, k) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, W.drop(W.cat(W.header(xs), s), 12n), s, P.body_after_header(xs, s, full_header(xs, k, h))) : {W.take(_, k) == W.take(s, k) : List<&2, U32>}
      {==}
    case 1n+ +p:
      +n1 : Nat = 1n+p
      +k = U32.to_nat(W.field(xs))
      +s = W.drop(xs, 12n)
      +a = W.take(s, k)
      +b = W.lift(p, W.drop(s, k))
      +c = body(n1, xs)
      %Equal.sym(List<&2, U32>, W.lift(n1, xs), W.cat(W.header(xs), c), lift_body(n1, xs)) : {W.take(W.drop(_, 12n), k) == a : List<&2, U32>}
      %Equal.sym(List<&2, U32>, W.drop(W.cat(W.header(xs), c), 12n), c, P.body_after_header(xs, c, full_header(xs, k, h))) : {W.take(_, k) == a : List<&2, U32>}
      %take_length(k, s, full_body(xs, k, h)) : {W.take(c, _) == a : List<&2, U32>}
      M.take_left(&2, U32, a, b)

def after(n: Nat, +xs: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      W.drop(xs, Nat.add(12n, U32.to_nat(W.field(xs))))
    case 1n+p:
      W.lift(p, W.drop(xs, Nat.add(12n, U32.to_nat(W.field(xs)))))

def lifted_skip(n: Nat, +xs: List<&2, U32>, +h: N.le(Nat.add(12n, U32.to_nat(W.field(xs))), W.len(xs))) ->
    {W.drop(W.lift(n, xs), Nat.add(12n, U32.to_nat(W.field(xs)))) == after(n, xs) : List<&2, U32>}:
  match n:
    case 0n:
      +k = U32.to_nat(W.field(xs))
      +s = W.drop(xs, 12n)
      +l = W.cat(W.header(xs), s)
      %Equal.sym(List<&2, U32>, W.lift(0n, xs), l, lift_body(0n, xs)) : {W.drop(_, Nat.add(12n, k)) == after(0n, xs) : List<&2, U32>}
      %drop_add(12n, k, l) : {_ == after(0n, xs) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, W.drop(l, 12n), s, P.body_after_header(xs, s, full_header(xs, k, h))) : {W.drop(_, k) == after(0n, xs) : List<&2, U32>}
      drop_add(12n, k, xs)
    case 1n+ +p:
      +n1 : Nat = 1n+p
      +k = U32.to_nat(W.field(xs))
      +s = W.drop(xs, 12n)
      +a = W.take(s, k)
      +b = W.lift(p, W.drop(s, k))
      +c = body(n1, xs)
      +l = W.cat(W.header(xs), c)
      %Equal.sym(List<&2, U32>, W.lift(n1, xs), l, lift_body(n1, xs)) : {W.drop(_, Nat.add(12n, k)) == after(n1, xs) : List<&2, U32>}
      %drop_add(12n, k, l) : {_ == after(n1, xs) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, W.drop(l, 12n), c, P.body_after_header(xs, c, full_header(xs, k, h))) : {W.drop(_, k) == after(n1, xs) : List<&2, U32>}
      %take_length(k, s, full_body(xs, k, h)) : {W.drop(c, _) == after(n1, xs) : List<&2, U32>}
      %drop_add(12n, k, xs) : {W.drop(c, W.len(a)) == W.lift(p, _) : List<&2, U32>}
      M.drop_left(&2, U32, a, b)
