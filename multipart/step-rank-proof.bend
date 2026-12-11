import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./drop-size-proof.bend as Size

def credit(s: Mp.Stage) -> Nat:
  match s:
    case Mp.After{}: 2n
    case Mp.Heads{}: 1n
    case Mp.Pre{}: 0n
    case Mp.Content{}: 0n
    case Mp.End{}: 0n

def rank(+s: Mp.Stage, +v: Bytes.View) -> Nat:
  Nat.add(credit(s), Bytes.count(v))

def cut_nat(+n: Nat, +k: Nat, +a: Nat, +b: Nat, fit: N.le(k, n), pay: N.lt(b, Nat.add(a, k))) ->
    N.lt(Nat.add(b, Nat.sub(n, k)), Nat.add(a, n)):
  +m = Nat.sub(n, k)
  +x = Nat.add(a, k)
  %N.add_sub_of_le(k, n, fit) : N.lt(Nat.add(b, m), Nat.add(a, _))
  %N.add_assoc(a, k, m) : N.lt(Nat.add(b, m), _)
  N.add_lt_add_right(b, x, m, pay)

def cut(+a: Mp.Stage, +b: Mp.Stage, +v: Bytes.View, +j: U32, +bound: Nat,
    valid: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    fit: N.le(U32.to_nat(j), Bytes.count(v)), pay: N.lt(credit(b), Nat.add(credit(a), U32.to_nat(j)))) ->
    N.lt(rank(b, Slice.drop(v, j)), rank(a, v)):
  %Equal.sym(Nat, Bytes.count(Slice.drop(v, j)), Nat.sub(Bytes.count(v), U32.to_nat(j)), Size.remaining(v, j, bound, valid, room, wide)) :
    N.lt(Nat.add(credit(b), _), rank(a, v))
  cut_nat(Bytes.count(v), U32.to_nat(j), credit(a), credit(b), fit, pay)

def smaller(+a: Mp.Stage, +b: Mp.Stage, +v: Bytes.View, +j: U32, pay: N.lt(credit(b), credit(a))) ->
    N.lt(rank(b, Slice.drop(v, j)), rank(a, v)):
  +n = Bytes.count(v)
  +m = Bytes.count(Slice.drop(v, j))
  +x = credit(a)
  +y = credit(b)
  N.lt_of_le_of_lt(Nat.add(y, m), Nat.add(y, n), Nat.add(x, n),
    N.add_le_add_left(m, n, y, Slice.size_le(v, j, 4294967295)), N.add_lt_add_right(y, x, n, pay))

def credit_limit(s: Mp.Stage) -> N.le(credit(s), 2n):
  match s:
    case Mp.Pre{}: {==}
    case Mp.After{}: {==}
    case Mp.Heads{}: {==}
    case Mp.Content{}: {==}
    case Mp.End{}: {==}

def enough(+s: Mp.Stage, +v: Bytes.View) -> N.lt(rank(s, v), Nat.add(Bytes.count(v), 8n)):
  +n = Bytes.count(v)
  %N.add_comm(8n, n) : N.lt(rank(s, v), _)
  N.lt_of_le_of_lt(rank(s, v), Nat.add(2n, n), Nat.add(8n, n),
    N.add_le_add_right(credit(s), 2n, n, credit_limit(s)), N.add_lt_add_right(2n, 8n, n, {==}))

type Outcome<-step: Mp.Step, -n: Nat, -bound: Nat> is Type:
  Failed{+err: String, eq: {step == Mp.Bad{err} : Mp.Step}}
  Paused{+stage: Mp.Stage, -pending: B.Bytes, -items: List<&1, Mp.Item>,
    eq: {step == Mp.Pause{stage, pending, items} : Mp.Step}}
  Advanced{+stage: Mp.Stage, +rest: Bytes.View, -items: List<&1, Mp.Item>, eq: {step == Mp.More{stage, Bytes.wire(rest), items} : Mp.Step},
    canonical: Bytes.Canonical(rest), fits: Bytes.room(Bytes.count(rest), bound), less: N.lt(rank(stage, rest), n)}
