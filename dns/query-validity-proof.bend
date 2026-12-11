import Base
import ./pure.bend as D
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as P

def WirePrefix(xs: List<&2, String>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{l, t}: Nat.add(1n+String.length(l), WirePrefix(t))

def Labels(+name: String) -> List<&2, String>:
  String.split(D.strip_dot(name), '.')

def Valid(+name: String) -> Bool:
  +xs = Labels(name)
  Bool.and(D.labels.ok(xs), Nat.is_le(WirePrefix(xs), 254n))

def Made(m: Maybe<&1, Bytes.Bytes>) -> Bool:
  match m:
    case None{}: False{}
    case Some{b}: True{}

def result(+id: U32, +xs: List<&2, String>, a: Bool) -> {Made(D.query.if(id, xs, a)) == a : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def reassoc(+n: Nat, +width: Nat, +tail: Nat) -> {Nat.add(n, Nat.add(1n+width, tail)) == Nat.add(Nat.add(1n+n, width), tail) : Nat}:
  Equal.trans(Nat, Nat.add(n, Nat.add(1n+width, tail)), Nat.add(Nat.add(n, 1n+width), tail), Nat.add(Nat.add(1n+n, width), tail),
    Equal.sym(Nat, Nat.add(Nat.add(n, 1n+width), tail), Nat.add(n, Nat.add(1n+width, tail)), N.add_assoc(n, 1n+width, tail)),
    Equal.cong(Nat, Nat, k => Nat.add(k, tail), Nat.add(n, 1n+width), Nat.add(1n+n, width), N.add_succ(n, width)))

def prefix.fits(+n: Nat, +tail: Nat, +lim: Nat, h: N.lt(Nat.add(n, tail), lim)) -> N.lt(n, lim):
  N.lt_of_le_of_lt(n, Nat.add(n, tail), lim, N.le_add_right(n, tail), h)

def suffix.fits(+n: Nat, +tail: Nat, +lim: Nat, h: N.lt(Nat.add(n, tail), lim)) -> N.lt(tail, lim):
  N.lt_of_le_of_lt(tail, Nat.add(n, tail), lim, P.le_add_left(tail, n), h)

def step.add(+a: U32, +w: Nat, +lim: Nat, +cap: N.le(lim, L.pow2(32n)), +h: N.lt(Nat.add(U32.to_nat(a), w), lim)) ->
  {U32.to_nat(U32.add(a, U32.from_nat(w))) == Nat.add(U32.to_nat(a), w) : Nat}:
  +v = U32.to_nat(a)
  +e = L.u32_to_from_nat(w, N.lt_of_lt_of_le(w, lim, L.pow2(32n), suffix.fits(v, w, lim, h), cap))
  %e : {U32.to_nat(U32.add(a, U32.from_nat(w))) == Nat.add(v, _) : Nat}
  L.u32_add_nat(a, U32.from_nat(w),
    (%Equal.sym(Nat, U32.to_nat(U32.from_nat(w)), w, e) : N.lt(Nat.add(v, _), L.pow2(32n));
      N.lt_of_lt_of_le(Nat.add(v, w), lim, L.pow2(32n), h, cap)))

def step(+n: U32, +w: Nat, +lim: Nat, +cap: N.le(lim, L.pow2(32n)), h: N.lt(Nat.add(1n+U32.to_nat(n), w), lim)) ->
  {U32.to_nat(U32.add(U32.add(n, 1), U32.from_nat(w))) == Nat.add(1n+U32.to_nat(n), w) : Nat}:
  +v = 1n+U32.to_nat(n)
  +e = P.add_one_nat(n, N.lt_of_lt_of_le(v, lim, L.pow2(32n), prefix.fits(v, w, lim, h), cap))
  %e : {U32.to_nat(U32.add(U32.add(n, 1), U32.from_nat(w))) == Nat.add(_, w) : Nat}
  step.add(U32.add(n, 1), w, lim, cap, (%Equal.sym(Nat, U32.to_nat(U32.add(n, 1)), v, e) : N.lt(Nat.add(_, w), lim); h))

def size(+xs: List<&2, String>, +n: U32, +lim: Nat, +cap: N.le(lim, L.pow2(32n)), h: N.lt(Nat.add(U32.to_nat(n), WirePrefix(xs)), lim)) ->
  {U32.to_nat(D.labels.len(xs, n)) == Nat.add(U32.to_nat(n), WirePrefix(xs)) : Nat}:
  match xs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), N.add_zero(U32.to_nat(n)))
    case Con{+label, +tail}:
      +v = U32.to_nat(n)
      +w = String.length(label)
      +z = WirePrefix(tail)
      +total = reassoc(v, w, z)
      +p = Nat.add(1n+v, w)
      +hp : N.lt(Nat.add(p, z), lim) = (%total : N.lt(_, lim); h)
      +next = U32.add(U32.add(n, 1), U32.from_nat(w))
      +e = step(n, w, lim, cap, prefix.fits(p, z, lim, hp))
      %total : {U32.to_nat(D.labels.len(tail,next)) == _ : Nat}
      %e : {U32.to_nat(D.labels.len(tail,next)) == Nat.add(_, z) : Nat}
      size(tail, next, lim, cap, (%Equal.sym(Nat, U32.to_nat(next), p, e) : N.lt(Nat.add(_, z), lim); hp))

def le.size(+flag: Bool, +len: U32, +n: Nat, e: {U32.to_nat(len) == n : Nat}) ->
  {Bool.and(flag, U32.is_le(len, 254)) == Bool.and(flag, Nat.is_le(n, 254n)) : Bool}:
  %Equal.sym(Bool, U32.is_le(len, 254), Nat.is_le(U32.to_nat(len), 254n), L.u32_is_le_nat(len, 254)) : {Bool.and(flag, _) == Bool.and(flag, Nat.is_le(n, 254n)) : Bool}
  Equal.cong(Nat, Bool, x => Bool.and(flag, Nat.is_le(x, 254n)), U32.to_nat(len), n, e)

def accepted(+id: U32, +name: String, +lim: Nat, cap: N.le(lim, L.pow2(32n)), h: N.lt(WirePrefix(Labels(name)), lim)) ->
  {Made(D.query(id, name)) == Valid(name) : Bool}:
  +xs = Labels(name)
  +len = D.labels.len(xs, 0)
  +flag = D.labels.ok(xs)
  +e = size(xs, 0, lim, cap, h)
  Equal.trans(Bool, Made(D.query(id,name)), Bool.and(flag, U32.is_le(len, 254)), Valid(name), result(id, xs, Bool.and(flag, U32.is_le(len, 254))),
    le.size(flag, len, WirePrefix(xs), e))

