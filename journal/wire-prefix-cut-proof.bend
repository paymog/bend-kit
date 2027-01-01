import Base
import ./pure.bend as J
import ./cursor-proof.bend as C
import ./wire-model.bend as W
import ./wire-proof.bend as Wire
import ./wire-prefix-model.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/list.bend as ListProof
import bend-mathlib@0.8.0.0/bool.bend as BoolProof

def width(+p: P.Octets()) -> {W.len(P.raw_frame(p)) == P.width(p) : Nat}:
  {==}

def take_zero(+xs: P.Octets()) -> {W.take(xs, 0n) == Nil{} : P.Octets()}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def within(a: P.Octets(), +b: P.Octets(), +k: Nat, h: N.le(k, W.len(a))) ->
    {W.take(W.cat(a, b), k) == W.take(a, k) : P.Octets()}:
  match a k:
    case Nil{} 0n:
      take_zero(b)
    case Nil{} 1n+p:
      Empty.absurd({W.take(b, 1n+p) == Nil{} : P.Octets()}, BoolProof.false_ne_true(h))
    case Con{x, t} 0n:
      {==}
    case Con{+x, +t} 1n+ +p:
      Equal.cong(P.Octets(), P.Octets(), xs => Con{x, xs}, W.take(W.cat(t, b), p), W.take(t, p), within(t, b, p, h))

def across(a: P.Octets(), +b: P.Octets(), +k: Nat) ->
    {W.take(W.cat(a, b), Nat.add(W.len(a), k)) == W.cat(a, W.take(b, k)) : P.Octets()}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(P.Octets(), P.Octets(), xs => Con{x, xs}, W.take(W.cat(t, b), Nat.add(W.len(t), k)), W.cat(t, W.take(b, k)), across(t, b, k))

def take_across(+a: P.Octets(), +b: P.Octets(), +cut: Nat, h: N.le(W.len(a), cut)) ->
    {W.take(W.cat(a, b), cut) == W.cat(a, W.take(b, Nat.sub(cut, W.len(a)))) : P.Octets()}:
  %N.add_sub_of_le(W.len(a), cut, h) : {W.take(W.cat(a, b), _) == W.cat(a, W.take(b, Nat.sub(cut, W.len(a)))) : P.Octets()}
  across(a, b, Nat.sub(cut, W.len(a)))

def take_all(xs: P.Octets()) -> {W.take(xs, W.len(xs)) == xs : P.Octets()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      Equal.cong(P.Octets(), P.Octets(), r => Con{a, r}, W.take(t, W.len(t)), t, take_all(t))

def full_step(+p: P.Octets(), +rs: P.Records(), +k: Nat,
    ih: {P.expected(rs, k) == P.Prefix{rs, J.Clean{}, k} : P.Prefix}) ->
    {P.expected(Con{p, rs}, Nat.add(P.width(p), k)) == P.Prefix{Con{p, rs}, J.Clean{}, Nat.add(P.width(p), k)} : P.Prefix}:
  +w = P.width(p)
  +n = Nat.add(w, k)
  %Equal.sym(Bool, Nat.is_le(w, n), True{}, N.le_add_right(w, k)) :
    {P.choose(_, p, _ => P.expected(rs, Nat.sub(n, w))) == P.Prefix{Con{p, rs}, J.Clean{}, n} : P.Prefix}
  %Equal.sym(Nat, Nat.sub(n, w), k, N.add_sub_cancel_left(w, k)) :
    {P.add_record(p, P.expected(rs, _)) == P.Prefix{Con{p, rs}, J.Clean{}, n} : P.Prefix}
  %Equal.sym(P.Prefix, P.expected(rs, k), P.Prefix{rs, J.Clean{}, k}, ih) :
    {P.add_record(p, _) == P.Prefix{Con{p, rs}, J.Clean{}, n} : P.Prefix}
  {==}

def full(rs: P.Records()) -> {P.expected(rs, W.len(P.raw(rs))) == P.Prefix{rs, J.Clean{}, W.len(P.raw(rs))} : P.Prefix}:
  match rs:
    case Nil{}:
      {==}
    case Con{+p, +t}:
      %ListProof.length_append_sym(&2, U32, P.raw_frame(p), P.raw(t)) :
        {P.expected(Con{p, t}, _) == P.Prefix{Con{p, t}, J.Clean{}, _} : P.Prefix}
      full_step(p, t, W.len(P.raw(t)), full(t))

def count(+p: P.Prefix) -> Nat:
  List.length(&2, P.Octets(), P.records(p))

def add_count(+p: P.Octets(), r: P.Prefix) -> {count(P.add_record(p, r)) == 1n+count(r) : Nat}:
  P.Prefix{rs, tail, pos} = r
  {==}

def room(+n: Nat, +w: Nat, +cut: Nat, hf: N.le(w, cut), hw: N.le(12n, w), h: N.le(Nat.mul(n, 12n), Nat.sub(cut, w))) ->
    N.le(Nat.mul(1n+n, 12n), cut):
  %N.add_sub_of_le(w, cut, hf) : N.le(12n+Nat.mul(n, 12n), _)
  N.le_trans(Nat.add(12n, Nat.mul(n, 12n)), Nat.add(w, Nat.mul(n, 12n)), Nat.add(w, Nat.sub(cut, w)),
    N.add_le_add_right(12n, w, Nat.mul(n, 12n), hw), N.add_le_add_left(Nat.mul(n, 12n), Nat.sub(cut, w), w, h))

def choose_room(whole: Bool, +p: P.Octets(), +next: P.Prefix, +cut: Nat, eq: {Nat.is_le(P.width(p), cut) == whole : Bool},
    h: N.le(Nat.mul(count(next), 12n), Nat.sub(cut, P.width(p)))) ->
    N.le(Nat.mul(count(P.choose(whole, p, _ => next)), 12n), cut):
  match whole:
    case False{}:
      N.zero_le(cut)
    case True{}:
      %Equal.sym(Nat, count(P.add_record(p, next)), 1n+count(next), add_count(p, next)) : N.le(Nat.mul(_, 12n), cut)
      room(count(next), P.width(p), cut, eq, N.le_add_right(12n, W.len(p)), h)

def coverage(rs: P.Records(), +cut: Nat) -> N.le(Nat.mul(count(P.expected(rs, cut)), 12n), cut):
  match rs cut:
    case Nil{} k:
      N.zero_le(k)
    case Con{p, more} 0n:
      {==}
    case Con{+p, +more} 1n+ +k:
      +bound : Nat = 1n+k
      +next = Nat.sub(bound, P.width(p))
      choose_room(Nat.is_le(P.width(p), bound), p, P.expected(more, next), bound, {==}, coverage(more, next))

def fuel_of_div(+m: Nat, +n: Nat, +f: Nat, e: {Nat.add(Nat.div(n, 12n), 1n) == f : Nat},
    h: N.le(Nat.mul(m, 12n), n)) -> N.le(m, f):
  +d = Nat.div(n, 12n)
  %e : N.le(m, _)
  N.le_trans(m, d, Nat.add(d, 1n), (%Equal.sym(Bool, Nat.is_le(m, d), Nat.is_le(Nat.mul(m, 12n), n), N.le_div_iff_mul_le(m, n, 11n)) : {_ == True{} : Bool}; h), N.le_add_right(d, 1n))

def successor_room(+a: Nat, +n: Nat, +limit: Nat, h: N.le(a, n), hn: N.lt(Nat.add(n, 3n), limit)) ->
    N.lt(Nat.add(a, U32.to_nat(1)), limit):
  N.lt_of_le_of_lt(Nat.add(a, U32.to_nat(1)), Nat.add(n, 3n), limit,
    N.le_trans(Nat.add(a, U32.to_nat(1)), Nat.add(n, U32.to_nat(1)), Nat.add(n, 3n),
      N.add_le_add_right(a, n, U32.to_nat(1), h), N.add_le_add_left(U32.to_nat(1), 3n, n, {==})), hn)

def quotient_le(+len: U32) -> N.le(U32.to_nat(U32.div(len, 12)), U32.to_nat(len)):
  +n = U32.to_nat(len)
  +a = U32.to_nat(U32.div(len, 12))
  %Equal.sym(Nat, a, Nat.div(n, 12n), L.u32_div_nat(len, 12, {==})) : N.le(_, n)
  N.div_le_self(n, 12n)

def fuel(+len: U32, +m: Nat, +limit: Nat, hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n)),
    h: N.le(Nat.mul(m, 12n), U32.to_nat(len))) -> N.le(m, J.fuel(len)):
  +n = U32.to_nat(len)
  +q = U32.div(len, 12)
  +a = U32.to_nat(q)
  +d = Nat.div(n, 12n)
  +f = J.fuel(len)
  +ok = successor_room(a, n, limit, quotient_le(len), hn)
  fuel_of_div(m, n, f,
    Equal.trans(Nat, Nat.add(d, 1n), Nat.add(a, U32.to_nat(1)), f,
      Equal.cong(Nat, Nat, x => Nat.add(x, 1n), d, a, Equal.sym(Nat, a, d, L.u32_div_nat(len, 12, {==}))),
      Equal.sym(Nat, f, Nat.add(a, U32.to_nat(1)), L.u32_add_nat(q, 1, N.lt_of_lt_of_le(Nat.add(a, U32.to_nat(1)), limit, L.pow2(32n), ok, hu)))),
    h)
