import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./huff-rank-proof.bend as Rank

def At(~T: Data, xs: List<&2, T>, +i: Nat, +want: T) -> Type:
  match xs i:
    case Nil{} _: Empty
    case Con{x, _} 0n: {x == want : T}
    case Con{_, tail} 1n+p: At(~T, tail, p, want)

def count_before(es: List<&2, B.Encoding>, +i: Nat, +len: U32) -> Nat:
  match es i:
    case Nil{} _: 0n
    case Con{e, tail} 0n: 0n
    case Con{B.Encoding{s, l, c}, tail} 1n+p:
      +n = count_before(tail, p, len)
      Bool.pick(Nat, U32.is_eq(l, len), 1n+n, n)

def eq_self(+l: U32) -> {U32.is_eq(l, l) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(l, l), Nat.is_eq(U32.to_nat(l), U32.to_nat(l)), L.u32_is_eq_nat(l, l)) : {_ == True{} : Bool}
  N.is_eq_refl(U32.to_nat(l))

def lift(same: Bool, +v: U32, +xs: List<&2, Nat>, +k: Nat, +q: Nat, h: At(~Nat, xs, k, q)) ->
    At(~Nat, Rank.pick_value(same, v, xs), Bool.pick(Nat, same, 1n+k, k), q):
  match same:
    case False{}: h
    case True{}: h

def in_bucket(es: List<&2, B.Encoding>, +i: Nat, +sym: U32, +len: U32, +code: U32, at: At(~B.Encoding, es, i, B.Encoding{sym, len, code})) ->
    At(~Nat, Rank.values(es, len), count_before(es, i, len), U32.to_nat(code)):
  match es i:
    case Nil{} _:
      Empty.absurd(At(~Nat, Nil{}, 0n, U32.to_nat(code)), at)
    case Con{B.Encoding{+s, +l, +v}, +tail} 0n:
      %Equal.sym(B.Encoding, B.Encoding{s, l, v}, B.Encoding{sym, len, code}, at) :
        At(~Nat, Rank.values(Con{_, tail}, len), 0n, U32.to_nat(code))
      %Equal.sym(Bool, U32.is_eq(len, len), True{}, eq_self(len)) : At(~Nat, Rank.pick_value(_, code, Rank.values(tail, len)), 0n, U32.to_nat(code))
      {==}
    case Con{B.Encoding{s, +l, v}, +tail} 1n+ +p:
      lift(U32.is_eq(l, len), v, Rank.values(tail, len), count_before(tail, p, len), U32.to_nat(code), in_bucket(tail, p, sym, len, code, at))

type Indexed<-n: Nat, -first: Nat, -i: Nat, -v: Nat> is Data:
  AtRank{inside: N.lt(i, n), value: {v == Nat.add(first, i) : Nat}}

def bump(+n: Nat, +first: Nat, +i: Nat, +v: Nat, h: Indexed<n, 1n+first, i, v>) -> Indexed<1n+n, first, 1n+i, v>:
  AtRank{fits, e} = h
  AtRank{fits, (%Equal.sym(Nat, Nat.add(first, 1n+i), 1n+Nat.add(first, i), N.add_succ(first, i)) : {v == _ : Nat}; e)}

def indexed(+n: Nat, +first: Nat, +i: Nat, +v: Nat, h: At(~Nat, Rank.consecutive(n, first), i, v)) -> Indexed<n, first, i, v>:
  match n i:
    case 0n _:
      Empty.absurd(Indexed<0n, first, i, v>, h)
    case 1n+ +p 0n:
      AtRank{N.lt_of_le_of_lt(0n, p, 1n+p, N.zero_le(p), N.lt_succ_self(p)),
        Equal.trans(Nat, v, first, Nat.add(first, 0n), Equal.sym(Nat, first, v, h), Equal.sym(Nat, Nat.add(first, 0n), first, N.add_zero(first)))}
    case 1n+ +p 1n+ +q:
      bump(p, first, q, v, indexed(p, 1n+first, q, v, h))

def ranks(+es: List<&2, B.Encoding>, +i: Nat, +sym: U32, +len: U32, +code: U32, +n: Nat, +first: Nat,
    e: {Rank.values(es, len) == Rank.consecutive(n, first) : List<&2, Nat>}, at: At(~B.Encoding, es, i, B.Encoding{sym, len, code})) ->
    Indexed<n, first, count_before(es, i, len), U32.to_nat(code)>:
  +j = count_before(es, i, len)
  +c = U32.to_nat(code)
  filtered : At(~Nat, Rank.consecutive(n, first), j, c) = (%e : At(~Nat, _, j, c); in_bucket(es, i, sym, len, code, at))
  indexed(n, first, j, c, filtered)

def key_step(same: Bool, +i: Nat, +j: Nat, h: N.lt(i, j)) -> N.lt(Bool.pick(Nat, same, 1n+i, i), Bool.pick(Nat, same, 1n+j, j)):
  match same:
    case False{}: h
    case True{}: h

def earlier(es: List<&2, B.Encoding>, +i: Nat, +j: Nat, +sym: U32, +len: U32, +code: U32, ordered: N.lt(i, j),
    at: At(~B.Encoding, es, i, B.Encoding{sym, len, code})) -> N.lt(count_before(es, i, len), count_before(es, j, len)):
  match es i j:
    case Nil{} _ _:
      Empty.absurd(N.lt(0n, 0n), at)
    case Con{entry, tail} _ 0n:
      Empty.absurd(N.lt(count_before(Con{entry, tail}, i, len), 0n), N.lt_zero(i)(ordered))
    case Con{B.Encoding{+s, +l, +v}, +tail} 0n 1n+ +q:
      %Equal.sym(B.Encoding, B.Encoding{s, l, v}, B.Encoding{sym, len, code}, at) : N.lt(0n, count_before(Con{_, tail}, 1n+q, len))
      %Equal.sym(Bool, U32.is_eq(len, len), True{}, eq_self(len)) :
        N.lt(0n, Bool.pick(Nat, _, 1n+count_before(tail, q, len), count_before(tail, q, len)))
      N.lt_succ_of_le(0n, count_before(tail, q, len), N.zero_le(count_before(tail, q, len)))
    case Con{B.Encoding{s, +l, v}, +tail} 1n+ +p 1n+ +q:
      key_step(U32.is_eq(l, len), count_before(tail, p, len), count_before(tail, q, len), earlier(tail, p, q, sym, len, code, ordered, at))

def eq_copy(~T: Data, +a: T, +b: T, +h: {a == b : T}) -> {a == b : T} & {a == b : T}:
  (h, h)

def copy(~T: Data, xs: List<&2, T>, +i: Nat, +x: T, h: At(~T, xs, i, x)) -> At(~T, xs, i, x) & At(~T, xs, i, x):
  match xs i:
    case Nil{} _: Empty.absurd(Empty & Empty, h)
    case Con{a, rest} 0n: eq_copy(~T, a, x, h)
    case Con{a, rest} 1n+p: copy(~T, rest, p, x, h)

def undo_cons(~T: Data, +xs: List<&2, T>, +pre: Nat, +i: Nat, +x: T,
    h: At(~T, xs, Nat.add(pre, 1n+i), x)) -> At(~T, xs, Nat.add(1n+pre, i), x):
  %N.add_succ(pre, i) : At(~T, xs, _, x)
  h

def after_reversed(~T: Data, before: List<&2, T>, +xs: List<&2, T>, +i: Nat, +x: T, h: At(~T, xs, i, x)) ->
    At(~T, List.reverse.go(&2, T, before, xs), Nat.add(List.length(&2, T, before), i), x):
  match before:
    case Nil{}: h
    case Con{+e, +tail}:
      undo_cons(~T, List.reverse.go(&2, T, tail, Con{e, xs}), List.length(&2, T, tail), i, x, after_reversed(~T, tail, Con{e, xs}, 1n+i, x, h))

def head_after(~T: Data, +before: List<&2, T>, +x: T, +tail: List<&2, T>) ->
    At(~T, List.reverse.go(&2, T, before, Con{x, tail}), List.length(&2, T, before), x):
  +k = List.length(&2, T, before)
  %N.add_zero(k) : At(~T, List.reverse.go(&2, T, before, Con{x, tail}), _, x)
  after_reversed(~T, before, Con{x, tail}, 0n, x, {==})
