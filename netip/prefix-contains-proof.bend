import Base
import ./netip.bend as Netip
import ./prefix-model.bend as M
import ./prefix-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def min.pick(+a: U32, +b: U32) -> {U32.min(a, b) == Bool.pick(U32, U32.is_lt(a, b), a, b) : U32}:
  match a b:
    case U32{x} U32{y}:
      {==}

def min.skip.case(c: Bool, +a: U32, +b: U32, e: {c == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}) ->
  {Nat.sub(U32.to_nat(b), U32.to_nat(Bool.pick(U32, c, a, b))) == Nat.sub(U32.to_nat(b), U32.to_nat(a)) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      +n = U32.to_nat(a)
      +m = U32.to_nat(b)
      Equal.trans(Nat, Nat.sub(m, m), 0n, Nat.sub(m, n), N.sub_eq_zero_of_le(m, m, N.le_refl(m)),
        Equal.sym(Nat, Nat.sub(m, n), 0n, N.sub_eq_zero_of_le(m, n, N.le_of_not_lt(n, m, Equal.sym(Bool, False{}, Nat.is_lt(n, m), e)))))

def min.skip(+a: U32, +b: U32) -> {Nat.sub(U32.to_nat(b), U32.to_nat(U32.min(a, b))) == Nat.sub(U32.to_nat(b), U32.to_nat(a)) : Nat}:
  %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), min.pick(a, b)) :
    {Nat.sub(U32.to_nat(b), U32.to_nat(_)) == Nat.sub(U32.to_nat(b), U32.to_nat(a)) : Nat}
  min.skip.case(U32.is_lt(a, b), a, b, L.u32_is_lt_nat(a, b))

def word.masked(+a: U32, +b: U32, +k: Nat) ->
  {U32.is_eq(U32.and(a, U32.not(U32.shrn(4294967295, k))), U32.and(b, U32.not(U32.shrn(4294967295, k)))) == M.high(a, b, k) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      +n = Nat.sub(32n, k)
      %Equal.sym(U32, U32.not(U32.shrn(4294967295, k)), U32{Word.not(32n, W.low(32n, n))}, W.mask(k)) :
        {U32.is_eq(U32.and(U32{x}, _), U32.and(U32{y}, _)) == M.high(U32{x}, U32{y}, k) : Bool}
      W.apply.compare(32n, n, x, y)

def word.skip(+a: U32, +b: U32, +x: Nat, +y: Nat, h: {Nat.sub(32n, x) == Nat.sub(32n, y) : Nat}) ->
  {M.high(a, b, x) == M.high(a, b, y) : Bool}:
  match a b:
    case U32{+u} U32{+v}:
      Equal.cong(Nat, Bool, k => M.equal.high(32n, k, u, v), Nat.sub(32n, x), Nat.sub(32n, y), h)

def word(+a: U32, +b: U32, +bits: U32) -> {Netip.word.contains(a, b, bits) == M.high(a, b, U32.to_nat(bits)) : Bool}:
  +k = U32.to_nat(U32.min(bits, 32))
  Equal.trans(Bool, Netip.word.contains(a, b, bits), M.high(a, b, k), M.high(a, b, U32.to_nat(bits)), word.masked(a, b, k),
    word.skip(a, b, k, U32.to_nat(bits), min.skip(bits, 32)))

def lt.not_ge(c: Cmp, h: {Cmp.is_ge(c) == False{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, B.true_ne_false()(h))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, B.true_ne_false()(h))

def ge.same(+a: U32, +b: U32) -> {U32.is_ge(a, b) == Nat.is_ge(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), L.u32_cmp_nat(a, b))

def leading.skip.case(c: Bool, +bits: U32, +off: U32, h: {c == Nat.is_ge(U32.to_nat(bits), U32.to_nat(off)) : Bool}) ->
  {Nat.sub(32n, U32.to_nat(Bool.pick(U32, c, U32.min(U32.sub(bits, off), 32), 0))) == Nat.sub(32n, Nat.sub(U32.to_nat(bits), U32.to_nat(off))) : Nat}:
  match c:
    case True{}:
      +a = U32.to_nat(bits)
      +b = U32.to_nat(off)
      +delta = U32.sub(bits, off)
      +e = L.u32_sub_nat(bits, off, N.le_of_ge(a, b, Equal.sym(Bool, True{}, Nat.is_ge(a, b), h)))
      Equal.trans(Nat, Nat.sub(32n, U32.to_nat(U32.min(delta, 32))), Nat.sub(32n, U32.to_nat(delta)), Nat.sub(32n, Nat.sub(a, b)),
        min.skip(delta, 32), Equal.cong(Nat, Nat, k => Nat.sub(32n, k), U32.to_nat(delta), Nat.sub(a, b), e))
    case False{}:
      +a = U32.to_nat(bits)
      +b = U32.to_nat(off)
      +lt = lt.not_ge(Nat.cmp(a, b), Equal.sym(Bool, False{}, Nat.is_ge(a, b), h))
      +e = N.sub_eq_zero_of_le(a, b, N.le_of_lt(a, b, lt))
      Equal.cong(Nat, Nat, k => Nat.sub(32n, k), 0n, Nat.sub(a, b), Equal.sym(Nat, Nat.sub(a, b), 0n, e))

def word.leading(+a: U32, +b: U32, +bits: U32, +off: U32) ->
  {Netip.word.contains(a, b, Netip.leading(bits, off)) == M.high(a, b, Nat.sub(U32.to_nat(bits), U32.to_nat(off))) : Bool}:
  +k = Netip.leading(bits, off)
  +n = Nat.sub(U32.to_nat(bits), U32.to_nat(off))
  Equal.trans(Bool, Netip.word.contains(a, b, k), M.high(a, b, U32.to_nat(k)), M.high(a, b, n), word(a, b, k),
    word.skip(a, b, U32.to_nat(k), n, leading.skip.case(U32.is_ge(bits, off), bits, off, ge.same(bits, off))))

def both(+a: Bool, +b: Bool, +c: Bool, +d: Bool, l: {a == c : Bool}, r: {b == d : Bool}) ->
  {Bool.and(a, b) == Bool.and(c, d) : Bool}:
  Equal.trans(Bool, Bool.and(a, b), Bool.and(c, b), Bool.and(c, d),
    Equal.cong(Bool, Bool, x => Bool.and(x, b), a, c, l), Equal.cong(Bool, Bool, x => Bool.and(c, x), b, d, r))

def v6(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +f: U32, +g: U32, +h: U32, +bits: U32) ->
  {Netip.contains(Netip.Prefix{Netip.V6{a, b, c, d}, bits}, Netip.V6{e, f, g, h}) == M.contains(Netip.Prefix{Netip.V6{a, b, c, d}, bits}, Netip.V6{e, f, g, h}) : Bool}:
  +n = U32.to_nat(bits)
  +x = Netip.word.contains(b, f, Netip.leading(bits, 32))
  +y = Netip.word.contains(c, g, Netip.leading(bits, 64))
  +z = Netip.word.contains(d, h, Netip.leading(bits, 96))
  +s = M.high(b, f, Nat.sub(n, 32n))
  +t = M.high(c, g, Nat.sub(n, 64n))
  +u = M.high(d, h, Nat.sub(n, 96n))
  +first = Netip.word.contains(a, e, Netip.leading(bits, 0))
  +head = M.high(a, e, n)
  +first_eq : {first == head : Bool} =
    (%N.sub_zero(n) : {first == M.high(a, e, _) : Bool}; word.leading(a, e, bits, 0))
  +tail = both(y, z, t, u, word.leading(c, g, bits, 64), word.leading(d, h, bits, 96))
  +rest = both(x, Bool.and(y, z), s, Bool.and(t, u), word.leading(b, f, bits, 32), tail)
  both(U32.is_le(bits, 128), Bool.and(first, Bool.and(x, Bool.and(y, z))), Nat.is_le(n, 128n), Bool.and(head, Bool.and(s, Bool.and(t, u))),
    L.u32_is_le_nat(bits, 128), both(first, Bool.and(x, Bool.and(y, z)), head, Bool.and(s, Bool.and(t, u)), first_eq, rest))

def contains(+p: Netip.Prefix, +a: Netip.Addr) -> {Netip.contains(p, a) == M.contains(p, a) : Bool}:
  match p a:
    case Netip.Prefix{Netip.V4{+x}, +bits} Netip.V4{+y}:
      both(U32.is_le(bits, 32), Netip.word.contains(x, y, bits), Nat.is_le(U32.to_nat(bits), 32n), M.high(x, y, U32.to_nat(bits)),
        L.u32_is_le_nat(bits, 32), word(x, y, bits))
    case Netip.Prefix{Netip.V6{x, y, z, w}, bits} Netip.V6{a, b, c, d}:
      v6(x, y, z, w, a, b, c, d, bits)
    case Netip.Prefix{Netip.V4{x}, bits} Netip.V6{a, b, c, d}:
      {==}
    case Netip.Prefix{Netip.V6{x, y, z, w}, bits} Netip.V4{a}:
      {==}
