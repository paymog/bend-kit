import Base
import ./tar.bend as Tar
import ./header-proof.bend as H
import ./header-frame-proof.bend as F
import ../bits/array-proof.bend as Bound
import ../bytes/append-proof.bend as Packed
import ../bytes/ascii-proof.bend as ASCII
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import ../bytes/bytes.bend as Local
import ../bytes/decimal-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def threshold(small: Bool, +v: U32, e: {U32.is_lt(v, 10) == small : Bool}) ->
  {U32.is_le(10, v) == Bool.not(small) : Bool}:
  match small:
    case True{}:
      +a = U32.to_nat(v)
      +b = U32.to_nat(10)
      +l = Lemmas.u32_is_lt_nat(v, 10)
      Equal.trans(Bool, U32.is_le(10, v), Nat.is_le(b, a), False{}, Lemmas.u32_is_le_nat(10, v),
        MNat.not_le_of_lt(a, b, Equal.trans(Bool, Nat.is_lt(a, b), U32.is_lt(v, 10), True{}, Equal.sym(Bool, U32.is_lt(v, 10), Nat.is_lt(a, b), l), e)))
    case False{}:
      +a = U32.to_nat(v)
      +b = U32.to_nat(10)
      +l = Lemmas.u32_is_lt_nat(v, 10)
      Equal.trans(Bool, U32.is_le(10, v), Nat.is_le(b, a), True{}, Lemmas.u32_is_le_nat(10, v),
        MNat.le_of_not_lt(a, b, Equal.trans(Bool, Nat.is_lt(a, b), U32.is_lt(v, 10), False{}, Equal.sym(Bool, U32.is_lt(v, 10), Nat.is_lt(a, b), l), e)))

def count.zero(f: Nat, +c: U32) -> {Tar.digits.go(f, 0, c) == c : U32}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      count.zero(p, c)

def width.step(small: Bool, +p: Nat, +v: U32, +c: U32, +e: {U32.is_lt(v, 10) == small : Bool},
  ih: {Tar.digits.go(p, D.quotient(v), U32.add(c, 1)) == Local.u32.width(p, U32.is_lt(D.quotient(v), 10), D.quotient(v), U32.add(c, 1)) : U32}) ->
  {Tar.digits.go(1n+p, v, c) == Local.u32.width(1n+p, small, v, c) : U32}:
  match small:
    case True{}:
      %Equal.sym(Bool, U32.is_le(10, v), False{}, threshold(True{}, v, e)) :
        {Tar.digits.go(p, D.quotient(v), Bool.pick(U32, _, U32.add(c, 1), c)) == c : U32}
      %Equal.sym(U32, D.quotient(v), 0, D.small_quotient(v, e)) : {Tar.digits.go(p, _, c) == c : U32}
      count.zero(p, c)
    case False{}:
      +q = D.quotient(v)
      %Equal.sym(Bool, U32.is_le(10, v), True{}, threshold(False{}, v, e)) :
        {Tar.digits.go(p, q, Bool.pick(U32, _, U32.add(c, 1), c)) == Local.u32.width(p, U32.is_lt(q, 10), q, U32.add(c, 1)) : U32}
      ih

def width.bridge(+f: Nat, +v: U32, +c: U32) ->
  {Tar.digits.go(f, v, c) == Local.u32.width(f, U32.is_lt(v, 10), v, c) : U32}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      width.step(U32.is_lt(v, 10), p, v, c, {==}, width.bridge(p, D.quotient(v), U32.add(c, 1)))

def nine.small(+v: U32) -> {U32.is_lt(D.divide(9n, v), 10) == True{} : Bool}:
  +q = D.divide(9n, v)
  +top = D.divide(9n, 4294967295)
  +le = D.divide_le(9n, v, 4294967295, D.u32_le_max(v))
  +ha = Equal.trans(Bool, Nat.is_le(U32.to_nat(q), U32.to_nat(top)), U32.is_le(q, top), True{},
    Equal.sym(Bool, U32.is_le(q, top), Nat.is_le(U32.to_nat(q), U32.to_nat(top)), Lemmas.u32_is_le_nat(q, top)), le)
  Equal.trans(Bool, U32.is_lt(q, 10), Nat.is_lt(U32.to_nat(q), U32.to_nat(10)), True{}, Lemmas.u32_is_lt_nat(q, 10),
    MNat.lt_of_le_of_lt(U32.to_nat(q), U32.to_nat(top), U32.to_nat(10), ha, {==}))

def advance.count(+v: U32, +c: U32) -> U32:
  Bool.pick(U32, U32.is_le(10, v), U32.add(c, 1), c)

def end.count(+v: U32, +c: U32, small: {U32.is_lt(v, 10) == True{} : Bool}) -> {Tar.digits.go(1n, v, c) == c : U32}:
  %Equal.sym(Bool, U32.is_le(10, v), False{}, threshold(True{}, v, small)) : {Bool.pick(U32, _, U32.add(c, 1), c) == c : U32}
  {==}

def digits.pad(+f: Nat, +v: U32, +c: U32, small: {U32.is_lt(D.divide(f, v), 10) == True{} : Bool}) ->
  {Tar.digits.go(1n+f, v, c) == Tar.digits.go(f, v, c) : U32}:
  match f:
    case 0n:
      end.count(v, c, small)
    case 1n+p:
      digits.pad(p, D.quotient(v), advance.count(v, c), small)

def digits.width(+v: U32) -> {Tar.digits(v) == Local.u32.width(10n, U32.is_lt(v, 10), v, 1) : U32}:
  +text = Local.u32.width(10n, U32.is_lt(v, 10), v, 1)
  +long = Tar.digits.go(10n, v, 1)
  Equal.trans(U32, Tar.digits(v), long, text, Equal.sym(U32, long, Tar.digits(v), digits.pad(9n, v, 1, nine.small(v))),
    width.bridge(10n, v, 1))

def digits.valid(+v: U32) -> {D.divide(U32.to_nat(Tar.digits(v)), v) == 0 : U32}:
  %Equal.sym(U32, Tar.digits(v), Local.u32.width(10n, U32.is_lt(v, 10), v, 1), digits.width(v)) :
    {D.divide(U32.to_nat(_), v) == 0 : U32}
  D.width_correct(v)

def digit(+v: U32) -> U32:
  U32.add(48, U32.mod(v, 10))

def digits(f: Nat, +v: U32, tail: List<&2, U32>) -> List<&2, U32>:
  match f:
    case 0n:
      tail
    case 1n+p:
      digits(p, D.quotient(v), digit(v) <> tail)

def put(f: Nat, +t: Tree.Tree<U32>, +j: U32, +v: U32) -> Tree.Tree<U32>:
  match f:
    case 0n:
      t
    case 1n+p:
      put(p, Packed.poke(t, j, digit(v)), U32.sub(j, 1), D.quotient(v))

def put.actual(+f: Nat, +t: Tree.Tree<U32>, +j: U32, +v: U32) ->
  {Tar.dec.put(f, Tree.reify(U32, t), j, v) == Tree.reify(U32, put(f, t, j, v)) : Array<U32>}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      %Hub.poke(t, j, digit(v)) : {Tar.dec.put(p, _, U32.sub(j, 1), D.quotient(v)) == Tree.reify(U32, put(1n+p, t, j, v)) : Array<U32>}
      put.actual(p, Packed.poke(t, j, digit(v)), U32.sub(j, 1), D.quotient(v))

def mod.small(+v: U32, h: MNat.lt(U32.to_nat(U32.mod(v, 10)), 10n)) -> {U32.is_lt(U32.mod(v, 10), 10) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.mod(v, 10), 10), Nat.is_lt(U32.to_nat(U32.mod(v, 10)), 10n), True{},
    Lemmas.u32_is_lt_nat(U32.mod(v, 10), 10), h)

def digit.byte(+v: U32, fact: {Nat.add(Nat.mul(U32.to_nat(D.quotient(v)), 10n), U32.to_nat(U32.mod(v, 10))) == U32.to_nat(v) : Nat}
  & MNat.lt(U32.to_nat(U32.mod(v, 10)), 10n)) -> {Local.b8(digit(v)) == digit(v) : U32}:
  (rebuild, h) = fact
  ASCII.b8_ascii(U32.mod(v, 10), mod.small(v, h))

def put.span.next(+p: Nat, +tail: List<&2, U32>, +t: Tree.Tree<U32>, +j: U32, +v: U32, +i: U32,
  back: {U32.sub(Packed.advance(1n+p, j), 1) == i : U32},
  proof: H.ReadSpan(digits(p, D.quotient(v), digit(v) <> tail), put(p, Packed.poke(t, i, digit(v)), U32.sub(i, 1), D.quotient(v)), j)) ->
  H.ReadSpan(digits(1n+p, v, tail), put(1n+p, t, U32.sub(Packed.advance(1n+p, j), 1), v), j):
  %Equal.sym(U32, U32.sub(Packed.advance(1n+p, j), 1), i, back) :
    H.ReadSpan(digits(p, D.quotient(v), digit(v) <> tail), put(p, Packed.poke(t, _, digit(v)), U32.sub(_, 1), D.quotient(v)), j)
  proof

def put.span(+f: Nat, +tail: List<&2, U32>, +t: Tree.Tree<U32>, +j: U32, +v: U32, +d: Nat, +limit: Nat,
  sh: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 32n),
  +hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +end: MNat.lt(Nat.add(H.span.len(tail), Nat.add(f, U32.to_nat(j))), limit),
  old: H.ReadSpan(tail, t, Packed.advance(f, j))) ->
  H.ReadSpan(digits(f, v, tail), put(f, t, U32.sub(Packed.advance(f, j), 1), v), j):
  match f sh:
    case 0n _:
      old
    case 1n+ +p Tuple{a, b}:
      +c = digit(v)
      +n = H.span.len(tail)
      +q = Nat.add(p, U32.to_nat(j))
      +i = Packed.advance(p, j)
      +next : MNat.lt(1n+Nat.add(n, q), limit) = (%MNat.add_succ(n, q) : MNat.lt(_, limit); end)
      +at = F.oct.span.bound(i, q, n, limit, F.oct.advance(p, j, n, limit, hu, next), next)
      +ej = F.span.byte.next(i, n, limit, hu, at)
      +e = F.advance.next(p, j)
      +dst = Packed.poke(t, i, c)
      keep = F.span.prepend(tail, t, i, c, d, limit, a, hd, hl, hu, at, ej,
        F.span.at(tail, t, Packed.advance(1n+p, j), U32.add(i, 1), e, old), digit.byte(v, Lemmas.u32_divmod_nat(v, 10, {==})))
      put.span.next(p, tail, t, j, v, i, F.retreat.one(Packed.advance(1n+p, j), i, e, ej),
        put.span(p, c <> tail, dst, j, D.quotient(v), d, limit,
          Bound.shape_copy(d, Packed.as_bits(dst), F.put.shape(d, t, i, c, b)), hd, hl, hu, next, keep))
