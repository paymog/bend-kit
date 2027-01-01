import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Idle
import ./byte-pike-run-proof.bend as Input
import ./utf8-aligned-proof.bend as Align
import ./utf8-input-proof.bend as Encode
import ../bytes/append-proof.bend as Packed
import ../encoding/utf8-spec.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Word-sized byte cursors equal their natural encoded lengths whenever
# the prefix fits the same bound as the whole input.
def position.nat(+pre: String, +i: U32, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    small: N.lt(String.length(S.encode(pre)), limit), eq: {i == Align.byte.pos(pre) : U32}) ->
    {U32.to_nat(i) == String.length(S.encode(pre)) : Nat}:
  +k = String.length(S.encode(pre))
  %Equal.sym(U32, i, Align.byte.pos(pre), eq) : {U32.to_nat(_) == k : Nat}
  L.u32_to_from_nat(k, N.lt_of_lt_of_le(k, limit, L.pow2(32n), small, fit))

def step.nat(+src: Input.Source, +c: U32, +s: String, +p: U32, +i: U32,
    bounds: Input.Bound(src), at: Input.At(Input.source.whole(src), SCon{Chr{c}, s}, p, i)) ->
    {U32.to_nat((i + R.u8w(c) : U32)) == Nat.add(U32.to_nat(i), String.length(S.encode(SCon{Chr{c}, SNil{}}))) : Nat}:
  Input.Source{+whole, _, +limit} = src
  (+fit, (+bytes, _)) = bounds
  (+pre, (+split, (_, +pos))) = at
  +one = {SCon{Chr{c}, SNil{}} : String}
  +pre2 = Idle.prefix(pre, c)
  +l1 = Align.bound.prefix(whole, pre, SCon{Chr{c}, s}, limit, split, bytes)
  +l2 = Align.bound.prefix(whole, pre2, s, limit, Align.prefix.next(pre, c, s, whole, split), bytes)
  +i2 = (i + R.u8w(c) : U32)
  +place : {i2 == Align.byte.pos(pre2) : U32} = (
    %Equal.sym(U32, i, Align.byte.pos(pre), pos) : {(_ + R.u8w(c) : U32) == Align.byte.pos(pre2) : U32}
    Encode.offset.next(pre, c, limit, fit, l2))
  +end = String.length(S.encode(pre2))
  +advance = Nat.add(U32.to_nat(i), String.length(S.encode(one)))
  %Equal.sym(Nat, U32.to_nat(i2), end, position.nat(pre2, i2, limit, fit, l2, place)) : {_ == advance : Nat}
  %Equal.sym(Nat, U32.to_nat(i), String.length(S.encode(pre)), position.nat(pre, i, limit, fit, l1, pos)) :
    {end == Nat.add(_, String.length(S.encode(one))) : Nat}
  %Equal.sym(String, S.encode(pre2), S.encode(pre) ++ S.encode(one), Encode.encode.append(pre, one)) :
    {String.length(_) == Nat.add(String.length(S.encode(pre)), String.length(S.encode(one))) : Nat}
  Packed.length_append(S.encode(pre), S.encode(one))

def step.strict(+src: Input.Source, +c: U32, +s: String, +p: U32, +i: U32,
    bounds: Input.Bound(src), at: Input.At(Input.source.whole(src), SCon{Chr{c}, s}, p, i)) ->
    N.lt(U32.to_nat(i), U32.to_nat((i + R.u8w(c) : U32))):
  +one = {SCon{Chr{c}, SNil{}} : String}
  +n = U32.to_nat(i)
  +w = String.length(S.encode(one))
  %Equal.sym(Nat, U32.to_nat((i + R.u8w(c) : U32)), Nat.add(n, w), step.nat(src, c, s, p, i, bounds, at)) : N.lt(n, _)
  +lane : N.le(1n+n, Nat.add(n, w)) = (
    %Equal.sym(Nat, 1n+n, Nat.add(n, 1n),
      Equal.trans(Nat, 1n+n, 1n+Nat.add(n, 0n), Nat.add(n, 1n),
        Equal.cong(Nat, Nat, a => 1n+a, n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, N.add_zero(n))),
        Equal.sym(Nat, Nat.add(n, 1n), 1n+Nat.add(n, 0n), N.add_succ(n, 0n)))) : N.le(_, Nat.add(n, w))
    N.add_le_add_left(1n, w, n, Align.length.lower(one)))
  N.lt_of_lt_of_le(n, 1n+n, Nat.add(n, w), N.lt_succ_self(n), lane)

def counted(+src: Input.Source, +s: String, +p: U32, +i: U32, bounds: Input.Bound(src),
    at: Input.At(Input.source.whole(src), s, p, i)) ->
    {U32.to_nat(Input.source.len(src)) == Nat.add(U32.to_nat(i), String.length(S.encode(s))) : Nat}:
  Input.Source{+whole, +len, +limit} = src
  (fit, (bytes, (_, (size, _)))) = bounds
  (+pre, (+split, (_, pos))) = at
  +small = Align.bound.prefix(whole, pre, s, limit, split, bytes)
  %Equal.sym(Nat, U32.to_nat(len), String.length(S.encode(whole)), size) :
    {_ == Nat.add(U32.to_nat(i), String.length(S.encode(s))) : Nat}
  %Equal.sym(Nat, U32.to_nat(i), String.length(S.encode(pre)), position.nat(pre, i, limit, fit, small, pos)) :
    {String.length(S.encode(whole)) == Nat.add(_, String.length(S.encode(s))) : Nat}
  %Equal.sym(String, S.encode(whole), S.encode(pre) ++ S.encode(s), Align.encode.split(whole, pre, s, split)) :
    {String.length(_) == Nat.add(String.length(S.encode(pre)), String.length(S.encode(s))) : Nat}
  Packed.length_append(S.encode(pre), S.encode(s))

def end(+src: Input.Source, +p: U32, +i: U32, bounds: Input.Bound(src), at: Input.At(Input.source.whole(src), SNil{}, p, i)) ->
    {Input.source.len(src) == i : U32}:
  +len = Input.source.len(src)
  L.u32_to_nat_inj(len, i, Equal.trans(Nat, U32.to_nat(len), Nat.add(U32.to_nat(i), 0n), U32.to_nat(i),
    counted(src, SNil{}, p, i, bounds, at), N.add_zero(U32.to_nat(i))))

def head.more(+src: Input.Source, +c: U32, +s: String, +p: U32, +i: U32, bounds: Input.Bound(src),
    at: Input.At(Input.source.whole(src), SCon{Chr{c}, s}, p, i)) ->
    N.lt(U32.to_nat(i), U32.to_nat(Input.source.len(src))):
  +s0 = {SCon{Chr{c}, s} : String}
  +j = U32.to_nat(i)
  +n = String.length(S.encode(s0))
  +m = String.length(s0)
  +atleast = N.le_trans(1n, m, n, N.succ_le_succ(0n, String.length(s), N.zero_le(String.length(s))), Align.length.lower(s0))
  %Equal.sym(Nat, U32.to_nat(Input.source.len(src)), Nat.add(j, n), counted(src, s0, p, i, bounds, at)) : N.lt(j, _)
  N.lt_of_lt_of_le(j, Nat.add(j, 1n), Nat.add(j, n),
    (%Equal.sym(Nat, Nat.add(j, 1n), 1n+Nat.add(j, 0n), N.add_succ(j, 0n)) : N.lt(j, _)
     %Equal.sym(Nat, Nat.add(j, 0n), j, N.add_zero(j)) : N.lt(j, 1n+_)
     N.lt_succ_self(j)),
    N.add_le_add_left(1n, n, j, atleast))
