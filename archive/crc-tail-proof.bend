import Base
import bend-kit-hash@0.3.2.4/hash.bend as H
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as A
import ./crc-reference.bend as Ref
import ./crc-byte-proof.bend as Byte
import ./crc-table-proof.bend as Tab
import ./crc-block-proof.bend as Block
import ./crc-walk-proof.bend as W
import ./crc-index-proof.bend as I

def tail(n: Nat, +w: U32, +h: U32) -> U32:
  match n:
    case 0n: h
    case 1n+p: tail(p, U32.shrn(w, 8n), Ref.byte(h, U32{Tab.widen(Byte.low_byte(w))}))

def tail_exact(n: Nat, +w: U32, +h: U32) -> {H.tail(~U32, ~H.crc.byte, n, w, h) == tail(n, w, h) : U32}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      +j = U32.shrn(w, 8n)
      +b : U32 = U32{Tab.widen(Byte.low_byte(w))}
      +g = Ref.byte(h, b)
      %Equal.sym(U32, U32.and(w, 255), b, Byte.low_byte_mask(w)) : {H.tail(~U32, ~H.crc.byte, p, j, H.crc.byte(h, _)) == tail(p, j, g) : U32}
      %Equal.sym(U32, H.crc.byte(h, b), g, Byte.byte(h, Byte.low_byte(w))) : {H.tail(~U32, ~H.crc.byte, p, j, _) == tail(p, j, g) : U32}
      tail_exact(p, j, g)

def last(+len: U32, +t: A.Tree<U32>, +h: U32) -> U32:
  tail(U32.to_nat(U32.and(len, 3)), W.get(t, U32.shrn(len, 2n)), h)

def last_exact(+len: U32, +t: A.Tree<U32>, +h: U32) ->
    {H.bytewise.rest(~U32, ~H.crc.byte, len, (W.array(t), h)) == (Bytes.Bytes{len, W.array(t)}, last(len, t, h)) : Bytes.Bytes & U32}:
  +i = U32.shrn(len, 2n)
  +w = W.get(t, i)
  +n = U32.to_nat(U32.and(len, 3))
  %A.tree_get(U32, t, i) :
    {H.bytewise.last(~U32, ~H.crc.byte, len, h, _) == (Bytes.Bytes{len, W.array(t)}, last(len, t, h)) : Bytes.Bytes & U32}
  Equal.cong(U32, Bytes.Bytes & U32, x => (Bytes.Bytes{len, W.array(t)}, x), H.tail(~U32, ~H.crc.byte, n, w, h), tail(n, w, h), tail_exact(n, w, h))

def lane(+t: A.Tree<U32>, +i: U32, +h: U32) -> {W.walk(2n, t, i, h) == H.crc.lane(h, W.read2(t, i)) : U32}:
  Block.lane(h, W.read2(t, i))

def rest8(n: Nat, +t: A.Tree<U32>, +i: U32, +h: U32, fit: N.lt(n, 2n)) ->
    {H.dfrom(~U32, ~H.crc.lane, n, W.array(t), i, h) == (W.array(t), W.walk(Nat.double(n), t, i, h)) : Array<U32> & U32}:
  match n:
    case 0n:
      %Equal.sym(Array<U32> & H.W64, H.get2(W.array(t), i), (W.array(t), W.read2(t, i)), W.get2(t, i)) :
        {H.dfold(~U32, ~H.crc.lane, 0n, _, i, h) == (W.array(t), h) : Array<U32> & U32}
      {==}
    case 1n:
      +j = U32.add(i, 2)
      +m = W.read2(t, i)
      %Equal.sym(Array<U32> & H.W64, H.get2(W.array(t), i), (W.array(t), m), W.get2(t, i)) :
        {H.dfold(~U32, ~H.crc.lane, 1n, _, i, h) == (W.array(t), W.walk(2n, t, i, h)) : Array<U32> & U32}
      %Equal.sym(Array<U32> & H.W64, H.get2(W.array(t), j), (W.array(t), W.read2(t, j)), W.get2(t, j)) :
        {H.dfold(~U32, ~H.crc.lane, 0n, _, j, H.crc.lane(h, m)) == (W.array(t), W.walk(2n, t, i, h)) : Array<U32> & U32}
      Equal.cong(U32, Array<U32> & U32, x => (W.array(t), x), H.crc.lane(h, m), W.walk(2n, t, i, h), Equal.sym(U32, W.walk(2n, t, i, h), H.crc.lane(h, m), lane(t, i, h)))
    case 2n+p:
      Empty.absurd({H.dfrom(~U32, ~H.crc.lane, 2n+p, W.array(t), i, h) == (W.array(t), W.walk(Nat.double(2n+p), t, i, h)) : Array<U32> & U32}, N.lt_zero(p)(fit))

def move8(n: Nat, +i: U32) -> U32:
  match n:
    case 0n: i
    case 1n+p: U32.add(i, 2)

def split8(n: Nat, +r: Nat, +t: A.Tree<U32>, +i: U32, +h: U32, +lim: Nat, e: {L.pow2(32n) == lim : Nat}, fit: N.lt(n, 2n)) ->
    {W.walk(Nat.add(Nat.double(n), r), t, i, h) == W.walk(r, t, move8(n, i), W.walk(Nat.double(n), t, i, h)) : U32}:
  match n:
    case 0n: {==}
    case 1n:
      %W.i2(i, lim, e) :
        {W.walk(r, t, U32.add(U32.add(i, 1), 1), W.walk(2n, t, i, h)) == W.walk(r, t, _, W.walk(2n, t, i, h)) : U32}
      {==}
    case 2n+p:
      Empty.absurd({W.walk(Nat.add(Nat.double(2n+p), r), t, i, h) == W.walk(r, t, move8(2n+p, i), W.walk(Nat.double(2n+p), t, i, h)) : U32}, N.lt_zero(p)(fit))

def move_exact(n: Nat, +i: U32, +j: U32, +lim: Nat, e: {L.pow2(32n) == lim : Nat}, f: N.lt(n, 2n),
    pos: {U32.to_nat(j) == Nat.add(U32.to_nat(i), Nat.double(n)) : Nat},
    bnd: N.lt(Nat.add(U32.to_nat(i), Nat.double(n)), lim)) -> {move8(n, i) == j : U32}:
  match n:
    case 0n:
      +x = U32.to_nat(i)
      L.u32_to_nat_inj(i, j, (%Equal.sym(Nat, U32.to_nat(j), Nat.add(x, 0n), pos) : {x == _ : Nat}; Equal.sym(Nat, Nat.add(x, 0n), x, N.add_zero(x))))
    case 1n:
      +x = U32.to_nat(i)
      L.u32_to_nat_inj(U32.add(i, 2), j,
        (%Equal.sym(Nat, U32.to_nat(j), Nat.add(x, 2n), pos) : {U32.to_nat(U32.add(i, 2)) == _ : Nat}
         %Equal.sym(Nat, U32.to_nat(U32.add(i, 2)), Nat.mod(Nat.add(x, 2n), lim), I.add_at(i, 2, lim, e)) : {_ == Nat.add(x, 2n) : Nat}
         N.mod_eq_of_lt(Nat.add(x, 2n), lim, bnd)))
    case 2n+p:
      Empty.absurd({move8(2n+p, i) == j : U32}, N.lt_zero(p)(f))
