import Base
import ./LAWS.bend as Laws
import ./mask-word-proof.bend as Mask
import ./mask-lanes-proof.bend as Lane
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as MNat

def high24(+w: U32) -> {U32.shrn(w, 24n) == Mask.lane(24n, w) : U32}:
  match w:
    case U32{+word}:
      %Field.low_all(32n, word) : {U32.shrn(U32{_}, 24n) == Mask.lane(24n, U32{word}) : U32}
      Equal.sym(U32, Mask.lane(24n, U32{word}), U32.shrn(U32{Field.low(32n, 32n, word)}, 24n), Mask.lane_low(U32{word}, 24n))

def key_lanes(r: Nat, +key: U32, small: MNat.lt(r, 4n)) ->
    {Mask.lane(Nat.mul(r, 8n), key) == Laws.key.at(Laws.little(3n, key), r) : U32}:
  match r:
    case 0n:
      Equal.sym(U32, U32.mod(key, 256), U32.and(key, 255), Mask.mod256(key))
    case 1n:
      %Equal.sym(U32, U32.div(key, 256), U32.shrn(key, 8n), Mask.div256(key)) : {Mask.lane(8n, key) == U32.mod(_, 256) : U32}
      Equal.sym(U32, U32.mod(U32.shrn(key, 8n), 256), U32.and(U32.shrn(key, 8n), 255), Mask.mod256(U32.shrn(key, 8n)))
    case 2n:
      %Equal.sym(U32, U32.div(U32.div(key, 256), 256), U32.shrn(U32.div(key, 256), 8n), Mask.div256(U32.div(key, 256))) : {Mask.lane(16n, key) == U32.mod(_, 256) : U32}
      %Equal.sym(U32, U32.div(key, 256), U32.shrn(key, 8n), Mask.div256(key)) : {Mask.lane(16n, key) == U32.mod(U32.shrn(_, 8n), 256) : U32}
      Equal.sym(U32, U32.mod(U32.shrn(key, 16n), 256), U32.and(U32.shrn(key, 16n), 255), Mask.mod256(U32.shrn(key, 16n)))
    case 3n:
      +q1 = U32.div(key, 256)
      +q2 = U32.div(q1, 256)
      %Equal.sym(U32, U32.div(q2, 256), U32.shrn(q2, 8n), Mask.div256(q2)) : {Mask.lane(24n, key) == _ : U32}
      %Equal.sym(U32, q2, U32.shrn(q1, 8n), Mask.div256(q1)) : {Mask.lane(24n, key) == U32.shrn(_, 8n) : U32}
      %Equal.sym(U32, q1, U32.shrn(key, 8n), Mask.div256(key)) : {Mask.lane(24n, key) == U32.shrn(U32.shrn(_, 8n), 8n) : U32}
      Equal.sym(U32, U32.shrn(key, 24n), Mask.lane(24n, key), high24(key))
    case 4n+p:
      Empty.absurd({Mask.lane(Nat.mul(4n+p, 8n), key) == Laws.key.at(Laws.little(3n, key), 4n+p) : U32}, MNat.lt_zero(p)(small))

def key.at.of(+i: U32, +key: U32, h: Packed.Lane(i)) ->
    {Mask.lane(Lane.offset(i), key) == Laws.key.at(Laws.little(3n, key), Nat.mod(U32.to_nat(i), 4n)) : U32}:
  (stride, lane_lt) = h
  +r = U32.to_nat(U32.and(i, 3))
  %stride : {Mask.lane(_, key) == Laws.key.at(Laws.little(3n, key), Nat.mod(U32.to_nat(i), 4n)) : U32}
  %Field.mask_mod(i, 2, {==}) : {Mask.lane(Nat.mul(r, 8n), key) == Laws.key.at(Laws.little(3n, key), _) : U32}
  key_lanes(r, key, lane_lt)
