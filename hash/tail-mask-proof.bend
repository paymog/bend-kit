import Base
import ./hash.bend as H
import ../bits/field-proof.bend as F
import ../bytes/lane-proof.bend as Lane
import ../bytes/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def mask(+k: Nat, +w: U32) -> U32:
  U32{F.low(32n, Nat.mul(k, 8n), F.word(w))}

def mask_word(+k: Nat, w: U32) -> {F.word(mask(k, w)) == F.low(32n, Nat.mul(k, 8n), F.word(w)) : Word(32n)}:
  {==}

def mask_head(+k: Nat, +w: U32) -> {Bytes.b8(mask(1n+k, w)) == Bytes.b8(w) : U32}:
  -p = F.low(32n, Nat.mul(1n+k, 8n), F.word(w))
  %Equal.sym(U32, Bytes.b8(mask(1n+k, w)), U32{F.low(32n, 8n, p)}, F.and_mask_word(mask(1n+k, w), 8)) : {_ == Bytes.b8(w) : U32}
  %Equal.sym(U32, Bytes.b8(w), U32{F.low(32n, 8n, F.word(w))}, F.and_mask_word(w, 8)) : {U32{F.low(32n, 8n, p)} == _ : U32}
  +h : N.le(8n, Nat.mul(1n+k, 8n)) =
    (%Equal.sym(Nat, Nat.mul(1n+k, 8n), Nat.add(Nat.mul(k, 8n), 8n), N.succ_mul(k, 8n)) : N.le(8n, _); N.le_add_left(8n, Nat.mul(k, 8n)))
  Equal.cong(Word(32n), U32, v => U32{v}, F.low(32n, 8n, p), F.low(32n, 8n, F.word(w)), F.low_nest(32n, 8n, Nat.mul(1n+k, 8n), F.word(w), h))

def mask_shift(+k: Nat, +w: U32) -> {U32.shrn(mask(1n+k, w), 8n) == mask(k, U32.shrn(w, 8n)) : U32}:
  +count = Nat.mul(k, 8n)
  +a = F.word(w)
  +v = mask(1n+k, w)
  %Equal.sym(U32, U32.shrn(v, 8n), U32{F.wshr(8n, 32n, F.word(v))}, F.shrn_word(8n, v)) : {_ == mask(k, U32.shrn(w, 8n)) : U32}
  %Equal.sym(U32, U32.shrn(w, 8n), U32{F.wshr(8n, 32n, a)}, F.shrn_word(8n, w)) : {U32{F.wshr(8n, 32n, F.word(v))} == mask(k, _) : U32}
  %Equal.sym(Nat, Nat.mul(1n+k, 8n), Nat.add(8n, count), Equal.trans(Nat, Nat.mul(1n+k, 8n), Nat.add(count, 8n), Nat.add(8n, count), N.succ_mul(k, 8n), N.add_comm(count, 8n))) :
    {U32{F.wshr(8n, 32n, F.low(32n, _, a))} == mask(k, U32{F.wshr(8n, 32n, a)}) : U32}
  Equal.cong(Word(32n), U32, x => U32{x}, F.wshr(8n, 32n, F.low(32n, Nat.add(8n, count), a)), F.low(32n, count, F.wshr(8n, 32n, a)),
    Equal.sym(Word(32n), F.low(32n, count, F.wshr(8n, 32n, a)), F.wshr(8n, 32n, F.low(32n, Nat.add(8n, count), a)), F.low_wshr(8n, 32n, count, a)))

def top(k: Nat, +w: U32) -> Lane.top(k, mask(k, w)):
  match k:
    case 0n:
      Equal.cong(Word(32n), U32, x => U32{x}, F.low(32n, 0n, F.word(w)), Word.zero(32n), F.low_at_zero(32n, F.word(w)))
    case 1n+ +p:
      %Equal.sym(U32, U32.shrn(mask(1n+p, w), 8n), mask(p, U32.shrn(w, 8n)), mask_shift(p, w)) : Lane.top(p, _)
      top(p, U32.shrn(w, 8n))

def bytes(k: Nat, +w: U32) -> {Lane.lanes(k, mask(k, w)) == Lane.lanes(k, w) : String}:
  match k:
    case 0n: {==}
    case 1n+ +p:
      %Equal.sym(U32, Bytes.b8(mask(1n+p, w)), Bytes.b8(w), mask_head(p, w)) : {SCon{Chr{_}, Lane.lanes(p, U32.shrn(mask(1n+p, w), 8n))} == Lane.lanes(1n+p, w) : String}
      %Equal.sym(U32, U32.shrn(mask(1n+p, w), 8n), mask(p, U32.shrn(w, 8n)), mask_shift(p, w)) :
        {SCon{Chr{Bytes.b8(w)}, Lane.lanes(p, _)} == Lane.lanes(1n+p, w) : String}
      Equal.cong(String, String, x => SCon{Chr{Bytes.b8(w)}, x}, Lane.lanes(p, mask(p, U32.shrn(w, 8n))), Lane.lanes(p, U32.shrn(w, 8n)), bytes(p, U32.shrn(w, 8n)))

def masked(+k: Nat, +a: U32, +b: U32, e: {Lane.lanes(k, a) == Lane.lanes(k, b) : String}) -> {mask(k, a) == mask(k, b) : U32}:
  Lane.ext(k, mask(k, a), mask(k, b), top(k, a), top(k, b), Equal.trans(String, Lane.lanes(k, mask(k, a)), Lane.lanes(k, a), Lane.lanes(k, mask(k, b)), bytes(k, a),
    Equal.trans(String, Lane.lanes(k, a), Lane.lanes(k, b), Lane.lanes(k, mask(k, b)), e, Equal.sym(String, Lane.lanes(k, mask(k, b)), Lane.lanes(k, b), bytes(k, b)))))

def fold(~T: Data, ~f: T -> @+b: U32 -> T, k: Nat, +a: U32, +b: U32, +h: T, +e: {Lane.lanes(k, a) == Lane.lanes(k, b) : String}) ->
    {H.tail(~T, ~f, k, a, h) == H.tail(~T, ~f, k, b, h) : T}:
  match k:
    case 0n: {==}
    case 1n+ +p:
      +head = Equal.cong(String, U32, Lane.head_byte, Lane.lanes(1n+p, a), Lane.lanes(1n+p, b), e)
      +rest = Equal.cong(String, String, Lane.tail_str, Lane.lanes(1n+p, a), Lane.lanes(1n+p, b), e)
      %head : {H.tail(~T, ~f, p, U32.shrn(a, 8n), f(h, Bytes.b8(a))) == H.tail(~T, ~f, p, U32.shrn(b, 8n), f(h, _)) : T}
      fold(~T, ~f, p, U32.shrn(a, 8n), U32.shrn(b, 8n), f(h, Bytes.b8(a)), rest)

def keep0(+w: U32) -> {H.sip.keep(w, 0) == mask(0n, w) : U32}:
  F.and_mask_word(w, 0)

def keep1(+w: U32) -> {H.sip.keep(w, 1) == mask(1n, w) : U32}:
  F.and_mask_word(w, 8)

def keep2(+w: U32) -> {H.sip.keep(w, 2) == mask(2n, w) : U32}:
  F.and_mask_word(w, 16)

def keep3(+w: U32) -> {H.sip.keep(w, 3) == mask(3n, w) : U32}:
  F.and_mask_word(w, 24)
