import Base
import ./hash.bend as H
import ./fold-proof.bend as W
import ./prefix-lanes-proof.bend as P
import ./prefix-layout-proof.bend as X
import ./prefix-fold-proof.bend as R
import ./slice-prefix-proof.bend as S
import ./tail-mask-proof.bend as M
import ../lemmas/array.bend as A
import ../bits/field-proof.bend as F
import ../bytes/lane-proof.bend as Lane
import ../bytes/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def avail(+n: U32, +k: U32, h: N.lt(U32.to_nat(k), U32.to_nat(U32.and(n, 3)))) ->
    N.lt(P.offset(U32.shrn(n, 2n), k), U32.to_nat(n)):
  %X.tail(n) : N.lt(P.offset(U32.shrn(n, 2n), k), _)
  N.add_lt_add_left(U32.to_nat(k), U32.to_nat(U32.and(n, 3)), Nat.mul(R.q(n), 4n), h)

def over(+k: Nat, bad: N.lt(4n+k, 4n)) -> Empty:
  N.lt_irrefl(4n)(N.lt_of_le_of_lt(4n, Nat.add(4n, k), 4n, N.le_add_right(4n, k), bad))

def step0(+a: U32, +b: U32, e: {Bytes.b8(a) == Bytes.b8(b) : U32}) -> {Lane.lanes(1n, a) == Lane.lanes(1n, b) : String}:
  Equal.cong(U32, String, u => SCon{Chr{u}, SNil{}}, Bytes.b8(a), Bytes.b8(b), e)

def step1(+a: U32, +b: U32, e: {Bytes.b8(a) == Bytes.b8(b) : U32}, e1: {Bytes.b8(U32.shrn(a, 8n)) == Bytes.b8(U32.shrn(b, 8n)) : U32}) ->
    {Lane.lanes(2n, a) == Lane.lanes(2n, b) : String}:
  %e : {Lane.lanes(2n, a) == SCon{Chr{_}, Lane.lanes(1n, U32.shrn(b, 8n))} : String}
  Equal.cong(String, String, v => SCon{Chr{Bytes.b8(a)}, v}, Lane.lanes(1n, U32.shrn(a, 8n)), Lane.lanes(1n, U32.shrn(b, 8n)), step0(U32.shrn(a, 8n), U32.shrn(b, 8n), e1))

def step2(+a: U32, +b: U32, e: {Bytes.b8(a) == Bytes.b8(b) : U32}, e1: {Bytes.b8(U32.shrn(a, 8n)) == Bytes.b8(U32.shrn(b, 8n)) : U32},
    e2: {Bytes.b8(U32.shrn(a, 16n)) == Bytes.b8(U32.shrn(b, 16n)) : U32}) -> {Lane.lanes(3n, a) == Lane.lanes(3n, b) : String}:
  %e : {Lane.lanes(3n, a) == SCon{Chr{_}, Lane.lanes(2n, U32.shrn(b, 8n))} : String}
  Equal.cong(String, String, v => SCon{Chr{Bytes.b8(a)}, v}, Lane.lanes(2n, U32.shrn(a, 8n)), Lane.lanes(2n, U32.shrn(b, 8n)), step1(U32.shrn(a, 8n), U32.shrn(b, 8n), e1, e2))

def span(+k: Nat, +t: A.Tree<U32>, +n: U32) -> Data:
  {Lane.lanes(k, W.word(t, U32.shrn(n, 2n))) == Lane.lanes(k, W.word(S.copy(n, t), U32.shrn(n, 2n))) : String}

def below(+n: U32, +i: U32, +k: Nat, e: {U32.to_nat(U32.and(n, 3)) == k : Nat}, lt: N.lt(U32.to_nat(i), k)) ->
    N.lt(P.offset(U32.shrn(n, 2n), i), U32.to_nat(n)):
  avail(n, i, (%Equal.sym(Nat, U32.to_nat(U32.and(n, 3)), k, e) : N.lt(U32.to_nat(i), _); lt))

def partial(k: Nat, +t: A.Tree<U32>, +n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    +e: {U32.to_nat(U32.and(n, 3)) == k : Nat}, hk: N.lt(k, 4n)) -> span(k, t, n):
  match k:
    case 0n: {==}
    case 1n:
      +i = U32.shrn(n, 2n)
      step0(W.word(t, i), W.word(S.copy(n, t), i), P.byte(t, i, 0, n, lim, hu, fit, below(n, 0, 1n, e, {==}), {==}))
    case 2n:
      +i = U32.shrn(n, 2n)
      step1(W.word(t, i), W.word(S.copy(n, t), i), P.byte(t, i, 0, n, lim, hu, fit, below(n, 0, 2n, e, {==}), {==}),
        P.byte(t, i, 1, n, lim, hu, fit, below(n, 1, 2n, e, {==}), {==}))
    case 3n:
      +i = U32.shrn(n, 2n)
      step2(W.word(t, i), W.word(S.copy(n, t), i), P.byte(t, i, 0, n, lim, hu, fit, below(n, 0, 3n, e, {==}), {==}),
        P.byte(t, i, 1, n, lim, hu, fit, below(n, 1, 3n, e, {==}), {==}), P.byte(t, i, 2, n, lim, hu, fit, below(n, 2, 3n, e, {==}), {==}))
    case 4n+p:
      Empty.absurd(span(4n+p, t, n), over(p, hk))

def last(+t: A.Tree<U32>, +n: U32, +lim: Nat, hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) -> span(U32.to_nat(U32.and(n, 3)), t, n):
  partial(U32.to_nat(U32.and(n, 3)), t, n, lim, hu, fit, {==}, F.mask_lt(n, 2))

def eq_keep(+k: Nat, +a: U32, +b: U32, +n: U32, e: {U32.to_nat(n) == k : Nat}, ea: {H.sip.keep(a, n) == M.mask(k, a) : U32},
    eb: {H.sip.keep(b, n) == M.mask(k, b) : U32}, s: {Lane.lanes(k, a) == Lane.lanes(k, b) : String}) -> {H.sip.keep(a, n) == H.sip.keep(b, n) : U32}:
  %Equal.sym(U32, H.sip.keep(a, n), M.mask(k, a), ea) : {_ == H.sip.keep(b, n) : U32}
  %Equal.sym(U32, H.sip.keep(b, n), M.mask(k, b), eb) : {M.mask(k, a) == _ : U32}
  M.masked(k, a, b, s)

def keep(k: Nat, +n: U32, +a: U32, +b: U32, e: {U32.to_nat(n) == k : Nat}, h: N.lt(k, 4n),
    s: {Lane.lanes(k, a) == Lane.lanes(k, b) : String}) -> {H.sip.keep(a, n) == H.sip.keep(b, n) : U32}:
  match k:
    case 0n:
      %Equal.sym(U32, n, 0, L.u32_to_nat_inj(n, 0, e)) : {H.sip.keep(a, _) == H.sip.keep(b, _) : U32}
      eq_keep(0n, a, b, 0, {==}, M.keep0(a), M.keep0(b), s)
    case 1n:
      %Equal.sym(U32, n, 1, L.u32_to_nat_inj(n, 1, e)) : {H.sip.keep(a, _) == H.sip.keep(b, _) : U32}
      eq_keep(1n, a, b, 1, {==}, M.keep1(a), M.keep1(b), s)
    case 2n:
      %Equal.sym(U32, n, 2, L.u32_to_nat_inj(n, 2, e)) : {H.sip.keep(a, _) == H.sip.keep(b, _) : U32}
      eq_keep(2n, a, b, 2, {==}, M.keep2(a), M.keep2(b), s)
    case 3n:
      %Equal.sym(U32, n, 3, L.u32_to_nat_inj(n, 3, e)) : {H.sip.keep(a, _) == H.sip.keep(b, _) : U32}
      eq_keep(3n, a, b, 3, {==}, M.keep3(a), M.keep3(b), s)
    case 4n+p:
      Empty.absurd({H.sip.keep(a, n) == H.sip.keep(b, n) : U32}, over(p, h))
