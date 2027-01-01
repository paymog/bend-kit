import Base
import ./hash.bend as H
import ./fold-proof.bend as W
import ./slice-prefix-proof.bend as S
import ./prefix-fold-proof.bend as P
import ./prefix-layout-proof.bend as X
import ./prefix-tail-proof.bend as Q
import ./tail-mask-proof.bend as M
import ../bits/field-proof.bend as F
import ../lemmas/array.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def bool_and(a: Bool, b: Bool, c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def word_and(+d: Nat, +a: Word(d), +b: Word(d), +c: Word(d)) ->
    {Word.and(d, Word.and(d, a, b), c) == Word.and(d, a, Word.and(d, b, c)) : Word(d)}:
  match d:
    case 0n: {==}
    case 1n+ +p:
      match a b c:
        case WCon{+x, +xs} WCon{+y, +ys} WCon{+z, +zs}:
          %bool_and(x, y, z) : {WCon{Bool.and(Bool.and(x, y), z), Word.and(p, Word.and(p, xs, ys), zs)} == WCon{_, Word.and(p, xs, Word.and(p, ys, zs))} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), w => WCon{Bool.and(Bool.and(x, y), z), w}, Word.and(p, Word.and(p, xs, ys), zs), Word.and(p, xs, Word.and(p, ys, zs)), word_and(p, xs, ys, zs))

def and_assoc(+a: U32, +b: U32, +c: U32) -> {U32.and(U32.and(a, b), c) == U32.and(a, U32.and(b, c)) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.and(32n, x, y), z), Word.and(32n, x, Word.and(32n, y, z)), word_and(32n, x, y, z))

def rem(+n: U32) -> U32:
  U32.and(n, 7)

def idx(+n: U32) -> U32:
  U32.shln(U32.shrn(n, 3n), 1n)

def qword(+n: U32) -> U32:
  U32.shrn(n, 2n)

def small(+n: U32) -> U32:
  U32.and(n, 3)

def four(+n: U32) -> Bool:
  U32.is_ne(U32.and(n, 4), 0)

def lo(+k: U32) -> U32:
  U32.min(k, 4)

def hi(+k: U32) -> U32:
  Bool.pick(U32, U32.is_lt(4, k), U32.sub(k, 4), 0)

type Case<-r: U32> is Data:
  Low{tag: {U32.and(r, 4) == 0 : U32}, bit: {U32.shrn(r, 2n) == 0 : U32}, l: {lo(r) == U32.and(r, 3) : U32}, h: {hi(r) == 0 : U32}}
  High{tag: {U32.and(r, 4) == 4 : U32}, bit: {U32.shrn(r, 2n) == 1 : U32}, l: {lo(r) == 4 : U32}, h: {hi(r) == U32.and(r, 3) : U32}}

def eight(k: Nat, +r: U32, e: {U32.to_nat(r) == k : Nat}, fit: N.lt(k, 8n)) -> Case<r>:
  match k:
    case 0n: %Equal.sym(U32, r, 0, L.u32_to_nat_inj(r, 0, e)) : Case<_>; Low{{==}, {==}, {==}, {==}}
    case 1n: %Equal.sym(U32, r, 1, L.u32_to_nat_inj(r, 1, e)) : Case<_>; Low{{==}, {==}, {==}, {==}}
    case 2n: %Equal.sym(U32, r, 2, L.u32_to_nat_inj(r, 2, e)) : Case<_>; Low{{==}, {==}, {==}, {==}}
    case 3n: %Equal.sym(U32, r, 3, L.u32_to_nat_inj(r, 3, e)) : Case<_>; Low{{==}, {==}, {==}, {==}}
    case 4n: %Equal.sym(U32, r, 4, L.u32_to_nat_inj(r, 4, e)) : Case<_>; High{{==}, {==}, {==}, {==}}
    case 5n: %Equal.sym(U32, r, 5, L.u32_to_nat_inj(r, 5, e)) : Case<_>; High{{==}, {==}, {==}, {==}}
    case 6n: %Equal.sym(U32, r, 6, L.u32_to_nat_inj(r, 6, e)) : Case<_>; High{{==}, {==}, {==}, {==}}
    case 7n: %Equal.sym(U32, r, 7, L.u32_to_nat_inj(r, 7, e)) : Case<_>; High{{==}, {==}, {==}, {==}}
    case 8n+ +p:
      Empty.absurd(Case<r>, N.lt_irrefl(8n)(N.lt_of_le_of_lt(8n, Nat.add(8n, p), 8n, N.le_add_right(8n, p), fit)))

def cases(+n: U32) -> Case<rem(n)>:
  eight(U32.to_nat(rem(n)), rem(n), {==}, F.mask_lt(n, 3))

def low_count(+n: U32) -> {U32.and(rem(n), 3) == small(n) : U32}:
  and_assoc(n, 7, 3)

def tag_count(+n: U32) -> {U32.and(rem(n), 4) == U32.and(n, 4) : U32}:
  and_assoc(n, 7, 4)

def bit_count(+n: U32) -> {U32.shrn(rem(n), 2n) == U32.and(qword(n), 1) : U32}:
  X.shr_and(n, 2, 3, 1, {==})

def idx_small(+n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    e: {U32.shrn(rem(n), 2n) == 0 : U32}) -> {idx(n) == qword(n) : U32}:
  +i = U32.to_nat(idx(n))
  +b = U32.and(qword(n), 1)
  +bit = Equal.trans(U32, b, U32.shrn(rem(n), 2n), 0, Equal.sym(U32, U32.shrn(rem(n), 2n), b, bit_count(n)), e)
  L.u32_to_nat_inj(idx(n), qword(n),
    Equal.trans(Nat, i, Nat.add(i, U32.to_nat(b)), P.q(n),
      (%Equal.sym(U32, b, 0, bit) : {i == Nat.add(i, U32.to_nat(_)) : Nat}; Equal.sym(Nat, Nat.add(i, 0n), i, N.add_zero(i))), X.even(n, lim, hu, fit)))

def idx_room(+n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    e: {U32.shrn(rem(n), 2n) == 1 : U32}) -> {1n+U32.to_nat(idx(n)) == P.q(n) : Nat}:
  +i = U32.to_nat(idx(n))
  +b = U32.and(qword(n), 1)
  +bit = Equal.trans(U32, b, U32.shrn(rem(n), 2n), 1, Equal.sym(U32, U32.shrn(rem(n), 2n), b, bit_count(n)), e)
  %N.add_comm(i, 1n) : {_ == P.q(n) : Nat}
  %bit : {Nat.add(i, U32.to_nat(_)) == P.q(n) : Nat}
  X.even(n, lim, hu, fit)

def idx_large(+n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    +e: {1n+U32.to_nat(idx(n)) == P.q(n) : Nat}) -> {U32.add(idx(n), 1) == qword(n) : U32}:
  +i = idx(n)
  L.u32_to_nat_inj(U32.add(i, 1), qword(n), Equal.trans(Nat, U32.to_nat(U32.add(i, 1)), 1n+U32.to_nat(i), P.q(n),
    P.after_nat(n, i, 1, lim, hu, (%e : N.le(1n+U32.to_nat(i), _); N.le_refl(1n+U32.to_nat(i))), P.strict(n, lim, fit)), e))

def short_tag(+n: U32, e: {U32.and(rem(n), 4) == 0 : U32}) -> {four(n) == False{} : Bool}:
  %tag_count(n) : {U32.is_ne(_, 0) == False{} : Bool}
  %Equal.sym(U32, U32.and(rem(n), 4), 0, e) : {U32.is_ne(_, 0) == False{} : Bool}
  {==}

def long_tag(+n: U32, e: {U32.and(rem(n), 4) == 4 : U32}) -> {four(n) == True{} : Bool}:
  %tag_count(n) : {U32.is_ne(_, 0) == True{} : Bool}
  %Equal.sym(U32, U32.and(rem(n), 4), 4, e) : {U32.is_ne(_, 0) == True{} : Bool}
  {==}

def fold_at(+t: A.Tree<U32>, +n: U32, +i: U32, +acc: H.W64, +lim: Nat, hu: N.le(lim, L.pow2(32n)),
    fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim), e: {i == qword(n) : U32}) ->
    {H.tail(~H.W64, ~H.x64.byte, U32.to_nat(small(n)), W.word(t, i), acc) ==
      H.tail(~H.W64, ~H.x64.byte, U32.to_nat(small(n)), W.word(S.copy(n, t), i), acc) : H.W64}:
  %Equal.sym(U32, i, qword(n), e) :
    {H.tail(~H.W64, ~H.x64.byte, U32.to_nat(small(n)), W.word(t, _), acc) == H.tail(~H.W64, ~H.x64.byte, U32.to_nat(small(n)), W.word(S.copy(n, t), _), acc) : H.W64}
  M.fold(~H.W64, ~H.x64.byte, U32.to_nat(small(n)), W.word(t, qword(n)), W.word(S.copy(n, t), qword(n)), acc, Q.last(t, n, lim, hu, fit))

def complete(+t: A.Tree<U32>, +n: U32, +lim: Nat, hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    room: {1n+U32.to_nat(idx(n)) == P.q(n) : Nat}) -> {W.word(t, idx(n)) == W.word(S.copy(n, t), idx(n)) : U32}:
  +i = idx(n)
  P.word(t, i, n, lim, hu, fit, P.word_first(n, i, (%room : N.le(1n+U32.to_nat(i), _); N.le_refl(1n+U32.to_nat(i)))))

def xx_part(+t: A.Tree<U32>, +n: U32, +acc: H.W64, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    c: Case<rem(n)>) -> {H.x64.bytes(four(n), U32.to_nat(small(n)), acc, W.lane(t, idx(n))) ==
      H.x64.bytes(four(n), U32.to_nat(small(n)), acc, W.lane(S.copy(n, t), idx(n))) : H.W64}:
  match c:
    case Low{tag, bit, l, h}:
      +u = S.copy(n, t)
      +i = idx(n)
      +k = U32.to_nat(small(n))
      %Equal.sym(Bool, four(n), False{}, short_tag(n, tag)) :
        {H.x64.bytes(_, k, acc, W.lane(t, i)) == H.x64.bytes(_, k, acc, W.lane(u, i)) : H.W64}
      fold_at(t, n, i, acc, lim, hu, fit, idx_small(n, lim, hu, fit, bit))
    case High{tag, bit, l, h}:
      +u = S.copy(n, t)
      +i = idx(n)
      +k = U32.to_nat(small(n))
      %Equal.sym(Bool, four(n), True{}, long_tag(n, tag)) :
        {H.x64.bytes(_, k, acc, W.lane(t, i)) == H.x64.bytes(_, k, acc, W.lane(u, i)) : H.W64}
      +j = U32.add(i, 1)
      +room = idx_room(n, lim, hu, fit, bit)
      %complete(t, n, lim, hu, fit, room) : {H.tail(~H.W64, ~H.x64.byte, k, W.word(t, j), H.x64.four(acc, W.word(t, i))) ==
        H.tail(~H.W64, ~H.x64.byte, k, W.word(u, j), H.x64.four(acc, _)) : H.W64}
      fold_at(t, n, j, H.x64.four(acc, W.word(t, i)), lim, hu, fit, idx_large(n, lim, hu, fit, room))

def xx(+t: A.Tree<U32>, +n: U32, +acc: H.W64, +lim: Nat, hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    {H.x64.bytes(four(n), U32.to_nat(small(n)), acc, W.lane(t, idx(n))) ==
      H.x64.bytes(four(n), U32.to_nat(small(n)), acc, W.lane(S.copy(n, t), idx(n))) : H.W64}:
  xx_part(t, n, acc, lim, hu, fit, cases(n))

def masked_at(+t: A.Tree<U32>, +n: U32, +i: U32, +lim: Nat, hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    e: {i == qword(n) : U32}) ->
    {H.sip.keep(W.word(t, i), small(n)) == H.sip.keep(W.word(S.copy(n, t), i), small(n)) : U32}:
  %Equal.sym(U32, i, qword(n), e) : {H.sip.keep(W.word(t, _), small(n)) == H.sip.keep(W.word(S.copy(n, t), _), small(n)) : U32}
  Q.keep(U32.to_nat(small(n)), small(n), W.word(t, qword(n)), W.word(S.copy(n, t), qword(n)), {==}, F.mask_lt(n, 2), Q.last(t, n, lim, hu, fit))

def kept(+t: A.Tree<U32>, +n: U32) -> H.W64:
  +i = idx(n)
  H.W64{U32.or(H.sip.keep(W.word(t, U32.add(i, 1)), hi(rem(n))), U32.shln(U32.and(n, 255), 24n)),
    H.sip.keep(W.word(t, i), lo(rem(n)))}

def keep_left(+a: U32, +b: U32, +v: U32, +w: U32, +hi0: U32, +lo0: U32, +top: U32,
    e: {H.sip.keep(a, hi0) == H.sip.keep(b, hi0) : U32}, f: {H.sip.keep(v, lo0) == H.sip.keep(w, lo0) : U32}) ->
    {H.W64{U32.or(H.sip.keep(a, hi0), top), H.sip.keep(v, lo0)} == H.W64{U32.or(H.sip.keep(b, hi0), top), H.sip.keep(w, lo0)} : H.W64}:
  %e : {H.W64{U32.or(H.sip.keep(a, hi0), top), H.sip.keep(v, lo0)} == H.W64{U32.or(_, top), H.sip.keep(w, lo0)} : H.W64}
  %f : {H.W64{U32.or(H.sip.keep(a, hi0), top), H.sip.keep(v, lo0)} == H.W64{U32.or(H.sip.keep(a, hi0), top), _} : H.W64}
  {==}

def sip_part(+t: A.Tree<U32>, +n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    c: Case<rem(n)>) -> {kept(t, n) == kept(S.copy(n, t), n) : H.W64}:
  match c:
    case Low{tag, bit, l, h}:
      +u = S.copy(n, t)
      +i = idx(n)
      +j = U32.add(i, 1)
      +top = U32.shln(U32.and(n, 255), 24n)
      +r = rem(n)
      +a = W.word(t, j)
      +b = W.word(u, j)
      +v = W.word(t, i)
      +w = W.word(u, i)
      %Equal.sym(U32, hi(r), 0, h) : {H.W64{U32.or(H.sip.keep(a, _), top), H.sip.keep(v, lo(r))} ==
        H.W64{U32.or(H.sip.keep(b, _), top), H.sip.keep(w, lo(r))} : H.W64}
      %Equal.sym(U32, lo(r), small(n), Equal.trans(U32, lo(r), U32.and(r, 3), small(n), l, low_count(n))) :
        {H.W64{U32.or(H.sip.keep(a, 0), top), H.sip.keep(v, _)} == H.W64{U32.or(H.sip.keep(b, 0), top), H.sip.keep(w, _)} : H.W64}
      keep_left(a, b, v, w, 0, small(n), top, Q.keep(0n, 0, a, b, {==}, {==}, {==}),
        masked_at(t, n, i, lim, hu, fit, idx_small(n, lim, hu, fit, bit)))
    case High{tag, bit, l, h}:
      +u = S.copy(n, t)
      +i = idx(n)
      +j = U32.add(i, 1)
      +top = U32.shln(U32.and(n, 255), 24n)
      +r = rem(n)
      +a = W.word(t, j)
      +b = W.word(u, j)
      +v = W.word(t, i)
      +w = W.word(u, i)
      %Equal.sym(U32, hi(r), small(n), Equal.trans(U32, hi(r), U32.and(r, 3), small(n), h, low_count(n))) :
        {H.W64{U32.or(H.sip.keep(a, _), top), H.sip.keep(v, lo(r))} == H.W64{U32.or(H.sip.keep(b, _), top), H.sip.keep(w, lo(r))} : H.W64}
      %Equal.sym(U32, lo(r), 4, l) :
        {H.W64{U32.or(H.sip.keep(a, small(n)), top), H.sip.keep(v, _)} == H.W64{U32.or(H.sip.keep(b, small(n)), top), H.sip.keep(w, _)} : H.W64}
      +room = idx_room(n, lim, hu, fit, bit)
      keep_left(a, b, v, w, small(n), 4, top, masked_at(t, n, j, lim, hu, fit, idx_large(n, lim, hu, fit, room)),
        complete(t, n, lim, hu, fit, room))

def sip(+t: A.Tree<U32>, +n: U32, +lim: Nat, hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    {kept(t, n) == kept(S.copy(n, t), n) : H.W64}:
  sip_part(t, n, lim, hu, fit, cases(n))
