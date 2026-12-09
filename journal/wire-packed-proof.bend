import Base
import ./cursor-proof.bend as C
import ./wire-model.bend as W
import ./wire-proof.bend as P
import ./wire-body-proof.bend as Body
import ../bytes/append-proof.bend as Packed
import ../bytes/b64rt-proof.bend as RT
import ../bytes/canonical-model.bend as Model
import ../bytes/ops-proof.bend as Ops
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/list.bend as ListProof

def Canon(+len: U32, +t: Tree.Tree<U32>) -> Data:
  {Local.canonical(Local.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}

def LocalText(+len: U32, +t: Tree.Tree<U32>) -> String:
  Model.take_s(U32.to_nat(len), Model.bytes_of(t))

def data(+len: U32, +t: Tree.Tree<U32>) -> List<&2, U32>:
  P.codes(Packed.to_string(len, t))

def suffix(+len: U32, +t: Tree.Tree<U32>, pos: U32) -> List<&2, U32>:
  W.drop(data(len, t), U32.to_nat(pos))

def text(+len: U32, +t: Tree.Tree<U32>, hc: Canon(len, t), +limit: Nat,
    hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n))) ->
    {Packed.to_string(len, t) == LocalText(len, t) : String}:
  +d = Local.depth(Local.words(len))
  +h = Model.and_right(U32.is_le(len, 4294967292), Local.canonical.go(d, Tree.reify(U32, t), len), hc)
  s = Reverse.shape_of_canon(d, t, len, h)
  %Packed.to_bridge(len, t) : {_ == LocalText(len, t) : String}
  Ops.str_tree(len, t, s, limit, hn, hu)

def take_length(n: Nat, +s: String, h: N.le(n, String.length(s))) -> {String.length(Model.take_s(n, s)) == n : Nat}:
  match n s:
    case 0n SNil{}:
      {==}
    case 0n SCon{c, t}:
      {==}
    case 1n+p SNil{}:
      Empty.absurd({String.length(Model.take_s(1n+p, SNil{})) == 1n+p : Nat}, B.false_ne_true(h))
    case 1n+ +p SCon{c, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, String.length(Model.take_s(p, t)), p, take_length(p, t, h))

def local_length(+len: U32, +t: Tree.Tree<U32>, hc: Canon(len, t), +limit: Nat,
    +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {String.length(LocalText(len, t)) == U32.to_nat(len) : Nat}:
  +d = Local.depth(Local.words(len))
  +p = Nat.mul(L.pow2(d), 4n)
  +h = Model.and_right(U32.is_le(len, 4294967292), Local.canonical.go(d, Tree.reify(U32, t), len), hc)
  sh = Reverse.shape_of_canon(d, t, len, h)
  take_length(U32.to_nat(len), Model.bytes_of(t), (
    %Equal.sym(Nat, String.length(Model.bytes_of(t)), p, Model.len_bytes(d, t, sh)) : N.le(U32.to_nat(len), _)
    Reverse.cap_of(len, limit, hn, hu)))

def suffix_length(+s: String, +n: Nat, +p: Nat, e: {String.length(s) == n : Nat}) ->
    {W.len(W.drop(P.codes(s), p)) == Nat.sub(n, p) : Nat}:
  %e : {W.len(W.drop(P.codes(s), p)) == Nat.sub(_, p) : Nat}
  %P.codes_length(s) : {W.len(W.drop(P.codes(s), p)) == Nat.sub(_, p) : Nat}
  Body.drop_length(p, P.codes(s))

def byte(+len: U32, +t: Tree.Tree<U32>, +i: U32, +k: Nat, en: {U32.to_nat(i) == k : Nat}, +inside: N.lt(k, U32.to_nat(len)),
    hc: Canon(len, t), +limit: Nat, hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n))) ->
    {Packed.peek(t, i) == Model.byte_at(LocalText(len, t), k) : U32}:
  %Equal.sym(U32, Model.byte_at(LocalText(len, t), k), Model.byte_at(Model.bytes_of(t), k), Model.byte_at_take(U32.to_nat(len), Model.bytes_of(t), k, inside)) : {Packed.peek(t, i) == _ : U32}
  RT.pk(len, t, hc, i, k, en, inside, limit, hn, hu)

def drop_byte(k: Nat, +s: String, h: N.lt(k, String.length(s))) ->
    {W.drop(P.codes(s), k) == Con{Model.byte_at(s, k), W.drop(P.codes(s), 1n+k)} : List<&2, U32>}:
  match k s:
    case 0n SNil{}:
      Empty.absurd({W.drop(P.codes(SNil{}), 0n) == Con{Model.byte_at(SNil{}, 0n), W.drop(P.codes(SNil{}), 1n)} : List<&2, U32>}, B.false_ne_true(h))
    case 0n SCon{Chr{+c}, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, xs => Con{c, xs}, P.codes(t), W.drop(P.codes(t), 0n), ListProof.drop_zero_sym(&2, U32, P.codes(t)))
    case 1n+p SNil{}:
      Empty.absurd({W.drop(P.codes(SNil{}), 1n+p) == Con{Model.byte_at(SNil{}, 1n+p), W.drop(P.codes(SNil{}), 2n+p)} : List<&2, U32>}, B.false_ne_true(h))
    case 1n+p SCon{Chr{c}, t}:
      drop_byte(p, t, h)

def byte_lt(+p: Nat, +k: Nat, +n: Nat, h: N.le(4n+p, n), hk: N.le(k, 3n)) -> N.lt(Nat.add(k, p), n):
  N.lt_of_lt_of_le(Nat.add(k, p), 4n+p, n, N.add_lt_add_right(k, 4n, p, N.lt_of_le_of_lt(k, 3n, 4n, hk, {==})), h)

def field_text(+s: String, +k: Nat, +h: N.le(4n+k, String.length(s))) ->
    {W.field(W.drop(P.codes(s), k)) == W.word(Model.byte_at(s, k), Model.byte_at(s, 1n+k), Model.byte_at(s, 2n+k), Model.byte_at(s, 3n+k)) : U32}:
  +xs = P.codes(s)
  +a = Model.byte_at(s, k)
  +b = Model.byte_at(s, 1n+k)
  +c = Model.byte_at(s, 2n+k)
  +d = Model.byte_at(s, 3n+k)
  +n = String.length(s)
  %Equal.sym(List<&2, U32>, W.drop(xs, k), Con{a, W.drop(xs, 1n+k)}, drop_byte(k, s, byte_lt(k, 0n, n, h, {==}))) : {W.field(_) == W.word(a, b, c, d) : U32}
  %Equal.sym(List<&2, U32>, W.drop(xs, 1n+k), Con{b, W.drop(xs, 2n+k)}, drop_byte(1n+k, s, byte_lt(k, 1n, n, h, {==}))) : {W.field(Con{a, _}) == W.word(a, b, c, d) : U32}
  %Equal.sym(List<&2, U32>, W.drop(xs, 2n+k), Con{c, W.drop(xs, 3n+k)}, drop_byte(2n+k, s, byte_lt(k, 2n, n, h, {==}))) : {W.field(Con{a, Con{b, _}}) == W.word(a, b, c, d) : U32}
  %Equal.sym(List<&2, U32>, W.drop(xs, 3n+k), Con{d, W.drop(xs, 4n+k)}, drop_byte(3n+k, s, byte_lt(k, 3n, n, h, {==}))) : {W.field(Con{a, Con{b, Con{c, _}}}) == W.word(a, b, c, d) : U32}
  {==}

def prev(+i: U32, +p: Nat, +e: {U32.to_nat(i) == 1n+p : Nat}) -> {U32.to_nat(U32.sub(i, 1)) == p : Nat}:
  +h : N.le(1n, U32.to_nat(i)) = (%Equal.sym(Nat, U32.to_nat(i), 1n+p, e) : N.le(1n, _); N.le_add_right(1n, p))
  %Equal.sym(Nat, U32.to_nat(U32.sub(i, 1)), Nat.sub(U32.to_nat(i), 1n), L.u32_sub_nat(i, 1, h)) : {_ == p : Nat}
  %Equal.sym(Nat, U32.to_nat(i), 1n+p, e) : {Nat.sub(_, 1n) == p : Nat}
  N.sub_zero(p)

def read_word(+len: U32, +t: Tree.Tree<U32>, +i: U32, +hc: Canon(len, t), +limit: Nat,
    +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)), +fit: N.le(4n+U32.to_nat(i), U32.to_nat(len))) ->
    {C.word(t, i) == W.field(W.drop(data(len, t), U32.to_nat(i))) : U32}:
  +p = U32.to_nat(i)
  +n = U32.to_nat(len)
  +i4 = U32.add(i, 4)
  +i3 = U32.sub(i4, 1)
  +i2 = U32.sub(i3, 1)
  +i1 = U32.sub(i2, 1)
  +i0 = U32.sub(i1, 1)
  +end = N.lt_of_le_of_lt(4n+p, Nat.add(n, 3n), limit,
    N.le_trans(4n+p, n, Nat.add(n, 3n), fit, N.le_add_right(n, 3n)), hn)
  +e4 : {U32.to_nat(i4) == 4n+p : Nat} = (
    %Packed.advance_index(i, 4, limit, end, hu) : {U32.to_nat(_) == 4n+p : Nat}
    Packed.advance_nat(4n, i, limit, hu, end))
  +e3 = prev(i4, 3n+p, e4)
  +e2 = prev(i3, 2n+p, e3)
  +e1 = prev(i2, 1n+p, e2)
  +e0 = prev(i1, p, e1)
  +s = LocalText(len, t)
  +a = Model.byte_at(s, p)
  +b = Model.byte_at(s, 1n+p)
  +c = Model.byte_at(s, 2n+p)
  +d = Model.byte_at(s, 3n+p)
  %Equal.sym(String, Packed.to_string(len, t), s, text(len, t, hc, limit, hn, hu)) : {C.word(t, i) == W.field(W.drop(P.codes(_), p)) : U32}
  +sl = local_length(len, t, hc, limit, hn, hu)
  +within : N.le(4n+p, String.length(s)) = (
    %Equal.sym(Nat, String.length(s), n, sl) : N.le(4n+p, _)
    fit)
  %Equal.sym(U32, W.field(W.drop(P.codes(s), p)), W.word(a, b, c, d), field_text(s, p, within)) : {C.word(t, i) == _ : U32}
  %Equal.sym(U32, Packed.peek(t, i0), a, byte(len, t, i0, p, e0, byte_lt(p, 0n, n, fit, {==}), hc, limit, hn, hu)) : {W.word(_, Packed.peek(t, i1), Packed.peek(t, i2), Packed.peek(t, i3)) == W.word(a, b, c, d) : U32}
  %Equal.sym(U32, Packed.peek(t, i1), b, byte(len, t, i1, 1n+p, e1, byte_lt(p, 1n, n, fit, {==}), hc, limit, hn, hu)) : {W.word(a, _, Packed.peek(t, i2), Packed.peek(t, i3)) == W.word(a, b, c, d) : U32}
  %Equal.sym(U32, Packed.peek(t, i2), c, byte(len, t, i2, 2n+p, e2, byte_lt(p, 2n, n, fit, {==}), hc, limit, hn, hu)) : {W.word(a, b, _, Packed.peek(t, i3)) == W.word(a, b, c, d) : U32}
  %Equal.sym(U32, Packed.peek(t, i3), d, byte(len, t, i3, 3n+p, e3, byte_lt(p, 3n, n, fit, {==}), hc, limit, hn, hu)) : {W.word(a, b, c, _) == W.word(a, b, c, d) : U32}
  {==}
