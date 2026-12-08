import Base
import ./model.bend as Model
import ./plan-proof.bend as P
import ./walk-lemmas.bend as WL
import ./cursor-proof.bend as C
import ./head-proof.bend as HP
import ./writer-proof.bend as Writer
import ./hubcopy-proof.bend as Hub
import ../bytes/bytes.bend as L
import ../bytes/append-proof.bend as Packed
import ../bytes/slice-proof.bend as Slice
import ../bytes/canonical-model.bend as BM
import ../bytes/lane-proof.bend as Lane
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/ops-proof.bend as Ops
import ../bytes/copy-model.bend as Copy
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Reading the input
# -----------------

# Dropping k bytes, short of the end, leaves byte k first.
def drop.cons(k: Nat, s: String, h: MNat.lt(k, String.length(s))) -> {Lane.drop_s(k, s) == SCon{Chr{BM.byte_at(s, k)}, Lane.drop_s(1n+k, s)} : String}:
  match k s:
    case _ SNil{}:
      Empty.absurd({Lane.drop_s(k, SNil{}) == SCon{Chr{BM.byte_at(SNil{}, k)}, Lane.drop_s(1n+k, SNil{})} : String}, MNat.lt_zero(k)(h))
    case 0n SCon{Chr{c}, t}:
      {==}
    case 1n+p SCon{Chr{c}, t}:
      drop.cons(p, t, h)

def head.of(+c: U32, +rt: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +j: U32, +cur: C.Cur(c <> rt, tr, n, j)) -> {Packed.peek(tr, j) == c : U32}:
  match cur:
    case Tuple{Tuple{h, more}, e}:
      h

# The bytes the cursor reads are the tree's lanes from its offset.
def window(+xs: List<&2, U32>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +j: U32, +D: Nat, +cur: C.Cur(List.append(&2, U32, xs, tail), tr, n, j),
  hs: BM.Shape3(D, tr), +hd: MNat.lt(D, 31n), +hcap: MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(D), 4n))) ->
  {BM.take_s(C.len(xs), Lane.drop_s(U32.to_nat(j), BM.bytes_of(tr))) == Model.byte.text(xs) : String}:
  match xs hs:
    case Nil{} _:
      {==}
    case +c <> +r Tuple{h1, Tuple{h2, h3}}:
      +J = U32.to_nat(j)
      +B = BM.bytes_of(tr)
      +rt = List.append(&2, U32, r, tail)
      +cap = Nat.mul(Lemmas.pow2(D), 4n)
      +hJ : MNat.lt(J, cap) = MNat.lt_of_lt_of_le(J, U32.to_nat(n), cap, C.lt.of.end(j, n, C.len(rt), C.cur.len(c <> rt, tr, n, j, cur)), hcap)
      +hl : MNat.lt(J, String.length(B)) = (%Equal.sym(Nat, String.length(B), cap, BM.len_bytes(D, tr, h1)) : MNat.lt(J, _); hJ)
      +hpk : {Packed.peek(tr, j) == BM.byte_at(B, J) : U32} = BM.peek_bytes(D, tr, j, Nat.is_lt(J, BM.half_bytes(D)), {==}, BM.triple(D, tr, h2), hd, hJ)
      +eat : {BM.byte_at(B, J) == c : U32} = Equal.trans(U32, BM.byte_at(B, J), Packed.peek(tr, j), c, Equal.sym(U32, Packed.peek(tr, j), BM.byte_at(B, J), hpk), head.of(c, rt, tr, n, j, cur))
      +ed : {Lane.drop_s(J, B) == SCon{Chr{c}, Lane.drop_s(1n+J, B)} : String} = (%eat : {Lane.drop_s(J, B) == SCon{Chr{_}, Lane.drop_s(1n+J, B)} : String}; drop.cons(J, B, hl))
      %Equal.sym(String, Lane.drop_s(J, B), SCon{Chr{c}, Lane.drop_s(1n+J, B)}, ed) : {BM.take_s(1n+C.len(r), _) == Model.byte.text(xs) : String}
      %C.next.nat(c, rt, tr, n, j, cur) : {SCon{Chr{c}, BM.take_s(C.len(r), Lane.drop_s(_, B))} == Model.byte.text(xs) : String}
      Equal.cong(String, String, s => SCon{Chr{c}, s}, BM.take_s(C.len(r), Lane.drop_s(U32.to_nat(U32.add(j, 1)), B)), Model.byte.text(r),
        window(r, tail, tr, n, U32.add(j, 1), D, C.cur.next(c, rt, tr, n, j, cur), BM.triple(D, tr, h3), hd, hcap))

# The slice of a payload
# ----------------------

def min.pick(c: Bool, +a: U32, +b: U32, +ec: {U32.is_lt(a, b) == c : Bool}, h: MNat.le(U32.to_nat(a), U32.to_nat(b))) -> {Bool.pick(U32, c, a, b) == a : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      +nl : {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool} = Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), False{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Lemmas.u32_is_lt_nat(a, b)), ec)
      Lemmas.u32_to_nat_inj(b, a, MNat.le_antisymm(U32.to_nat(b), U32.to_nat(a), MNat.le_of_not_lt(U32.to_nat(a), U32.to_nat(b), nl), h))

def min.left(+a: U32, +b: U32, h: MNat.le(U32.to_nat(a), U32.to_nat(b))) -> {U32.min(a, b) == a : U32}:
  match a b:
    case U32{+x} U32{+y}:
      min.pick(U32.is_lt(U32{x}, U32{y}), U32{x}, U32{y}, {==}, h)

def lfst(b: L.Bytes) -> U32:
  L.Bytes{+l, a} = b
  l

def lsnd(b: L.Bytes) -> Array<U32>:
  L.Bytes{l, a} = b
  a

# Bytes.slice copies a payload of a canonical input into its packed bytes.
def slice.pack(+xs: List<&2, U32>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +j: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +fit: P.Fits(xs, limit),
  +cj: C.Cur(List.append(&2, U32, xs, tail), tr, n, j), +canon: {L.canonical(L.Bytes{n, Tree.reify(U32, tr)}) == True{} : Bool}, +lim: Nat, +hu2: MNat.le(lim, Lemmas.pow2(32n)), +hn: MNat.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
  {Bytes.slice(Bytes.Bytes{n, Tree.reify(U32, tr)}, j, P.blen(xs)) == (Bytes.Bytes{n, Tree.reify(U32, tr)}, Model.pack(xs)) : Bytes.Bytes & Bytes.Bytes}:
  +bl = P.blen(xs)
  +S = Model.byte.text(xs)
  +sc = Slice.slice_count(j, bl, n)
  +st = Slice.slice_tree(j, bl, n, tr)
  +D = L.depth(L.words(n))
  +N = U32.to_nat(n)
  +J = U32.to_nat(j)
  +B = BM.bytes_of(tr)
  +K = C.len(xs)
  +hc = BM.and_right(U32.is_le(n, 4294967292), L.canonical.go(D, Tree.reify(U32, tr), n), canon)
  +ebl : {U32.to_nat(bl) == K : Nat} = WL.blen.nat(xs, limit, fit, hu)
  +hjk : MNat.le(Nat.add(J, K), N) = HP.fits.of.cur(xs, tail, tr, n, j, cj)
  +hjn : MNat.le(J, N) = MNat.le_trans(J, Nat.add(J, K), N, MNat.le_add_right(J, K), hjk)
  +ej : {U32.min(j, n) == j : U32} = min.left(j, n, hjn)
  +esub : {U32.to_nat(U32.sub(n, j)) == Nat.sub(N, J) : Nat} = Lemmas.u32_sub_nat(n, j, hjn)
  +hk : MNat.le(K, Nat.sub(N, J)) = Copy.le_sub_of_add_le(J, K, N, hjk)
  +esc : {sc == bl : U32} = (
    %Equal.sym(U32, U32.min(j, n), j, ej) : {U32.min(bl, U32.sub(n, _)) == bl : U32}
    min.left(bl, U32.sub(n, j), (%Equal.sym(Nat, U32.to_nat(bl), K, ebl) : MNat.le(_, U32.to_nat(U32.sub(n, j))); %Equal.sym(Nat, U32.to_nat(U32.sub(n, j)), Nat.sub(N, J), esub) : MNat.le(K, _); hk)))
  +hsc : MNat.lt(Nat.add(U32.to_nat(sc), 3n), limit) = (
    %Equal.sym(U32, sc, bl, esc) : MNat.lt(Nat.add(U32.to_nat(_), 3n), limit)
    %Equal.sym(Nat, U32.to_nat(bl), K, ebl) : MNat.lt(Nat.add(_, 3n), limit)
    %WL.text.len(xs) : MNat.lt(Nat.add(_, 3n), limit)
    fit)
  +hcan : {L.canonical(L.Bytes{sc, Tree.reify(U32, st)}) == True{} : Bool} = Slice.slice_canonical.tree(n, tr, j, bl, canon, lim, hn, hu2)
  +str_in : {L.to_string(L.Bytes{n, Tree.reify(U32, tr)}) == BM.take_s(N, B) : String} = Ops.str_tree(n, tr, Reverse.shape_of_canon(D, tr, n, hc), lim, hn, hu2)
  +win : {BM.take_s(K, Lane.drop_s(J, B)) == S : String} = window(xs, tail, tr, n, j, D, cj, BM.triple(D, tr, Reverse.shape_of_canon(D, tr, n, hc)), Reverse.depth_of(n, lim, hn, hu2), Reverse.cap_of(n, lim, hn, hu2))
  +estr : {L.to_string(L.Bytes{sc, Tree.reify(U32, st)}) == S : String} = (
    %Equal.sym(String, L.to_string(L.Bytes{sc, Tree.reify(U32, st)}), String.take(String.drop(L.to_string(L.Bytes{n, Tree.reify(U32, tr)}), J), U32.to_nat(bl)), Slice.slice_str.tree(n, tr, j, bl, canon, lim, hn, hu2)) : {_ == S : String}
    %Equal.sym(String, L.to_string(L.Bytes{n, Tree.reify(U32, tr)}), BM.take_s(N, B), str_in) : {String.take(String.drop(_, J), U32.to_nat(bl)) == S : String}
    %Equal.sym(String, String.take(String.drop(BM.take_s(N, B), J), U32.to_nat(bl)), BM.take_s(U32.to_nat(bl), Lane.drop_s(J, BM.take_s(N, B))), Slice.window_bridge(BM.take_s(N, B), J, U32.to_nat(bl))) : {_ == S : String}
    %Equal.sym(String, BM.take_s(U32.to_nat(bl), Lane.drop_s(J, BM.take_s(N, B))), BM.take_s(U32.to_nat(bl), Lane.drop_s(J, B)), Slice.window_prefix(J, U32.to_nat(bl), N, B, (%Equal.sym(Nat, U32.to_nat(bl), K, ebl) : MNat.le(Nat.add(J, _), N); hjk))) : {_ == S : String}
    %Equal.sym(Nat, U32.to_nat(bl), K, ebl) : {BM.take_s(_, Lane.drop_s(J, B)) == S : String}
    win)
  +rev : {L.from_string(L.to_string(L.Bytes{sc, Tree.reify(U32, st)})) == L.Bytes{sc, Tree.reify(U32, st)} : L.Bytes} = Reverse.reverse(sc, Tree.reify(U32, st), hcan, limit, hsc, hu)
  +lb : {L.Bytes{sc, Tree.reify(U32, st)} == L.Bytes{L.count(S, 0), Tree.reify(U32, Packed.from_string(S))} : L.Bytes} = (
    %rev : {_ == L.Bytes{L.count(S, 0), Tree.reify(U32, Packed.from_string(S))} : L.Bytes}
    %Equal.sym(String, L.to_string(L.Bytes{sc, Tree.reify(U32, st)}), S, estr) : {L.from_string(_) == L.Bytes{L.count(S, 0), Tree.reify(U32, Packed.from_string(S))} : L.Bytes}
    Packed.from_bridge(S))
  +elen : {sc == L.count(S, 0) : U32} = Equal.cong(L.Bytes, U32, x => lfst(x), L.Bytes{sc, Tree.reify(U32, st)}, L.Bytes{L.count(S, 0), Tree.reify(U32, Packed.from_string(S))}, lb)
  +earr : {Tree.reify(U32, st) == Tree.reify(U32, Packed.from_string(S)) : Array<U32>} = Equal.cong(L.Bytes, Array<U32>, x => lsnd(x), L.Bytes{sc, Tree.reify(U32, st)}, L.Bytes{L.count(S, 0), Tree.reify(U32, Packed.from_string(S))}, lb)
  -Bin = {Bytes.Bytes{n, Tree.reify(U32, tr)} : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bin, j, bl), (Bin, Bytes.Bytes{sc, Tree.reify(U32, st)}), Hub.slice_bridge(n, tr, j, bl)) : {_ == (Bin, Model.pack(xs)) : Bytes.Bytes & Bytes.Bytes}
  %Writer.canonical(S) : {(Bin, Bytes.Bytes{sc, Tree.reify(U32, st)}) == (Bin, _) : Bytes.Bytes & Bytes.Bytes}
  %Equal.sym(U32, sc, L.count(S, 0), elen) : {(Bin, Bytes.Bytes{_, Tree.reify(U32, st)}) == (Bin, Bytes.Bytes{L.count(S, 0), Tree.reify(U32, Packed.from_string(S))}) : Bytes.Bytes & Bytes.Bytes}
  %Equal.sym(Array<U32>, Tree.reify(U32, st), Tree.reify(U32, Packed.from_string(S)), earr) : {(Bin, Bytes.Bytes{L.count(S, 0), _}) == (Bin, Bytes.Bytes{L.count(S, 0), Tree.reify(U32, Packed.from_string(S))}) : Bytes.Bytes & Bytes.Bytes}
  {==}

# canonical's len <= 4294967292 test gives the U32 bound. The wrapped constant
# stays behind variables so the checker never expands 2^32.
def fits.at(+n: U32, +m: U32, +big: Nat, e: {U32.to_nat(m) == Nat.sub(big, U32.to_nat(4)) : Nat}, h4: MNat.le(U32.to_nat(4), big), h: {U32.is_le(n, m) == True{} : Bool}) -> MNat.lt(Nat.add(U32.to_nat(n), 3n), big):
  +nn = U32.to_nat(n)
  +hs : MNat.le(nn, U32.to_nat(m)) = Equal.trans(Bool, Nat.is_le(nn, U32.to_nat(m)), U32.is_le(n, m), True{}, Equal.sym(Bool, U32.is_le(n, m), Nat.is_le(nn, U32.to_nat(m)), Lemmas.u32_is_le_nat(n, m)), h)
  +hs2 : MNat.le(nn, Nat.sub(big, U32.to_nat(4))) = (%e : MNat.le(nn, _); hs)
  +h6 : MNat.le(Nat.add(nn, 4n), big) = (%MNat.sub_add_cancel(big, 4n, h4) : MNat.le(Nat.add(nn, 4n), _); MNat.add_le_add_right(nn, Nat.sub(big, 4n), 4n, hs2))
  +h7 : MNat.le(1n+Nat.add(nn, 3n), big) = (%MNat.add_succ(nn, 3n) : MNat.le(_, big); h6)
  MNat.lt_of_succ_le(Nat.add(nn, 3n), big, h7)

def zero.le(+a: Nat, +P: Nat, h: MNat.le(a, P)) -> MNat.le(a, Nat.add(U32.to_nat(0), P)):
  h

def zero.back(+a: Nat, +P: Nat, h: MNat.lt(a, Nat.add(U32.to_nat(0), P))) -> MNat.lt(a, P):
  h

def fits.of(+n: U32, h: {U32.is_le(n, 4294967292) == True{} : Bool}) -> MNat.lt(Nat.add(U32.to_nat(n), 3n), Lemmas.pow2(32n)):
  +P = Lemmas.pow2(32n)
  +big = Nat.add(U32.to_nat(0), P)
  zero.back(Nat.add(U32.to_nat(n), 3n), P, fits.at(n, U32.sub(0, 4), big, Lemmas.u32_sub_wrap(0, 4, {==}), zero.le(U32.to_nat(4), P, MNat.le_of_lt(U32.to_nat(4), P, Lemmas.u32_to_nat_lt(4))), h))

# The cursor's input is canonical, so the slice at j is the payload.
def slice.cur.of(+xs: List<&2, U32>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +j: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +fit: P.Fits(xs, limit),
  +cj: C.Cur(List.append(&2, U32, xs, tail), tr, n, j), +canon: C.Canon(tr, n)) ->
  {Bytes.slice(Bytes.Bytes{n, Tree.reify(U32, tr)}, j, P.blen(xs)) == (Bytes.Bytes{n, Tree.reify(U32, tr)}, Model.pack(xs)) : Bytes.Bytes & Bytes.Bytes}:
  +hle = BM.and_left(U32.is_le(n, 4294967292), L.canonical.go(L.depth(L.words(n)), Tree.reify(U32, tr), n), canon)
  slice.pack(xs, tail, tr, n, j, limit, hu, fit, cj, canon, Lemmas.pow2(32n), MNat.le_refl(Lemmas.pow2(32n)), fits.of(n, hle))

def slice.cur(+xs: List<&2, U32>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +j: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +fit: P.Fits(xs, limit),
  +cj: C.Cur(List.append(&2, U32, xs, tail), tr, n, j)) ->
  {Bytes.slice(Bytes.Bytes{n, Tree.reify(U32, tr)}, j, P.blen(xs)) == (Bytes.Bytes{n, Tree.reify(U32, tr)}, Model.pack(xs)) : Bytes.Bytes & Bytes.Bytes}:
  slice.cur.of(xs, tail, tr, n, j, limit, hu, fit, cj, C.canon(List.append(&2, U32, xs, tail), tr, n, j, cj))
