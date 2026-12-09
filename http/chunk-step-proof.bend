# Each packed transition consumes the same prefix as the string decoder.
import Base
import ./pure.bend as Http
import ./packed-chunk-proof.bend as Bulk
import ./chunk-view-proof.bend as View
import ./chunk-run-proof.bend as Run
import ../bytes/bytes.bend as Local
import ../bytes/search-proof.bend as Search
import ../bytes/append-proof.bend as Packed
import ../bytes/copy-model.bend as Copy
import ../bytes/from-pad-proof.bend as Pad
import ../bytes/canonical-model.bend as Model
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../bits/array-proof.bend as Bound
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def at_byte(+len: U32, +t: Tree.Tree<U32>, +i: U32,
    +canonical: {Local.canonical(Local.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat,
    +size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +h: MNat.lt(U32.to_nat(i), U32.to_nat(len))) ->
    {View.suffix(len, t, i) == SCon{Chr{Packed.peek(t, i)}, View.suffix(len, t, U32.add(i, 1))} : String}:
  +d = Local.depth(Local.words(len))
  +shape = Local.canonical.go(d, Tree.reify(U32, t), len)
  +check = Model.and_right(U32.is_le(len, 4294967292), shape, canonical)
  +s = Search.visible(len, t)
  +j = U32.to_nat(i)
  +n = U32.to_nat(len)
  +el = View.inside_len(len, t, canonical, limit, size, fits)
  +in_s : MNat.lt(j, String.length(s)) = (%Equal.sym(Nat, String.length(s), n, el) : MNat.lt(j, _); h)
  +e = Search.index(len, t, i, Reverse.shape_of_canon(d, t, len, check), limit, size, fits, h)
  +inc = Packed.add_one_nat(i, MNat.lt_of_le_of_lt(1n+j, n, Lemmas.pow2(32n), MNat.succ_le_of_lt(j, n, h), Lemmas.u32_to_nat_lt(len)))
  %Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+j, inc) :
    {Lane.drop_s(j, s) == SCon{Chr{Packed.peek(t, i)}, Lane.drop_s(_, s)} : String}
  %Equal.sym(U32, Packed.peek(t, i), Model.byte_at(s, j), e) :
    {Lane.drop_s(j, s) == SCon{Chr{_}, Lane.drop_s(1n+j, s)} : String}
  Copy.drop_byte(j, s, in_s)

def run_window(+len: U32, +t: Tree.Tree<U32>, +i: U32, +m: U32, +k: U32, -parts: List<&1, Bytes.Bytes>,
    +canonical: {Local.canonical(Local.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat,
    +size: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +within: MNat.le(U32.to_nat(i), U32.to_nat(len)),
    +em: {U32.to_nat(U32.add(i, m)) == Nat.add(U32.to_nat(i), U32.to_nat(m)) : Nat},
    room: MNat.le(U32.to_nat(m), U32.to_nat(U32.sub(len, i))),
    nonempty: MNat.lt(0n, U32.to_nat(m)), m_ok: MNat.le(U32.to_nat(m), U32.to_nat(k))) ->
    {View.pending(len, t, i, Http.DcData{k}, parts) ==
      View.pending(len, t, U32.add(i, m), Http.dc.data(k, m), Con{Bulk.slice(len, t, i, m), parts}) : Http.Dco}:
  +i0 = U32.to_nat(i)
  +m0 = U32.to_nat(m)
  +k0 = U32.to_nat(k)
  +s = Search.visible(len, t)
  +p = View.suffix(len, t, i)
  +take = Model.take_s(m0, p)
  +drop = Lane.drop_s(m0, p)
  -out = Bulk.slice(len, t, i, m)
  +d = Nat.sub(k0, m0)
  +st = Http.dc.data(k, m)
  -r = View.body_rev(parts)
  +el = View.inside_len(len, t, canonical, limit, size, fits)
  +len_p = View.tail_len(len, i, s, el, within)
  +len_m = Model.length_take(m0, p,
    (%Equal.sym(Nat, String.length(p), U32.to_nat(U32.sub(len, i)), len_p) : MNat.le(m0, _); room))
  +pos : MNat.lt(0n, String.length(take)) = (%Equal.sym(Nat, String.length(take), m0, len_m) : MNat.lt(0n, _); nonempty)
  +exact = Equal.sym(Nat, Nat.add(m0, d), k0,
    (%MNat.add_comm(d, m0) : {_ == k0 : Nat}; MNat.sub_add_cancel(k0, m0, m_ok)))
  %Model.take_drop(m0, p) :
    {Http.dc.feed(_, Http.DcData{k}, r) ==
      Http.dc.feed(View.suffix(len, t, U32.add(i, m)), st, String.reverse.go(Bytes.to_string(out), r)) : Http.Dco}
  %Equal.sym(Nat, U32.to_nat(U32.add(i, m)), Nat.add(i0, m0), em) :
    {Http.dc.feed(take ++ drop, Http.DcData{k}, r) ==
    Http.dc.feed(Lane.drop_s(_, s), st, String.reverse.go(Bytes.to_string(out), r)) : Http.Dco}
  %Equal.sym(String, Lane.drop_s(Nat.add(i0, m0), s), drop, Pad.drop_add(i0, m0, s)) :
    {Http.dc.feed(take ++ drop, Http.DcData{k}, r) == Http.dc.feed(_, st, String.reverse.go(Bytes.to_string(out), r)) : Http.Dco}
  %Equal.sym(String, Bytes.to_string(out), take, View.window(len, t, i, m, canonical, limit, size, fits)) :
    {Http.dc.feed(take ++ drop, Http.DcData{k}, r) == Http.dc.feed(drop, st, String.reverse.go(_, r)) : Http.Dco}
  Run.run_data(take, drop, r, k, m, d, pos, Equal.sym(Nat, String.length(take), m0, len_m), exact)

def pos_sub(a: Nat, b: Nat, h: MNat.lt(b, a)) -> MNat.lt(0n, Nat.sub(a, b)):
  match a b:
    case 0n _:
      Empty.absurd(MNat.lt(0n, Nat.sub(0n, b)), MNat.lt_zero(b)(h))
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      pos_sub(p, q, h)

def read_min(short: Bool, +k: U32, +r: U32, +e: {U32.is_lt(k, r) == short : Bool},
    kp: MNat.lt(0n, U32.to_nat(k)), rp: MNat.lt(0n, U32.to_nat(r))) ->
    MNat.lt(0n, U32.to_nat(U32.min(k, r))) & MNat.le(U32.to_nat(U32.min(k, r)), U32.to_nat(k)):
  match short:
    case True{}:
      %Equal.sym(U32, U32.min(k, r), k, Model.min_true(k, r, e)) :
        MNat.lt(0n, U32.to_nat(_)) & MNat.le(U32.to_nat(_), U32.to_nat(k))
      (kp, MNat.le_refl(U32.to_nat(k)))
    case False{}:
      %Equal.sym(U32, U32.min(k, r), r, Model.min_false(k, r, e)) :
        MNat.lt(0n, U32.to_nat(_)) & MNat.le(U32.to_nat(_), U32.to_nat(k))
      (rp, Bound.u32_ge_bound(k, r, e))

def step_offset(+len: U32, +i: U32, +m: U32,
    +h: MNat.le(U32.to_nat(i), U32.to_nat(len)), hm: MNat.le(U32.to_nat(m), U32.to_nat(U32.sub(len, i)))) ->
    MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(m)), U32.to_nat(len)):
  +l = U32.to_nat(len)
  +p = U32.to_nat(i)
  +n = U32.to_nat(m)
  +r = U32.to_nat(U32.sub(len, i))
  %MNat.add_sub_of_le(p, l, h) : MNat.le(Nat.add(p, n), _)
  %Lemmas.u32_sub_nat(len, i, h) : MNat.le(Nat.add(p, n), Nat.add(p, _))
  MNat.add_le_add_left(n, r, p, hm)

def progress(+f: Nat, +len: U32, +i: U32, +m: U32,
    +e: {U32.to_nat(U32.add(i, m)) == Nat.add(U32.to_nat(i), U32.to_nat(m)) : Nat},
    +pos: MNat.lt(0n, U32.to_nat(m)), budget: MNat.le(U32.to_nat(len), 1n+Nat.add(f, U32.to_nat(i)))) ->
    MNat.le(U32.to_nat(len), Nat.add(f, U32.to_nat(U32.add(i, m)))):
  +l = U32.to_nat(len)
  +p = U32.to_nat(i)
  +n = U32.to_nat(m)
  +j = U32.to_nat(U32.add(i, m))
  +one = MNat.succ_le_of_lt(0n, n, pos)
  +more : MNat.le(1n+p, j) = (
    %Equal.sym(Nat, j, Nat.add(p, n), e) : MNat.le(1n+p, _)
    %Copy.add_one(p) : MNat.le(_, Nat.add(p, n))
    MNat.add_le_add_left(1n, n, p, one))
  +less : MNat.le(1n+Nat.add(f, p), Nat.add(f, j)) = (
    %MNat.add_succ(f, p) : MNat.le(_, Nat.add(f, j))
    MNat.add_le_add_left(1n+p, j, f, more))
  MNat.le_trans(l, 1n+Nat.add(f, p), Nat.add(f, j), budget, less)

def valid(st: Http.Dc) -> Data:
  match st:
    case Http.DcData{k}:
      MNat.lt(0n, U32.to_nat(k))
    case _:
      Unit

def valid_data(done: Bool, +k: U32, +m: U32, e: {U32.is_le(k, m) == done : Bool}) ->
    valid(Bool.pick(Http.Dc, done, Http.DcDataCr{}, Http.DcData{U32.sub(k, m)})):
  match done:
    case True{}:
      Unit{}
    case False{}:
      +a = U32.to_nat(k)
      +b = U32.to_nat(m)
      +eb = Equal.trans(Bool, Nat.is_le(a, b), U32.is_le(k, m), False{},
        Equal.sym(Bool, U32.is_le(k, m), Nat.is_le(a, b), Lemmas.u32_is_le_nat(k, m)), e)
      +lt = MNat.lt_of_not_le(a, b, eb)
      %Equal.sym(Nat, U32.to_nat(U32.sub(k, m)), Nat.sub(a, b), Lemmas.u32_sub_nat(k, m, MNat.le_of_lt(b, a, lt))) : MNat.lt(0n, _)
      pos_sub(a, b, lt)

def valid_sized(zero: Bool, +n: U32, e: {U32.is_eq(n, 0) == zero : Bool}) -> valid(Http.dc.sized(n, zero)):
  match zero:
    case True{}:
      Unit{}
    case False{}:
      MNat.pos_of_ne_zero(U32.to_nat(n),
        Equal.trans(Bool, Nat.is_eq(U32.to_nat(n), 0n), U32.is_eq(n, 0), False{},
          Equal.sym(Bool, U32.is_eq(n, 0), Nat.is_eq(U32.to_nat(n), 0n), Lemmas.u32_is_eq_nat(n, 0)), e))

def valid_size_lf(lf: Bool, +n: U32) -> valid(Http.dc.size.lf(n, lf)):
  match lf:
    case True{}:
      valid_sized(U32.is_eq(n, 0), n, {==})
    case False{}:
      Unit{}

def valid_semi(semi: Bool, n: U32) -> valid(Http.dc.size.semi(n, semi)):
  match semi:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def valid_size(seen: Bool, digit: Bool, cr: Bool, semi: Bool, +a: U32, +c: U32,
    +ec: {U32.is_eq(c, 13) == cr : Bool}, +es: {U32.is_eq(c, 59) == semi : Bool}) -> valid(Http.dc.size(a, seen, c, digit)):
  match seen digit cr semi:
    case _ True{} _ _:
      Unit{}
    case False{} False{} _ _:
      Unit{}
    case True{} False{} True{} _:
      %Equal.sym(Bool, U32.is_eq(c, 13), True{}, ec) : valid(Http.dc.size.cr(a, c, _))
      Unit{}
    case True{} False{} False{} _:
      %Equal.sym(Bool, U32.is_eq(c, 13), False{}, ec) : valid(Http.dc.size.cr(a, c, _))
      %Equal.sym(Bool, U32.is_eq(c, 59), semi, es) : valid(Http.dc.size.semi(a, _))
      valid_semi(semi, a)

def valid_ext(cr: Bool, lf: Bool, +n: U32, +c: U32, e: {U32.is_eq(c, 10) == lf : Bool}) -> valid(Http.dc.ext(n, c, cr)):
  match cr lf:
    case True{} _:
      Unit{}
    case False{} True{}:
      %Equal.sym(Bool, U32.is_eq(c, 10), True{}, e) : valid(Http.dc.ext.lf(n, _))
      Unit{}
    case False{} False{}:
      %Equal.sym(Bool, U32.is_eq(c, 10), False{}, e) : valid(Http.dc.ext.lf(n, _))
      Unit{}

def valid_pick(ok: Bool, +s: Http.Dc, h: valid(s)) -> valid(Http.dc.pick(ok, s)):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

def valid_else(flag: Bool, +a: Http.Dc, +b: Http.Dc, x: valid(a), y: valid(b)) ->
    valid(Bool.pick(Http.Dc, flag, a, b)):
  match flag:
    case True{}:
      x
    case False{}:
      y

def valid_tr(hit: Bool, +j: U32, +c: U32) -> valid(Http.dc.tr(j, c, hit)):
  match hit:
    case True{}:
      valid_else(U32.is_eq(j, 3), Http.DcDone{}, Http.DcTr{U32.add(j, 1)}, Unit{}, Unit{})
    case False{}:
      valid_else(U32.is_eq(c, 13), Http.DcTr{1}, Http.DcTr{0}, Unit{}, Unit{})

def valid_step(+st: Http.Dc, +c: U32) -> valid(Http.dc.step(st, c)):
  match st:
    case Http.DcBad{}:
      Unit{}
    case Http.DcDone{}:
      Unit{}
    case Http.DcData{+k}:
      valid_data(U32.is_le(k, 1), k, 1, {==})
    case Http.DcSize{+a, +seen}:
      valid_size(seen, Bool.and(Http.is_hex(c), U32.is_le(a, 268435455)), U32.is_eq(c, 13), U32.is_eq(c, 59), a, c, {==}, {==})
    case Http.DcExt{+n}:
      valid_ext(U32.is_eq(c, 13), U32.is_eq(c, 10), n, c, {==})
    case Http.DcSizeLf{+n}:
      valid_size_lf(U32.is_eq(c, 10), n)
    case Http.DcDataCr{}:
      valid_pick(U32.is_eq(c, 13), Http.DcDataLf{}, Unit{})
    case Http.DcDataLf{}:
      valid_pick(U32.is_eq(c, 10), Http.dc.start(), Unit{})
    case Http.DcTr{+j}:
      valid_tr(U32.is_eq(c, Http.dc.tr.want(j)), j, c)
