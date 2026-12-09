import Base
import ./body-copy-proof.bend as Put
import ./head-resume-proof.bend as Head
import ./head-append-proof.bend as Append
import ./packed-input-proof.bend as Input
import ./head-cut-proof.bend as Cut
import ./chunk-view-proof.bend as View
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/copy-model.bend as Copy
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/search-proof.bend as Search
import ../bytes/lane-proof.bend as Lane
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Two contiguous writes into the preallocated response body cover one window.
def overwritten(+dst: String, +i: Nat, +x: String, +y: String, +k: Nat,
    start: MNat.le(i, String.length(dst))) ->
    {Copy.over(Copy.over(dst, i, x), Nat.add(i, String.length(x)), Model.take_s(k, y)) ==
      Copy.over(dst, i, Model.take_s(Nat.add(String.length(x), k), x ++ y)) : String}:
  +n = String.length(x)
  %Equal.sym(String, Model.take_s(Nat.add(n, k), x ++ y), Model.take_s(n, x ++ y) ++ Model.take_s(k, Lane.drop_s(n, x ++ y)), Copy.take_add(n, k, x ++ y)) :
    {Copy.over(Copy.over(dst, i, x), Nat.add(i, n), Model.take_s(k, y)) == Copy.over(dst, i, _) : String}
  %Equal.sym(String, Model.take_s(n, x ++ y), x, Model.take_append_len(x, y)) :
    {Copy.over(Copy.over(dst, i, x), Nat.add(i, n), Model.take_s(k, y)) == Copy.over(dst, i, _ ++ Model.take_s(k, Lane.drop_s(n, x ++ y))) : String}
  %Equal.sym(String, Lane.drop_s(n, x ++ y), y, Model.drop_append_len(x, y)) :
    {Copy.over(Copy.over(dst, i, x), Nat.add(i, n), Model.take_s(k, y)) == Copy.over(dst, i, x ++ Model.take_s(k, _)) : String}
  Copy.over_join(i, dst, x, Model.take_s(k, y), start)

def joined_model(+dst: String, +i: Nat, +j: Nat, +m: Nat, +x: String, +y: String, +k: Nat,
    +both: String, start: MNat.le(i, String.length(dst)),
    offset: {j == Nat.add(i, String.length(x)) : Nat}, width: {m == Nat.add(String.length(x), k) : Nat},
    bytes: {both == x ++ y : String}) ->
    {Copy.over(Copy.over(dst, i, x), j, Model.take_s(k, y)) == Copy.over(dst, i, Model.take_s(m, both)) : String}:
  %Equal.sym(Nat, j, Nat.add(i, String.length(x)), offset) : {Copy.over(Copy.over(dst, i, x), _, Model.take_s(k, y)) == Copy.over(dst, i, Model.take_s(m, both)) : String}
  %Equal.sym(Nat, m, Nat.add(String.length(x), k), width) :
    {Copy.over(Copy.over(dst, i, x), Nat.add(i, String.length(x)), Model.take_s(k, y)) == Copy.over(dst, i, Model.take_s(_, both)) : String}
  %Equal.sym(String, both, x ++ y, bytes) :
    {Copy.over(Copy.over(dst, i, x), Nat.add(i, String.length(x)), Model.take_s(k, y)) == Copy.over(dst, i, Model.take_s(Nat.add(String.length(x), k), _)) : String}
  overwritten(dst, i, x, y, k, start)

def visible_length(+n: U32, +t: Tree.Tree<U32>, +limit: Nat,
    +canon: Head.Canon(n, t), +size: Head.Bounded(n, limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {String.length(Search.visible(n, t)) == U32.to_nat(n) : Nat}:
  %View.visible_eq(n, t, canon, limit, size, fits) : {String.length(_) == U32.to_nat(n) : Nat}
  Append.linked_length(n, t, canon, limit, size, fits)

def start_room(+a: U32, +m: U32, +total: U32, +body: Tree.Tree<U32>, +limit: Nat,
    canon: Head.Canon(total, body), size: Head.Bounded(total, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    within: MNat.le(Nat.add(U32.to_nat(a), U32.to_nat(m)), U32.to_nat(total))) ->
    MNat.le(U32.to_nat(a), String.length(Model.bytes_of(body))):
  +d = Local.depth(Local.words(total))
  +p = U32.to_nat(a)
  +n = U32.to_nat(total)
  +q = U32.to_nat(m)
  +cap = Nat.mul(Lemmas.pow2(d), 4n)
  %Equal.sym(Nat, String.length(Model.bytes_of(body)), cap,
    Model.len_bytes(d, body, Reverse.shape_of_canon(d, body, total, Head.canonical_shape(total, body, canon)))) :
    MNat.le(p, _)
  MNat.le_trans(p, n, cap, MNat.le_trans(p, Nat.add(p, q), n, MNat.le_add_right(p, q), within), Reverse.cap_of(total, limit, size, fits))

def joined_visible(+a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +limit: Nat,
    +ca: Head.Canon(a, x), +cb: Head.Canon(b, y), +size: Append.SumBound(a, b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    fs: Append.ResumeFacts(a, x, b, y)) ->
    {Search.visible(U32.add(a, b), Packed.append(a, x, b, y)) == Search.visible(a, x) ++ Search.visible(b, y) : String}:
  (canon, text) = fs
  +n = U32.add(a, b)
  +t = Packed.append(a, x, b, y)
  %View.visible_eq(n, t, canon, limit, Append.sum_bound(a, b, limit, size, fits), fits) :
    {_ == Search.visible(a, x) ++ Search.visible(b, y) : String}
  %View.visible_eq(a, x, ca, limit, Append.left_bound(a, b, limit, size), fits) :
    {Bytes.to_string(Head.Buf(n, t)) == _ ++ Search.visible(b, y) : String}
  %View.visible_eq(b, y, cb, limit, Input.right_bound(a, b, limit, size), fits) :
    {Bytes.to_string(Head.Buf(n, t)) == Bytes.to_string(Head.Buf(a, x)) ++ _ : String}
  text

def joined_canon(+a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, fs: Append.ResumeFacts(a, x, b, y)) ->
    Head.Canon(U32.add(a, b), Packed.append(a, x, b, y)):
  (canon, txt) = fs
  canon

def written_model(+dst: String, +i: Nat, +j: Nat, +m: Nat, +a: Nat, +k: Nat,
    +x: String, +y: String, +both: String, +one: String, +two: String, +all: String,
    start: MNat.le(i, String.length(dst)), +len: {String.length(x) == a : Nat},
    oj: {j == Nat.add(i, a) : Nat}, wm: {m == Nat.add(a, k) : Nat}, xb: {both == x ++ y : String},
    e1: {one == Copy.over(dst, i, Model.take_s(a, x)) : String},
    e2: {two == Copy.over(one, j, Model.take_s(k, y)) : String},
    e3: {all == Copy.over(dst, i, Model.take_s(m, both)) : String}) ->
    {two == all : String}:
  %Equal.sym(String, two, Copy.over(one, j, Model.take_s(k, y)), e2) : {_ == all : String}
  %Equal.sym(String, all, Copy.over(dst, i, Model.take_s(m, both)), e3) :
    {Copy.over(one, j, Model.take_s(k, y)) == _ : String}
  %Equal.sym(String, one, Copy.over(dst, i, Model.take_s(a, x)), e1) :
    {Copy.over(_, j, Model.take_s(k, y)) == Copy.over(dst, i, Model.take_s(m, both)) : String}
  %len : {Copy.over(Copy.over(dst, i, Model.take_s(_, x)), j, Model.take_s(k, y)) == Copy.over(dst, i, Model.take_s(m, both)) : String}
  %Equal.sym(String, Model.take_s(String.length(x), x), x, Model.take_past(String.length(x), x, MNat.le_refl(String.length(x)))) :
    {Copy.over(Copy.over(dst, i, _), j, Model.take_s(k, y)) == Copy.over(dst, i, Model.take_s(m, both)) : String}
  +len_back = Equal.sym(Nat, String.length(x), a, len)
  joined_model(dst, i, j, m, x, y, k, both, start, (%len_back : {j == Nat.add(i, _) : Nat}; oj),
    (%len_back : {m == Nat.add(_, k) : Nat}; wm), xb)

def put_join_of(+total: U32, +left: U32, +after: U32, +body: Tree.Tree<U32>,
    +a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +k: U32, +m: U32, +limit: Nat,
    +cb: Head.Canon(total, body), +cx: Head.Canon(a, x), +cy: Head.Canon(b, y),
    +sx: Head.Bounded(a, limit), +sy: Head.Bounded(b, limit), +sd: Head.Bounded(total, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +first: MNat.le(Nat.add(U32.to_nat(U32.sub(total, left)), U32.to_nat(a)), U32.to_nat(total)),
    +second: MNat.le(Nat.add(U32.to_nat(U32.sub(total, after)), U32.to_nat(k)), U32.to_nat(total)),
    +full: MNat.le(Nat.add(U32.to_nat(U32.sub(total, left)), U32.to_nat(m)), U32.to_nat(total)),
    +rest: MNat.le(U32.to_nat(k), U32.to_nat(b)), +span: MNat.le(U32.to_nat(m), U32.to_nat(U32.add(a, b))),
    offset: {U32.to_nat(U32.sub(total, after)) == Nat.add(U32.to_nat(U32.sub(total, left)), U32.to_nat(a)) : Nat},
    width: {U32.to_nat(m) == Nat.add(U32.to_nat(a), U32.to_nat(k)) : Nat},
    +joined: Head.Canon(U32.add(a, b), Packed.append(a, x, b, y)), +sj: Head.Bounded(U32.add(a, b), limit),
    bytes: {Search.visible(U32.add(a, b), Packed.append(a, x, b, y)) == Search.visible(a, x) ++ Search.visible(b, y) : String}) ->
    {Put.copied(k, total, after, Put.copied(a, total, left, body, x), y) ==
      Put.copied(m, total, left, body, Packed.append(a, x, b, y)) : Tree.Tree<U32>}:
  +d = Local.depth(Local.words(total))
  +w = U32.sub(total, left)
  +v = U32.sub(total, after)
  +ba = Put.copied(a, total, left, body, x)
  +bb = Put.copied(k, total, after, ba, y)
  +bj = Put.copied(m, total, left, body, Packed.append(a, x, b, y))
  +dst = Model.bytes_of(body)
  +xv = Search.visible(a, x)
  +yv = Search.visible(b, y)
  +both = Search.visible(U32.add(a, b), Packed.append(a, x, b, y))
  +i = U32.to_nat(w)
  +j = U32.to_nat(v)
  +la = U32.to_nat(a)
  +ln = visible_length(a, x, limit, cx, sx, fits)
  +refl = MNat.le_refl(la)
  +once = Put.put_bytes(a, total, left, body, a, x, limit, cb, cx, sd, sx, fits, refl, first)
  +twice = Put.put_bytes(k, total, after, ba, b, y, limit,
    Put.put_canonical(a, total, left, body, a, x, limit, cb, cx, sd, sx, fits, refl, first), cy, sd, sy, fits, rest, second)
  +all = Put.put_bytes(m, total, left, body, U32.add(a, b), Packed.append(a, x, b, y), limit, cb, joined, sd, sj, fits, span, full)
  +same = written_model(dst, i, j, U32.to_nat(m), la, U32.to_nat(k), xv, yv, both, Model.bytes_of(ba), Model.bytes_of(bb), Model.bytes_of(bj),
    start_room(w, a, total, body, limit, cb, sd, fits, first), ln, offset, width, bytes, once, twice, all)
  +shape = Head.canonical_shape(total, body, cb)
  Model.ext(d, bb, bj,
    Model.triple(d, bb, Packed.copy_shape(d, k, y, ba, 0, v, Packed.copy_shape(d, a, x, body, 0, w, Reverse.shape_of_canon(d, body, total, shape)))),
    Model.triple(d, bj, Packed.copy_shape(d, m, Packed.append(a, x, b, y), body, 0, w, Reverse.shape_of_canon(d, body, total, shape))), same)

def offset_grows(+n: Nat, +l: Nat, +a: Nat, +lc: MNat.le(l, n), +al: MNat.le(a, l)) ->
    {Nat.sub(n, Nat.sub(l, a)) == Nat.add(Nat.sub(n, l), a) : Nat}:
  +start = Nat.sub(n, l)
  +rest = Nat.sub(l, a)
  +next = Nat.add(start, a)
  +end : {Nat.add(next, rest) == n : Nat} = (
    %Equal.sym(Nat, Nat.add(next, rest), Nat.add(start, Nat.add(a, rest)), MNat.add_assoc(start, a, rest)) : {_ == n : Nat}
    %Equal.sym(Nat, Nat.add(a, rest), l, MNat.add_sub_of_le(a, l, al)) : {Nat.add(start, _) == n : Nat}
    MNat.sub_add_cancel(n, l, lc))
  %end : {Nat.sub(_, rest) == next : Nat}
  MNat.add_sub_cancel(next, rest)

def offset_word(+total: U32, +left: U32, +a: U32, +lt: MNat.le(U32.to_nat(left), U32.to_nat(total)),
    +al: MNat.le(U32.to_nat(a), U32.to_nat(left))) ->
    {U32.to_nat(U32.sub(total, U32.sub(left, a))) == Nat.add(U32.to_nat(U32.sub(total, left)), U32.to_nat(a)) : Nat}:
  +after = U32.sub(left, a)
  +n = U32.to_nat(total)
  +l = U32.to_nat(left)
  +x = U32.to_nat(a)
  +r = U32.to_nat(after)
  +rem = Lemmas.u32_sub_nat(left, a, al)
  +rbound : MNat.le(r, n) = (%Equal.sym(Nat, r, Nat.sub(l, x), rem) : MNat.le(_, n);
    MNat.le_trans(Nat.sub(l, x), l, n, MNat.sub_le(l, x), lt))
  %Equal.sym(Nat, U32.to_nat(U32.sub(total, after)), Nat.sub(n, r), Lemmas.u32_sub_nat(total, after, rbound)) :
    {_ == Nat.add(U32.to_nat(U32.sub(total, left)), x) : Nat}
  %Equal.sym(Nat, r, Nat.sub(l, x), rem) : {Nat.sub(n, _) == Nat.add(U32.to_nat(U32.sub(total, left)), x) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32.sub(total, left)), Nat.sub(n, l), Lemmas.u32_sub_nat(total, left, lt)) :
    {Nat.sub(n, Nat.sub(l, x)) == Nat.add(_, x) : Nat}
  offset_grows(n, l, x, lt, al)

def write_fits(+total: U32, +left: U32, +m: U32, +lt: MNat.le(U32.to_nat(left), U32.to_nat(total)),
    len: MNat.le(U32.to_nat(m), U32.to_nat(left))) ->
    MNat.le(Nat.add(U32.to_nat(U32.sub(total, left)), U32.to_nat(m)), U32.to_nat(total)):
  +n = U32.to_nat(total)
  +l = U32.to_nat(left)
  +k = U32.to_nat(m)
  +i = Nat.sub(n, l)
  %Equal.sym(Nat, U32.to_nat(U32.sub(total, left)), i, Lemmas.u32_sub_nat(total, left, lt)) : MNat.le(Nat.add(_, k), n)
  %MNat.sub_add_cancel(n, l, lt) : MNat.le(Nat.add(i, k), _)
  MNat.add_le_add_left(k, l, i, len)

def put_join(+total: U32, +left: U32, +body: Tree.Tree<U32>,
    +a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +k: U32, +limit: Nat,
    +cb: Head.Canon(total, body), +cx: Head.Canon(a, x), +cy: Head.Canon(b, y),
    +sd: Head.Bounded(total, limit), +sum: Append.SumBound(a, b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +lt: MNat.le(U32.to_nat(left), U32.to_nat(total)), +al: MNat.le(U32.to_nat(a), U32.to_nat(left)),
    +kb: MNat.le(U32.to_nat(k), U32.to_nat(b)), +kr: MNat.le(U32.to_nat(k), U32.to_nat(U32.sub(left, a)))) ->
    {Put.copied(k, total, U32.sub(left, a), Put.copied(a, total, left, body, x), y) ==
      Put.copied(U32.add(a, k), total, left, body, Packed.append(a, x, b, y)) : Tree.Tree<U32>}:
  +r = U32.sub(left, a)
  +n = U32.to_nat(total)
  +l = U32.to_nat(left)
  +av = U32.to_nat(a)
  +bv = U32.to_nat(b)
  +kv = U32.to_nat(k)
  +rv = U32.to_nat(r)
  +m = U32.add(a, k)
  +rem = Lemmas.u32_sub_nat(left, a, al)
  +after : MNat.le(rv, n) = (%Equal.sym(Nat, rv, Nat.sub(l, av), rem) : MNat.le(_, n);
    MNat.le_trans(Nat.sub(l, av), l, n, MNat.sub_le(l, av), lt))
  +width_le : MNat.le(Nat.add(av, kv), l) = (
    %MNat.add_sub_of_le(av, l, al) : MNat.le(Nat.add(av, kv), _)
    MNat.add_le_add_left(kv, Nat.sub(l, av), av, (%rem : MNat.le(kv, _); kr)))
  +fit = MNat.lt_of_le_of_lt(Nat.add(av, kv), l, Lemmas.pow2(32n), width_le, Lemmas.u32_to_nat_lt(left))
  +width = Lemmas.u32_add_nat(a, k, fit)
  +ab = Nat.add(av, bv)
  +ab_lt = MNat.lt_of_lt_of_le(ab, limit, Lemmas.pow2(32n),
    MNat.lt_of_le_of_lt(ab, Nat.add(ab, 3n), limit, MNat.le_add_right(ab, 3n), sum), fits)
  +span : MNat.le(U32.to_nat(m), U32.to_nat(U32.add(a, b))) = (
    %Equal.sym(Nat, U32.to_nat(m), Nat.add(av, kv), width) : MNat.le(_, U32.to_nat(U32.add(a, b)))
    %Equal.sym(Nat, U32.to_nat(U32.add(a, b)), ab, Lemmas.u32_add_nat(a, b, ab_lt)) : MNat.le(Nat.add(av, kv), _)
    MNat.add_le_add_left(kv, bv, av, kb))
  +sa = Append.left_bound(a, b, limit, sum)
  +sb = Input.right_bound(a, b, limit, sum)
  +joined = joined_canon(a, x, b, y, Append.facts(a, x, b, y, limit, cx, cy, sum, fits))
  put_join_of(total, left, r, body, a, x, b, y, k, m, limit, cb, cx, cy, sa, sb, sd, fits,
    write_fits(total, left, a, lt, al), write_fits(total, r, k, after, kr), write_fits(total, left, m, lt,
      (%Equal.sym(Nat, U32.to_nat(m), Nat.add(av, kv), width) : MNat.le(_, l); width_le)), kb, span,
    offset_word(total, left, a, lt, al), width, joined, Append.sum_bound(a, b, limit, sum, fits),
    joined_visible(a, x, b, y, limit, cx, cy, sum, fits, Append.facts(a, x, b, y, limit, cx, cy, sum, fits)))

def put_same_prefix(+m: U32, +total: U32, +left: U32, +body: Tree.Tree<U32>,
    +a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +limit: Nat,
    +cb: Head.Canon(total, body), +cx: Head.Canon(a, x), +cy: Head.Canon(b, y),
    +sd: Head.Bounded(total, limit), +sum: Append.SumBound(a, b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +lt: MNat.le(U32.to_nat(left), U32.to_nat(total)), +ml: MNat.le(U32.to_nat(m), U32.to_nat(left)),
    +ma: MNat.le(U32.to_nat(m), U32.to_nat(a))) ->
    {Put.copied(m, total, left, body, x) ==
      Put.copied(m, total, left, body, Packed.append(a, x, b, y)) : Tree.Tree<U32>}:
  +n = U32.add(a, b)
  +src = Packed.append(a, x, b, y)
  +s1 = Search.visible(a, x)
  +s2 = Search.visible(b, y)
  +both = Search.visible(n, src)
  +d = Local.depth(Local.words(total))
  +w = U32.sub(total, left)
  +j = U32.to_nat(w)
  +k = U32.to_nat(m)
  +dst = Model.bytes_of(body)
  +first = Put.copied(m, total, left, body, x)
  +combined = Put.copied(m, total, left, body, src)
  +sa = Append.left_bound(a, b, limit, sum)
  +sb = Input.right_bound(a, b, limit, sum)
  +ab = Nat.add(U32.to_nat(a), U32.to_nat(b))
  +ab_lt = MNat.lt_of_lt_of_le(ab, limit, Lemmas.pow2(32n),
    MNat.lt_of_le_of_lt(ab, Nat.add(ab, 3n), limit, MNat.le_add_right(ab, 3n), sum), fits)
  +mb : MNat.le(k, U32.to_nat(n)) = (
    %Equal.sym(Nat, U32.to_nat(n), ab, Lemmas.u32_add_nat(a, b, ab_lt)) : MNat.le(k, _)
    MNat.le_trans(k, U32.to_nat(a), ab, ma, MNat.le_add_right(U32.to_nat(a), U32.to_nat(b))))
  +within = write_fits(total, left, m, lt, ml)
  +source_len : MNat.le(k, String.length(s1)) = (
    %Equal.sym(Nat, String.length(s1), U32.to_nat(a), visible_length(a, x, limit, cx, sa, fits)) : MNat.le(k, _)
    ma)
  +appended = joined_visible(a, x, b, y, limit, cx, cy, sum, fits, Append.facts(a, x, b, y, limit, cx, cy, sum, fits))
  +prefix : {Model.take_s(k, both) == Model.take_s(k, s1) : String} = (
    %Equal.sym(String, both, s1 ++ s2, appended) : {Model.take_s(k, _) == Model.take_s(k, s1) : String}
    Cut.take_prefix(s1, s2, k, source_len))
  +e1 = Put.put_bytes(m, total, left, body, a, x, limit, cb, cx, sd, sa, fits, ma, within)
  +e2 = Put.put_bytes(m, total, left, body, n, src, limit, cb,
    joined_canon(a, x, b, y, Append.facts(a, x, b, y, limit, cx, cy, sum, fits)),
    sd, Append.sum_bound(a, b, limit, sum, fits), fits, mb, within)
  +same : {Model.bytes_of(first) == Model.bytes_of(combined) : String} = (
    %Equal.sym(String, Model.bytes_of(first), Copy.over(dst, j, Model.take_s(k, s1)), e1) : {_ == Model.bytes_of(combined) : String}
    %Equal.sym(String, Model.bytes_of(combined), Copy.over(dst, j, Model.take_s(k, both)), e2) : {Copy.over(dst, j, Model.take_s(k, s1)) == _ : String}
    %Equal.sym(String, Model.take_s(k, both), Model.take_s(k, s1), prefix) : {Copy.over(dst, j, Model.take_s(k, s1)) == Copy.over(dst, j, _) : String}
    {==})
  +shape = Head.canonical_shape(total, body, cb)
  Model.ext(d, first, combined,
    Model.triple(d, first, Packed.copy_shape(d, m, x, body, 0, w, Reverse.shape_of_canon(d, body, total, shape))),
    Model.triple(d, combined, Packed.copy_shape(d, m, src, body, 0, w, Reverse.shape_of_canon(d, body, total, shape))), same)
