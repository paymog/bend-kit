import Base
import ./pure.bend as Http
import ./head-resume-proof.bend as Head
import ./response-proof.bend as Prefix
import ./close-driver-proof.bend as Close
import ./chunk-proof.bend as Chunk
import ./packed-input-proof.bend as Input
import ./head-append-proof.bend as Append
import ./body-copy-proof.bend as Put
import ./fixed-copy-compose-proof.bend as Join
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bytes/lane-proof.bend as Lane
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def choose(+a: U32, +b: U32, short: Bool, e: {U32.is_lt(a, b) == short : Bool}) ->
    {U32.min(a, b) == Bool.pick(U32, short, a, b) : U32}:
  %e : {U32.min(a, b) == Bool.pick(U32, _, a, b) : U32}
  Lane.min_pick(a, b)

def short(-res: Http.Res, +total: U32, +left: U32, +body: Tree.Tree<U32>, +n: U32, +src: Tree.Tree<U32>,
    +test: {U32.is_lt(n, left) == True{} : Bool}) ->
    {Http.rl.feed(res, left, Head.Buf(total, body), Head.Buf(n, src)) ==
      Http.RtMore{Http.RvLen{res, U32.sub(left, n), Head.Buf(total, Put.copied(n, total, left, body, src))}} : Http.Rt}:
  -b = Head.Buf(total, body)
  -p = Head.Buf(n, src)
  -out : Http.Rt = Http.RtMore{Http.RvLen{res, U32.sub(left, n), Head.Buf(total, Put.copied(n, total, left, body, src))}}
  %Equal.sym(Bool, U32.is_lt(n, left), True{}, test) :
    {Http.rl.fed(_, res, left, n, Http.rl.put(U32.min(n, left), left, b, p)) == out : Http.Rt}
  %Equal.sym(U32, U32.min(n, left), n, choose(n, left, True{}, test)) :
    {Http.rl.fed(True{}, res, left, n, Http.rl.put(_, left, b, p)) == out : Http.Rt}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Http.rl.put(n, left, b, p), (Head.Buf(total, Put.copied(n, total, left, body, src)), p),
      Put.put_tree(n, total, left, body, n, src)) :
    {Http.rl.fed(True{}, res, left, n, _) == out : Http.Rt}
  {==}

def full(-res: Http.Res, +total: U32, +left: U32, +body: Tree.Tree<U32>, +n: U32, +src: Tree.Tree<U32>,
    +test: {U32.is_lt(n, left) == False{} : Bool}) ->
    {Http.rl.feed(res, left, Head.Buf(total, body), Head.Buf(n, src)) ==
      Http.rv.whole(res, Head.Buf(total, Put.copied(left, total, left, body, src)),
        Some{Http.bytes.snd(Bytes.slice(Head.Buf(n, src), left, U32.sub(n, left)))}) : Http.Rt}:
  -b = Head.Buf(total, body)
  -p = Head.Buf(n, src)
  -out = Http.rv.whole(res, Head.Buf(total, Put.copied(left, total, left, body, src)),
    Some{Http.bytes.snd(Bytes.slice(p, left, U32.sub(n, left)))})
  %Equal.sym(Bool, U32.is_lt(n, left), False{}, test) :
    {Http.rl.fed(_, res, left, n, Http.rl.put(U32.min(n, left), left, b, p)) == out : Http.Rt}
  %Equal.sym(U32, U32.min(n, left), left, choose(n, left, False{}, test)) :
    {Http.rl.fed(False{}, res, left, n, Http.rl.put(_, left, b, p)) == out : Http.Rt}
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Http.rl.put(left, left, b, p), (Head.Buf(total, Put.copied(left, total, left, body, src)), p),
      Put.put_tree(left, total, left, body, n, src)) :
    {Http.rl.fed(False{}, res, left, n, _) == out : Http.Rt}
  {==}

def subtract_twice(+n: Nat, +a: Nat, +b: Nat, +al: MNat.le(a, n), +br: MNat.le(b, Nat.sub(n, a))) ->
    {Nat.sub(Nat.sub(n, a), b) == Nat.sub(n, Nat.add(a, b)) : Nat}:
  +r = Nat.sub(n, a)
  +rest = Nat.sub(r, b)
  +end : {Nat.add(Nat.add(a, b), rest) == n : Nat} = (
    %Equal.sym(Nat, Nat.add(Nat.add(a, b), rest), Nat.add(a, Nat.add(b, rest)), MNat.add_assoc(a, b, rest)) :
      {_ == n : Nat}
    %Equal.sym(Nat, Nat.add(b, rest), r, MNat.add_sub_of_le(b, r, br)) : {Nat.add(a, _) == n : Nat}
    MNat.add_sub_of_le(a, n, al))
  %end : {rest == Nat.sub(_, Nat.add(a, b)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), rest), Nat.add(rest, Nat.add(a, b)), MNat.add_comm(Nat.add(a, b), rest)) :
    {rest == Nat.sub(_, Nat.add(a, b)) : Nat}
  Equal.sym(Nat, Nat.sub(Nat.add(rest, Nat.add(a, b)), Nat.add(a, b)), rest, MNat.add_sub_cancel(rest, Nat.add(a, b)))

def after_short(+left: U32, +a: U32, +b: U32, +al: MNat.lt(U32.to_nat(a), U32.to_nat(left)),
    +br: MNat.lt(U32.to_nat(b), U32.to_nat(U32.sub(left, a)))) ->
    MNat.lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(left)):
  +n = U32.to_nat(left)
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +r = U32.to_nat(U32.sub(left, a))
  +ax = MNat.le_of_lt(x, n, al)
  +rem = Lemmas.u32_sub_nat(left, a, ax)
  %MNat.add_sub_of_le(x, n, ax) : MNat.lt(Nat.add(x, y), _)
  MNat.add_lt_add_left(y, Nat.sub(n, x), x,
    (%rem : MNat.lt(y, _); br))

def short_remaining(+left: U32, +a: U32, +b: U32, +al: MNat.lt(U32.to_nat(a), U32.to_nat(left)),
    +br: MNat.lt(U32.to_nat(b), U32.to_nat(U32.sub(left, a)))) ->
    {U32.sub(U32.sub(left, a), b) == U32.sub(left, U32.add(a, b)) : U32}:
  +r = U32.sub(left, a)
  +c = U32.add(a, b)
  +n = U32.to_nat(left)
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +s = Nat.add(x, y)
  +ok = after_short(left, a, b, al, br)
  +ax = MNat.le_of_lt(x, n, al)
  +rem = Lemmas.u32_sub_nat(left, a, ax)
  +sum = Lemmas.u32_add_nat(a, b, MNat.lt_trans(s, n, Lemmas.pow2(32n), ok, Lemmas.u32_to_nat_lt(left)))
  +combined : MNat.le(U32.to_nat(c), n) = (%Equal.sym(Nat, U32.to_nat(c), s, sum) : MNat.le(_, n);
    MNat.le_of_lt(s, n, ok))
  Lemmas.u32_to_nat_inj(U32.sub(r, b), U32.sub(left, c), (
    %Equal.sym(Nat, U32.to_nat(U32.sub(r, b)), Nat.sub(U32.to_nat(r), y), Lemmas.u32_sub_nat(r, b, MNat.le_of_lt(y, U32.to_nat(r), br))) :
      {_ == U32.to_nat(U32.sub(left, c)) : Nat}
    %Equal.sym(Nat, U32.to_nat(U32.sub(left, c)), Nat.sub(n, U32.to_nat(c)), Lemmas.u32_sub_nat(left, c, combined)) :
      {Nat.sub(U32.to_nat(r), y) == _ : Nat}
    %Equal.sym(Nat, U32.to_nat(r), Nat.sub(n, x), rem) : {Nat.sub(_, y) == Nat.sub(n, U32.to_nat(c)) : Nat}
    %Equal.sym(Nat, U32.to_nat(c), s, sum) : {Nat.sub(Nat.sub(n, x), y) == Nat.sub(n, _) : Nat}
    subtract_twice(n, x, y, ax, (%rem : MNat.le(y, _); MNat.le_of_lt(y, U32.to_nat(r), br)))))

def next(+head: Bool, t: Http.Rt, p: Bytes.Bytes) -> Http.Rt:
  match t:
    case Http.RtMore{rv}:
      Http.rv.step(False{}, head, rv, p)
    case Http.RtDone{res, rest}:
      Http.RtDone{res, rest}
    case Http.RtBad{}:
      Http.RtBad{}

def word_short(+n: U32, +left: U32, small: MNat.lt(U32.to_nat(n), U32.to_nat(left))) ->
    {U32.is_lt(n, left) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(n, left), Nat.is_lt(U32.to_nat(n), U32.to_nat(left)), True{}, Lemmas.u32_is_lt_nat(n, left), small)

def combine_short(+left: U32, +a: U32, +b: U32, +al: MNat.lt(U32.to_nat(a), U32.to_nat(left)),
    +br: MNat.lt(U32.to_nat(b), U32.to_nat(U32.sub(left, a)))) ->
    {U32.is_lt(U32.add(a, b), left) == True{} : Bool}:
  +n = U32.to_nat(left)
  +s = Nat.add(U32.to_nat(a), U32.to_nat(b))
  +less = after_short(left, a, b, al, br)
  word_short(U32.add(a, b), left, (%Equal.sym(Nat, U32.to_nat(U32.add(a, b)), s,
    Lemmas.u32_add_nat(a, b, MNat.lt_trans(s, n, Lemmas.pow2(32n), less, Lemmas.u32_to_nat_lt(left)))) : MNat.lt(_, n); less))

def short_short(-res: Http.Res, +head: Bool, +total: U32, +left: U32, +dst: Tree.Tree<U32>,
    +a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +limit: Nat,
    canon: Head.Canon(total, dst), cx: Head.Canon(a, x), cy: Head.Canon(b, y),
    size: Head.Bounded(total, limit), sum: Append.SumBound(a, b, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    within: MNat.le(U32.to_nat(left), U32.to_nat(total)), +al: MNat.lt(U32.to_nat(a), U32.to_nat(left)),
    +br: MNat.lt(U32.to_nat(b), U32.to_nat(U32.sub(left, a)))) ->
    {next(head, Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(a, x)), Head.Buf(b, y)) ==
      Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(U32.add(a, b), Packed.append(a, x, b, y))) : Http.Rt}:
  +r = U32.sub(left, a)
  +n = U32.add(a, b)
  +src = Packed.append(a, x, b, y)
  +ba = Put.copied(a, total, left, dst, x)
  +bb = Put.copied(b, total, r, ba, y)
  +once = Put.copied(n, total, left, dst, src)
  -p = Head.Buf(b, y)
  -start = Head.Buf(total, dst)
  -before = Http.rl.feed(res, left, start, Head.Buf(a, x))
  -one = Http.rl.feed(res, left, start, Head.Buf(n, src))
  %Equal.sym(Http.Rt, before, Http.RtMore{Http.RvLen{res, r, Head.Buf(total, ba)}},
      short(res, total, left, dst, a, x, word_short(a, left, al))) :
    {next(head, _, p) == one : Http.Rt}
  %Equal.sym(Http.Rt, Http.rl.feed(res, r, Head.Buf(total, ba), p), Http.RtMore{Http.RvLen{res, U32.sub(r, b), Head.Buf(total, bb)}},
      short(res, total, r, ba, b, y, word_short(b, r, br))) :
    {_ == one : Http.Rt}
  %Equal.sym(Http.Rt, one, Http.RtMore{Http.RvLen{res, U32.sub(left, n), Head.Buf(total, once)}},
      short(res, total, left, dst, n, src, combine_short(left, a, b, al, br))) :
    {Http.RtMore{Http.RvLen{res, U32.sub(r, b), Head.Buf(total, bb)}} == _ : Http.Rt}
  %Equal.sym(U32, U32.sub(r, b), U32.sub(left, n), short_remaining(left, a, b, al, br)) :
    {Http.RtMore{Http.RvLen{res, _, Head.Buf(total, bb)}} == Http.RtMore{Http.RvLen{res, U32.sub(left, n), Head.Buf(total, once)}} : Http.Rt}
  Equal.cong(Tree.Tree<U32>, Http.Rt, t => Http.RtMore{Http.RvLen{res, U32.sub(left, n), Head.Buf(total, t)}},
    bb, once, Join.put_join(total, left, dst, a, x, b, y, b, limit, canon, cx, cy, size, sum, fits, within,
      MNat.le_of_lt(U32.to_nat(a), U32.to_nat(left), al), MNat.le_refl(U32.to_nat(b)), MNat.le_of_lt(U32.to_nat(b), U32.to_nat(r), br)))

def word_full(+n: U32, +left: U32, enough: MNat.le(U32.to_nat(left), U32.to_nat(n))) ->
    {U32.is_lt(n, left) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(n, left), Nat.is_lt(U32.to_nat(n), U32.to_nat(left)), False{},
    Lemmas.u32_is_lt_nat(n, left), MNat.not_lt_of_le(U32.to_nat(left), U32.to_nat(n), enough))

def sum_nat(+a: U32, +b: U32, +limit: Nat, size: Append.SumBound(a, b, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +s = Nat.add(U32.to_nat(a), U32.to_nat(b))
  Lemmas.u32_add_nat(a, b, MNat.lt_of_lt_of_le(s, limit, Lemmas.pow2(32n),
    MNat.lt_of_le_of_lt(s, Nat.add(s, 3n), limit, MNat.le_add_right(s, 3n), size), fits))

def enough_sum(+left: U32, +a: U32, +b: U32, +limit: Nat, +al: MNat.le(U32.to_nat(a), U32.to_nat(left)),
    +rb: MNat.le(U32.to_nat(U32.sub(left, a)), U32.to_nat(b)), size: Append.SumBound(a, b, limit),
    fits: MNat.le(limit, Lemmas.pow2(32n))) -> MNat.le(U32.to_nat(left), U32.to_nat(U32.add(a, b))):
  +l = U32.to_nat(left)
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  %Equal.sym(Nat, U32.to_nat(U32.add(a, b)), Nat.add(x, y), sum_nat(a, b, limit, size, fits)) : MNat.le(l, _)
  %MNat.add_sub_of_le(x, l, al) : MNat.le(_, Nat.add(x, y))
  MNat.add_le_add_left(Nat.sub(l, x), y, x, (%Lemmas.u32_sub_nat(left, a, al) : MNat.le(_, y); rb))

def sum_remaining(+left: U32, +a: U32, +al: MNat.le(U32.to_nat(a), U32.to_nat(left))) ->
    {U32.add(a, U32.sub(left, a)) == left : U32}:
  +r = U32.sub(left, a)
  +l = U32.to_nat(left)
  +x = U32.to_nat(a)
  +rv = U32.to_nat(r)
  +diff = Lemmas.u32_sub_nat(left, a, al)
  +len : {Nat.add(x, rv) == l : Nat} = (
    %Equal.sym(Nat, rv, Nat.sub(l, x), diff) : {Nat.add(x, _) == l : Nat}
    MNat.add_sub_of_le(x, l, al))
  +nonwrap : MNat.lt(Nat.add(x, rv), Lemmas.pow2(32n)) = (%Equal.sym(Nat, Nat.add(x, rv), l, len) : MNat.lt(_, Lemmas.pow2(32n)); Lemmas.u32_to_nat_lt(left))
  Lemmas.u32_to_nat_inj(U32.add(a, r), left,
    Equal.trans(Nat, U32.to_nat(U32.add(a, r)), Nat.add(x, rv), l, Lemmas.u32_add_nat(a, r, nonwrap), len))

def observe(+xs: List<&2, String>, +closed: Bool, +head: Bool, r: Http.Rt) -> Http.Frame:
  Http.rt.frame(Http.rv.go(xs, closed, head, r))

def next_whole(+head: Bool, res: Http.Res, -body: Bytes.Bytes, -rest: Maybe<&1, Bytes.Bytes>, -p: Bytes.Bytes) ->
    {next(head, Http.rv.whole(res, body, rest), p) == Http.rv.whole(res, body, rest) : Http.Rt}:
  Http.Res{status, headers, orig} = res
  {==}

def observe_whole(+xs: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res, -body: Bytes.Bytes, -rest: Maybe<&1, Bytes.Bytes>) ->
    {observe(xs, closed, head, Http.rv.whole(res, body, rest)) == Http.rt.frame(Http.rv.whole(res, body, None{})) : Http.Frame}:
  Http.Res{status, headers, orig} = res
  Equal.cong(Http.Rt, Http.Frame, Http.rt.frame,
    Http.rv.go(xs, closed, head, Http.RtDone{Http.Res{status, headers, body}, rest}), Http.RtDone{Http.Res{status, headers, body}, rest},
    Prefix.done(xs, closed, head, Http.Res{status, headers, body}, rest))

def same_whole(+xs: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res,
    -left: Bytes.Bytes, -right: Bytes.Bytes, -a: Maybe<&1, Bytes.Bytes>, -b: Maybe<&1, Bytes.Bytes>,
    same: {left == right : Bytes.Bytes}) ->
    {observe(xs, closed, head, Http.rv.whole(res, left, a)) == observe(xs, closed, head, Http.rv.whole(res, right, b)) : Http.Frame}:
  Http.Res{+s, +h, old} = res
  -base : Http.Res = Http.Res{s, h, old}
  %Equal.sym(Http.Frame, observe(xs, closed, head, Http.rv.whole(base, left, a)), Http.rt.frame(Http.rv.whole(base, left, None{})),
      observe_whole(xs, closed, head, Http.Res{s, h, Bytes.new(0)}, left, a)) :
    {_ == observe(xs, closed, head, Http.rv.whole(base, right, b)) : Http.Frame}
  %Equal.sym(Http.Frame, observe(xs, closed, head, Http.rv.whole(base, right, b)), Http.rt.frame(Http.rv.whole(base, right, None{})),
      observe_whole(xs, closed, head, Http.Res{s, h, Bytes.new(0)}, right, b)) :
    {Http.rt.frame(Http.rv.whole(base, left, None{})) == _ : Http.Frame}
  Equal.cong(Bytes.Bytes, Http.Frame, body => Http.FrameDone{Http.Res{s, h, body}}, left, right, same)

def short_full(+xs: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res, +total: U32, +left: U32, +dst: Tree.Tree<U32>,
    +a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +limit: Nat,
    canon: Head.Canon(total, dst), cx: Head.Canon(a, x), cy: Head.Canon(b, y),
    size: Head.Bounded(total, limit), +sum: Append.SumBound(a, b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    within: MNat.le(U32.to_nat(left), U32.to_nat(total)), +al: MNat.lt(U32.to_nat(a), U32.to_nat(left)),
    +rb: MNat.le(U32.to_nat(U32.sub(left, a)), U32.to_nat(b))) ->
    {observe(xs, closed, head, next(head, Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(a, x)), Head.Buf(b, y))) ==
      observe(xs, closed, head, Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(U32.add(a, b), Packed.append(a, x, b, y)))) : Http.Frame}:
  +r = U32.sub(left, a)
  +n = U32.add(a, b)
  +src = Packed.append(a, x, b, y)
  +ba = Put.copied(a, total, left, dst, x)
  +bb = Put.copied(r, total, r, ba, y)
  +once = Put.copied(left, total, left, dst, src)
  +ax = MNat.le_of_lt(U32.to_nat(a), U32.to_nat(left), al)
  -p = Head.Buf(b, y)
  -q = Head.Buf(n, src)
  -start = Head.Buf(total, dst)
  -tail1 : Maybe<&1, Bytes.Bytes> = Some{Http.bytes.snd(Bytes.slice(p, r, U32.sub(b, r)))}
  -tail2 : Maybe<&1, Bytes.Bytes> = Some{Http.bytes.snd(Bytes.slice(q, left, U32.sub(n, left)))}
  -before = Http.rl.feed(res, left, start, Head.Buf(a, x))
  -one = Http.rl.feed(res, left, start, q)
  %Equal.sym(Http.Rt, before, Http.RtMore{Http.RvLen{res, r, Head.Buf(total, ba)}},
      short(res, total, left, dst, a, x, word_short(a, left, al))) :
    {observe(xs, closed, head, next(head, _, p)) == observe(xs, closed, head, one) : Http.Frame}
  %Equal.sym(Http.Rt, Http.rl.feed(res, r, Head.Buf(total, ba), p), Http.rv.whole(res, Head.Buf(total, bb), tail1),
      full(res, total, r, ba, b, y, word_full(b, r, rb))) :
    {observe(xs, closed, head, _) == observe(xs, closed, head, one) : Http.Frame}
  %Equal.sym(Http.Rt, one, Http.rv.whole(res, Head.Buf(total, once), tail2),
      full(res, total, left, dst, n, src, word_full(n, left, enough_sum(left, a, b, limit, ax, rb, sum, fits)))) :
    {observe(xs, closed, head, Http.rv.whole(res, Head.Buf(total, bb), tail1)) == observe(xs, closed, head, _) : Http.Frame}
  +eq : {bb == once : Tree.Tree<U32>} = (
    %sum_remaining(left, a, ax) : {bb == Put.copied(_, total, left, dst, src) : Tree.Tree<U32>}
    Join.put_join(total, left, dst, a, x, b, y, r, limit, canon, cx, cy, size, sum, fits, within, ax, rb, MNat.le_refl(U32.to_nat(r))))
  same_whole(xs, closed, head, res, Head.Buf(total, bb), Head.Buf(total, once), tail1, tail2,
    Equal.cong(Tree.Tree<U32>, Bytes.Bytes, t => Head.Buf(total, t), bb, once, eq))

def early_full(+xs: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res, +total: U32, +left: U32, +dst: Tree.Tree<U32>,
    +a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +limit: Nat,
    canon: Head.Canon(total, dst), cx: Head.Canon(a, x), cy: Head.Canon(b, y),
    size: Head.Bounded(total, limit), +sum: Append.SumBound(a, b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    within: MNat.le(U32.to_nat(left), U32.to_nat(total)), +la: MNat.le(U32.to_nat(left), U32.to_nat(a))) ->
    {observe(xs, closed, head, next(head, Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(a, x)), Head.Buf(b, y))) ==
      observe(xs, closed, head, Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(U32.add(a, b), Packed.append(a, x, b, y)))) : Http.Frame}:
  Http.Res{+status, +headers, old} = res
  -base : Http.Res = Http.Res{status, headers, old}
  +n = U32.add(a, b)
  +src = Packed.append(a, x, b, y)
  +ba = Put.copied(left, total, left, dst, x)
  +once = Put.copied(left, total, left, dst, src)
  +lv = U32.to_nat(left)
  +av = U32.to_nat(a)
  +bv = U32.to_nat(b)
  +ln : MNat.le(lv, U32.to_nat(n)) = (
    %Equal.sym(Nat, U32.to_nat(n), Nat.add(av, bv), sum_nat(a, b, limit, sum, fits)) : MNat.le(lv, _)
    MNat.le_trans(lv, av, Nat.add(av, bv), la, MNat.le_add_right(av, bv)))
  -p = Head.Buf(a, x)
  -q = Head.Buf(n, src)
  -start = Head.Buf(total, dst)
  -tail1 : Maybe<&1, Bytes.Bytes> = Some{Http.bytes.snd(Bytes.slice(p, left, U32.sub(a, left)))}
  -tail2 : Maybe<&1, Bytes.Bytes> = Some{Http.bytes.snd(Bytes.slice(q, left, U32.sub(n, left)))}
  -before = Http.rl.feed(base, left, start, p)
  -one = Http.rl.feed(base, left, start, q)
  %Equal.sym(Http.Rt, before, Http.rv.whole(base, Head.Buf(total, ba), tail1),
      full(base, total, left, dst, a, x, word_full(a, left, la))) :
    {observe(xs, closed, head, next(head, _, Head.Buf(b, y))) == observe(xs, closed, head, one) : Http.Frame}
  %Equal.sym(Http.Rt, one, Http.rv.whole(base, Head.Buf(total, once), tail2), full(base, total, left, dst, n, src, word_full(n, left, ln))) :
    {observe(xs, closed, head, Http.rv.whole(base, Head.Buf(total, ba), tail1)) == observe(xs, closed, head, _) : Http.Frame}
  same_whole(xs, closed, head, Http.Res{status, headers, Bytes.new(0)}, Head.Buf(total, ba), Head.Buf(total, once), tail1, tail2,
    Equal.cong(Tree.Tree<U32>, Bytes.Bytes, t => Head.Buf(total, t), ba, once,
      Join.put_same_prefix(left, total, left, dst, a, x, b, y, limit, canon, cx, cy, size, sum, fits, within, MNat.le_refl(lv), la)))

def pair_after(second: Bool, +xs: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res,
    +total: U32, +left: U32, +dst: Tree.Tree<U32>, +a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +limit: Nat,
    canon: Head.Canon(total, dst), cx: Head.Canon(a, x), cy: Head.Canon(b, y),
    size: Head.Bounded(total, limit), sum: Append.SumBound(a, b, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    within: MNat.le(U32.to_nat(left), U32.to_nat(total)), al: MNat.lt(U32.to_nat(a), U32.to_nat(left)),
    seen: {Nat.is_lt(U32.to_nat(b), U32.to_nat(U32.sub(left, a))) == second : Bool}) ->
    {observe(xs, closed, head, next(head, Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(a, x)), Head.Buf(b, y))) ==
      observe(xs, closed, head, Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(U32.add(a, b), Packed.append(a, x, b, y)))) : Http.Frame}:
  match second:
    case False{}:
      short_full(xs, closed, head, res, total, left, dst, a, x, b, y, limit, canon, cx, cy, size, sum, fits, within, al,
        MNat.le_of_not_lt(U32.to_nat(b), U32.to_nat(U32.sub(left, a)), seen))
    case True{}:
      Equal.cong(Http.Rt, Http.Frame, t => observe(xs, closed, head, t),
        next(head, Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(a, x)), Head.Buf(b, y)),
        Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(U32.add(a, b), Packed.append(a, x, b, y))),
        short_short(res, head, total, left, dst, a, x, b, y, limit, canon, cx, cy, size, sum, fits, within, al, seen))

def pair_if(first: Bool, +xs: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res,
    +total: U32, +left: U32, +dst: Tree.Tree<U32>, +a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +limit: Nat,
    canon: Head.Canon(total, dst), cx: Head.Canon(a, x), cy: Head.Canon(b, y),
    size: Head.Bounded(total, limit), sum: Append.SumBound(a, b, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    within: MNat.le(U32.to_nat(left), U32.to_nat(total)), seen: {Nat.is_lt(U32.to_nat(a), U32.to_nat(left)) == first : Bool}) ->
    {observe(xs, closed, head, next(head, Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(a, x)), Head.Buf(b, y))) ==
      observe(xs, closed, head, Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(U32.add(a, b), Packed.append(a, x, b, y)))) : Http.Frame}:
  match first:
    case False{}:
      early_full(xs, closed, head, res, total, left, dst, a, x, b, y, limit, canon, cx, cy, size, sum, fits, within,
        MNat.le_of_not_lt(U32.to_nat(a), U32.to_nat(left), seen))
    case True{}:
      pair_after(Nat.is_lt(U32.to_nat(b), U32.to_nat(U32.sub(left, a))), xs, closed, head, res,
        total, left, dst, a, x, b, y, limit, canon, cx, cy, size, sum, fits, within, seen, {==})

def pair(+xs: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res,
    +total: U32, +left: U32, +dst: Tree.Tree<U32>, +a: U32, +x: Tree.Tree<U32>, +b: U32, +y: Tree.Tree<U32>, +limit: Nat,
    canon: Head.Canon(total, dst), cx: Head.Canon(a, x), cy: Head.Canon(b, y),
    size: Head.Bounded(total, limit), sum: Append.SumBound(a, b, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    within: MNat.le(U32.to_nat(left), U32.to_nat(total))) ->
    {observe(xs, closed, head, next(head, Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(a, x)), Head.Buf(b, y))) ==
      observe(xs, closed, head, Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(U32.add(a, b), Packed.append(a, x, b, y)))) : Http.Frame}:
  pair_if(Nat.is_lt(U32.to_nat(a), U32.to_nat(left)), xs, closed, head, res,
    total, left, dst, a, x, b, y, limit, canon, cx, cy, size, sum, fits, within, {==})

def observe_next(+s: String, +xs: List<&2, String>, +closed: Bool, +head: Bool, t: Http.Rt) ->
    {observe(Con{s, xs}, closed, head, t) == observe(xs, closed, head, next(head, t, Bytes.from_string(s))) : Http.Frame}:
  match t:
    case Http.RtMore{rv}:
      {==}
    case Http.RtDone{res, rest}:
      Equal.cong(Http.Rt, Http.Frame, Http.rt.frame, Http.RtDone{res, rest}, Http.rv.go(xs, closed, head, Http.RtDone{res, rest}),
        Equal.sym(Http.Rt, Http.rv.go(xs, closed, head, Http.RtDone{res, rest}), Http.RtDone{res, rest}, Prefix.done(xs, closed, head, res, rest)))
    case Http.RtBad{}:
      Equal.cong(Http.Rt, Http.Frame, Http.rt.frame, Http.RtBad{}, Http.rv.go(xs, closed, head, Http.RtBad{}),
        Equal.sym(Http.Rt, Http.rv.go(xs, closed, head, Http.RtBad{}), Http.RtBad{}, Prefix.bad(xs, closed, head)))

def observe_next_read(test: Bool, +s: String, +xs: List<&2, String>, +closed: Bool, +head: Bool,
    +status: U32, +headers: Map<&2, List<&2, String>>, -old: Bytes.Bytes,
    +total: U32, +left: U32, +dst: Tree.Tree<U32>, +n: U32, +t: Tree.Tree<U32>, e: {U32.is_lt(n, left) == test : Bool}) ->
    {observe(Con{s, xs}, closed, head, Http.rl.feed(Http.Res{status, headers, old}, left, Head.Buf(total, dst), Head.Buf(n, t))) ==
      observe(xs, closed, head, next(head, Http.rl.feed(Http.Res{status, headers, old}, left, Head.Buf(total, dst), Head.Buf(n, t)), Bytes.from_string(s))) : Http.Frame}:
  match test:
    case True{}:
      -res : Http.Res = Http.Res{status, headers, old}
      -pending : Http.Rt = Http.RtMore{Http.RvLen{res, U32.sub(left, n), Head.Buf(total, Put.copied(n, total, left, dst, t))}}
      %Equal.sym(Http.Rt, Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(n, t)), pending, short(res, total, left, dst, n, t, e)) :
        {observe(Con{s, xs}, closed, head, _) == observe(xs, closed, head, next(head, _, Bytes.from_string(s))) : Http.Frame}
      {==}
    case False{}:
      -res : Http.Res = Http.Res{status, headers, old}
      -body = Head.Buf(total, Put.copied(left, total, left, dst, t))
      -tail : Maybe<&1, Bytes.Bytes> = Some{Http.bytes.snd(Bytes.slice(Head.Buf(n, t), left, U32.sub(n, left)))}
      -done = Http.rv.whole(res, body, tail)
      %Equal.sym(Http.Rt, Http.rl.feed(res, left, Head.Buf(total, dst), Head.Buf(n, t)), done, full(res, total, left, dst, n, t, e)) :
        {observe(Con{s, xs}, closed, head, _) == observe(xs, closed, head, next(head, _, Bytes.from_string(s))) : Http.Frame}
      observe_next(s, xs, closed, head, Http.RtDone{Http.Res{status, headers, Head.Buf(total, Put.copied(left, total, left, dst, t))},
        Some{Http.bytes.snd(Bytes.slice(Head.Buf(n, t), left, U32.sub(n, left)))}})

def reads_pair(+a: String, +b: String, +xs: List<&2, String>, +closed: Bool, +head: Bool, res: Http.Res,
    +total: U32, +left: U32, +dst: Tree.Tree<U32>, +limit: Nat,
    canon: Head.Canon(total, dst), size: Head.Bounded(total, limit), +sum: Input.TextBound(a ++ b, limit),
    +fits: MNat.le(limit, Lemmas.pow2(32n)), within: MNat.le(U32.to_nat(left), U32.to_nat(total))) ->
    {observe(Con{a, Con{b, xs}}, closed, head, Http.RtMore{Http.RvLen{res, left, Head.Buf(total, dst)}}) ==
      observe(Con{a ++ b, xs}, closed, head, Http.RtMore{Http.RvLen{res, left, Head.Buf(total, dst)}}) : Http.Frame}:
  Http.Res{+status, +headers, old} = res
  -res : Http.Res = Http.Res{status, headers, old}
  -start = Head.Buf(total, dst)
  +na = Local.count(a, 0)
  +nb = Local.count(b, 0)
  +ta = Packed.from_string(a)
  +tb = Packed.from_string(b)
  -joined = Http.rl.feed(res, left, start, Bytes.from_string(a ++ b))
  %Equal.sym(Bytes.Bytes, Bytes.from_string(a), Input.pack(a), Input.from_pack(a)) :
    {observe(Con{b, xs}, closed, head, Http.rl.feed(res, left, start, _)) == observe(xs, closed, head, joined) : Http.Frame}
  -fp = Http.rl.feed(res, left, start, Input.pack(a))
  %Equal.sym(Http.Frame, observe(Con{b, xs}, closed, head, fp), observe(xs, closed, head, next(head, fp, Bytes.from_string(b))),
      observe_next_read(U32.is_lt(na, left), b, xs, closed, head, status, headers, old, total, left, dst, na, ta, {==})) :
    {_ == observe(xs, closed, head, joined) : Http.Frame}
  %Input.append(a, b, limit, sum, fits) :
    {observe(xs, closed, head, next(head, fp, Bytes.from_string(b))) == observe(xs, closed, head, Http.rl.feed(res, left, start, _)) : Http.Frame}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(a), Input.pack(a), Input.from_pack(a)) :
    {observe(xs, closed, head, next(head, fp, Bytes.from_string(b))) ==
      observe(xs, closed, head, Http.rl.feed(res, left, start, Bytes.append(_, Bytes.from_string(b)))) : Http.Frame}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(b), Input.pack(b), Input.from_pack(b)) :
    {observe(xs, closed, head, next(head, Http.rl.feed(res, left, start, Input.pack(a)), _)) ==
      observe(xs, closed, head, Http.rl.feed(res, left, start, Bytes.append(Input.pack(a), _))) : Http.Frame}
  %Equal.sym(Bytes.Bytes, Bytes.append(Input.pack(a), Input.pack(b)), Head.Buf(U32.add(na, nb), Packed.append(na, ta, nb, tb)), Hub.append_bridge(na, ta, nb, tb)) :
    {observe(xs, closed, head, next(head, Http.rl.feed(res, left, start, Input.pack(a)), Input.pack(b))) ==
      observe(xs, closed, head, Http.rl.feed(res, left, start, _)) : Http.Frame}
  pair(xs, closed, head, Http.Res{status, headers, old}, total, left, dst, na, ta, nb, tb, limit, canon,
    Input.from_canonical(a, limit, Input.prefix_bound(a, b, limit, sum), fits),
    Input.from_canonical(b, limit, Input.suffix_bound(a, b, limit, sum), fits),
    size, Input.sum_words(a, b, limit, sum, fits), fits, within)

# Start with the bytes already behind the parsed head, including an empty tail.
def reads_from(+xs: List<&2, String>, +a: String, +closed: Bool, +head: Bool, +status: U32, +headers: Map<&2, List<&2, String>>,
    +total: U32, +left: U32, +dst: Tree.Tree<U32>, +limit: Nat,
    +canon: Head.Canon(total, dst), +size: Head.Bounded(total, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +within: MNat.le(U32.to_nat(left), U32.to_nat(total)), +sum: Input.TextBound(a ++ Close.flatten(xs), limit)) ->
    {observe(Con{a, xs}, closed, head, Http.RtMore{Http.RvLen{Http.Res{status, headers, Bytes.new(0)}, left, Head.Buf(total, dst)}}) ==
      observe([a ++ Close.flatten(xs)], closed, head, Http.RtMore{Http.RvLen{Http.Res{status, headers, Bytes.new(0)}, left, Head.Buf(total, dst)}}) : Http.Frame}:
  match xs:
    case Nil{}:
      -start : Http.Rt = Http.RtMore{Http.RvLen{Http.Res{status, headers, Bytes.new(0)}, left, Head.Buf(total, dst)}}
      Equal.cong(String, Http.Frame, s => observe([s], closed, head, start), a, a ++ "",
        Equal.sym(String, a ++ "", a, Chunk.append_nil(a)))
    case Con{+b, +rest}:
      +c = Close.flatten(rest)
      +assoc = Packed.append_assoc(a, b, c)
      +bound : Input.TextBound((a ++ b) ++ c, limit) = (
        %Equal.sym(String, (a ++ b) ++ c, a ++ (b ++ c), assoc) : Input.TextBound(_, limit)
        sum)
      -start : Http.Rt = Http.RtMore{Http.RvLen{Http.Res{status, headers, Bytes.new(0)}, left, Head.Buf(total, dst)}}
      %assoc : {observe(Con{a, Con{b, rest}}, closed, head, start) == observe([_], closed, head, start) : Http.Frame}
      Equal.trans(Http.Frame, observe(Con{a, Con{b, rest}}, closed, head, start), observe(Con{a ++ b, rest}, closed, head, start),
        observe([(a ++ b) ++ c], closed, head, start),
        reads_pair(a, b, rest, closed, head, Http.Res{status, headers, Bytes.new(0)}, total, left, dst, limit, canon, size,
          Input.prefix_bound(a ++ b, c, limit, bound), fits, within),
        reads_from(rest, a ++ b, closed, head, status, headers, total, left, dst, limit, canon, size, fits, within, bound))
