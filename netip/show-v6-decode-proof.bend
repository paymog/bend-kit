import Base
import ./netip.bend as Netip
import ./show-hex-proof.bend as H
import ./show-v6-fields-proof.bend as F
import ./show-v6-walk-proof.bend as P
import ./show-word-proof.bend as W
import ../bits/field-proof.bend as BitsProof
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def len(xs: List<&2, U32>) -> Nat:
  List.length(&2, U32, xs)

def app(xs: List<&2, U32>, ys: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, xs, ys)

def rev(xs: List<&2, U32>) -> List<&2, U32>:
  List.reverse(&2, U32, xs)

def app.assoc(+xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>) -> {app(app(xs, ys), zs) == app(xs, app(ys, zs)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +tail}:
      Equal.cong(List<&2, U32>, List<&2, U32>, t => x <> t, app(app(tail, ys), zs), app(tail, app(ys, zs)), app.assoc(tail, ys, zs))

def app.nil(+xs: List<&2, U32>) -> {app(xs, Nil{}) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +tail}:
      Equal.cong(List<&2, U32>, List<&2, U32>, t => x <> t, app(tail, Nil{}), tail, app.nil(tail))

def acc.app(+xs: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>) -> {P.acc(xs, app(a, b)) == app(P.acc(xs, a), b) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      acc.app(t, x <> a, b)

def rev.acc(+xs: List<&2, U32>, +ys: List<&2, U32>) -> {rev(P.acc(xs, ys)) == app(rev(ys), xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      Equal.sym(List<&2, U32>, app(rev(ys), Nil{}), rev(ys), app.nil(rev(ys)))
    case Con{+x, +t}:
      +e = acc.app(ys, Nil{}, [x])
      %app.assoc(rev(ys), [x], t) : {rev(P.acc(t, x <> ys)) == _ : List<&2, U32>}
      %e : {rev(P.acc(t, x <> ys)) == app(_, t) : List<&2, U32>}
      rev.acc(t, x <> ys)

def len.acc(+xs: List<&2, U32>, +a: List<&2, U32>) -> {len(P.acc(xs, a)) == Nat.add(len(xs), len(a)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(Nat, len(P.acc(t, x <> a)), Nat.add(len(t), 1n+len(a)), 1n+Nat.add(len(t), len(a)), len.acc(t, x <> a), N.add_succ(len(t), len(a)))

def len.rev(+xs: List<&2, U32>) -> {len(P.acc(xs, Nil{})) == len(xs) : Nat}:
  %N.add_zero(len(xs)) : {len(P.acc(xs, Nil{})) == _ : Nat}
  len.acc(xs, Nil{})

def fill.plain(+xs: List<&2, U32>) -> {Netip.v6.fill(Netip.NoGap{P.acc(xs, Nil{})}) == Netip.v6.words(xs) : Maybe<&2, Netip.Addr>}:
  Equal.cong(List<&2, U32>, Maybe<&2, Netip.Addr>, gs => Netip.v6.words(gs), rev(P.acc(xs, Nil{})), xs, rev.acc(xs, Nil{}))

def zeros(k: Nat) -> List<&2, U32>:
  List.replicate(U32, k, 0)

def expanded(+a: List<&2, U32>, +k: Nat, +b: List<&2, U32>) -> List<&2, U32>:
  app(a, app(zeros(k), b))

def gap.length(+n: Nat, +k: Nat, e: {Nat.add(n, k) == 8n : Nat}) -> {Nat.sub(8n, n) == k : Nat}:
  %e : {Nat.sub(_, n) == k : Nat}
  N.add_sub_cancel_left(n, k)

def gap.room(+n: Nat, +p: Nat, e: {Nat.add(n, 1n+p) == 8n : Nat}) -> N.le(n, 7n):
  N.le_of_lt_succ(n, 7n, (%e : N.lt(n, _); N.lt_add_of_pos_right(n, p)))

def pad(+pre: List<&2, U32>, +post: List<&2, U32>, +p: Nat,
  +n: Nat, +e: {Nat.add(n, 1n+p) == 8n : Nat}) ->
  {Netip.v6.pad(Nat.is_le(n, 7n), P.acc(pre, Nil{}), P.acc(post, Nil{}), n) == Netip.v6.words(expanded(pre, 1n+p, post)) : Maybe<&2, Netip.Addr>}:
  +a = P.acc(pre, Nil{})
  +b = P.acc(post, Nil{})
  %Equal.sym(Bool, Nat.is_le(n, 7n), True{}, gap.room(n, p, e)) :
    {Netip.v6.pad(_, a, b, n) == Netip.v6.words(expanded(pre, 1n+p, post)) : Maybe<&2, Netip.Addr>}
  %Equal.sym(List<&2, U32>, rev(a), pre, rev.acc(pre, Nil{})) :
    {Netip.v6.words(app(_, app(zeros(Nat.sub(8n, n)), rev(b)))) == Netip.v6.words(expanded(pre, 1n+p, post)) : Maybe<&2, Netip.Addr>}
  %Equal.sym(List<&2, U32>, rev(b), post, rev.acc(post, Nil{})) :
    {Netip.v6.words(app(pre, app(zeros(Nat.sub(8n, n)), _))) == Netip.v6.words(expanded(pre, 1n+p, post)) : Maybe<&2, Netip.Addr>}
  Equal.cong(Nat, Maybe<&2, Netip.Addr>, k => Netip.v6.words(expanded(pre, k, post)), Nat.sub(8n, n), 1n+p, gap.length(n, 1n+p, e))

def fill.gap(+pre: List<&2, U32>, +post: List<&2, U32>, +p: Nat, e: {Nat.add(Nat.add(len(pre), len(post)), 1n+p) == 8n : Nat}) ->
  {Netip.v6.fill(Netip.Gap{P.acc(pre, Nil{}), P.acc(post, Nil{})}) == Netip.v6.words(expanded(pre, 1n+p, post)) : Maybe<&2, Netip.Addr>}:
  +a = P.acc(pre, Nil{})
  +b = P.acc(post, Nil{})
  +lhs = Nat.add(len(a), len(b))
  +rhs = Nat.add(len(pre), len(post))
  +same : {lhs == rhs : Nat} =
    (%Equal.sym(Nat, len(a), len(pre), len.rev(pre)) : {Nat.add(_, len(b)) == rhs : Nat};
     %Equal.sym(Nat, len(b), len(post), len.rev(post)) : {Nat.add(len(pre), _) == rhs : Nat}; {==})
  %Equal.sym(Nat, lhs, rhs, same) : {Netip.v6.pad(Nat.is_le(_, 7n), a, b, _) == Netip.v6.words(expanded(pre, 1n+p, post)) : Maybe<&2, Netip.Addr>}
  pad(pre, post, p, rhs, e)

def parse.gap(+pre: List<&2, U32>, +post: List<&2, U32>, +p: Nat, +r: F.Ready(pre), +h: F.Ready(post),
  total: {Nat.add(Nat.add(len(pre), len(post)), 1n+p) == 8n : Nat}) ->
  {Netip.parse(F.gap(pre, post)) == Netip.v6.words(expanded(pre, 1n+p, post)) : Maybe<&2, Netip.Addr>}:
  +s = F.gap(pre, post)
  +dst = Netip.v6.words(expanded(pre, 1n+p, post))
  +a = F.clean.colon(pre, r)
  %Equal.sym(Bool, String.contains(s, ":"), True{}, F.colon.gap(pre, post, a)) : {Netip.parse.fam(_, s) == dst : Maybe<&2, Netip.Addr>}
  %Equal.sym(List<&2, String>, String.split(s, ':'), F.gap.parts(pre, post), F.split.gap(pre, post, a, F.clean.colon(post, h))) : {Netip.v6(_) == dst : Maybe<&2, Netip.Addr>}
  %Equal.sym(Maybe<&2, Netip.Addr>, Netip.v6(F.gap.parts(pre, post)), Netip.v6.fill(Netip.Gap{P.acc(pre, Nil{}), P.acc(post, Nil{})}), P.with_gap(pre, post, r, h)) :
    {_ == dst : Maybe<&2, Netip.Addr>}
  fill.gap(pre, post, p, total)

def parse.plain.with(+x: U32, +y: U32, +t: List<&2, U32>, +r: F.Ready(x <> y <> t), +c: F.Kids(F.colon(), x <> y <> t)) ->
  {Netip.parse(F.plain(x <> y <> t)) == Netip.v6.words(x <> y <> t) : Maybe<&2, Netip.Addr>}:
  (head, rest) = c
  +gs : List<&2, U32> = x <> y <> t
  +s = F.plain(gs)
  %Equal.sym(Bool, String.contains(s, ":"), True{}, F.colon.plain(x, y, t, head)) : {Netip.parse.fam(_, s) == Netip.v6.words(gs) : Maybe<&2, Netip.Addr>}
  %Equal.sym(List<&2, String>, String.split(s, ':'), F.fields(gs), F.split.plain(gs, c)) : {Netip.v6(_) == Netip.v6.words(gs) : Maybe<&2, Netip.Addr>}
  %Equal.sym(Maybe<&2, Netip.Addr>, Netip.v6(F.fields(gs)), Netip.v6.fill(Netip.NoGap{P.acc(gs, Nil{})}), P.no_gap(x, y <> t, r)) : {_ == Netip.v6.words(gs) : Maybe<&2, Netip.Addr>}
  fill.plain(gs)

def parse.plain(+x: U32, +y: U32, +t: List<&2, U32>, +r: F.Ready(x <> y <> t)) ->
  {Netip.parse(F.plain(x <> y <> t)) == Netip.v6.words(x <> y <> t) : Maybe<&2, Netip.Addr>}:
  parse.plain.with(x, y, t, r, F.clean.colon(x <> y <> t, r))

def high.ready(+w: U32) -> H.Text(W.hi(w, 16), Netip.hex.group(W.hi(w, 16))):
  H.group(W.hi(w, 16), W.upper.fits(w, 16, 16n, {==}, {==}))

def low.fit(+w: U32, +k: U32, +n: Nat, e: {U32.to_nat(k) == n : Nat}) -> N.lt(U32.to_nat(W.lo(w, k)), L.pow2(n)):
  %e : N.lt(U32.to_nat(W.lo(w, k)), L.pow2(_))
  BitsProof.mask_lt(w, k)

def low.ready(+w: U32) -> H.Text(W.lo(w, 16), Netip.hex.group(W.lo(w, 16))):
  H.group(W.lo(w, 16), low.fit(w, 16, 16n, {==}))

def groups.ready(+a: U32, +b: U32, +c: U32, +d: U32) -> F.Ready(Netip.groups(a, b, c, d)):
  (high.ready(a), low.ready(a), high.ready(b), low.ready(b), high.ready(c), low.ready(c), high.ready(d), low.ready(d), Unit{})

def pack(+w: U32) -> U32:
  U32.add(U32.mul(W.hi(w, 16), 65536), W.lo(w, 16))

def groups.join(+a: U32, +b: U32, +c: U32, +d: U32) -> {Netip.v6.words(Netip.groups(a, b, c, d)) == Some{Netip.V6{a, b, c, d}} : Maybe<&2, Netip.Addr>}:
  %Equal.sym(U32, pack(a), a, W.join(a, 16, {==})) : {Some{Netip.V6{_, pack(b), pack(c), pack(d)}} == Some{Netip.V6{a, b, c, d}} : Maybe<&2, Netip.Addr>}
  %Equal.sym(U32, pack(b), b, W.join(b, 16, {==})) : {Some{Netip.V6{a, _, pack(c), pack(d)}} == Some{Netip.V6{a, b, c, d}} : Maybe<&2, Netip.Addr>}
  %Equal.sym(U32, pack(c), c, W.join(c, 16, {==})) : {Some{Netip.V6{a, b, _, pack(d)}} == Some{Netip.V6{a, b, c, d}} : Maybe<&2, Netip.Addr>}
  %Equal.sym(U32, pack(d), d, W.join(d, 16, {==})) : {Some{Netip.V6{a, b, c, _}} == Some{Netip.V6{a, b, c, d}} : Maybe<&2, Netip.Addr>}
  {==}
