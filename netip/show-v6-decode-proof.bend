import Base
import bend-mathlib@0.8.0.0/bool.bend as B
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

def app.nil(+xs: List<&2, U32>) -> {app(xs, Nil{}) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +tail}:
      Equal.cong(List<&2, U32>, List<&2, U32>, t => x <> t, app(tail, Nil{}), tail, app.nil(tail))

def zeros(k: Nat) -> List<&2, U32>:
  List.replicate(U32, k, 0)

def expanded(+a: List<&2, U32>, +k: Nat, +b: List<&2, U32>) -> List<&2, U32>:
  app(a, app(zeros(k), b))

def gap.length(+n: Nat, +k: Nat, e: {Nat.add(n, k) == 8n : Nat}) -> {Nat.sub(8n, n) == k : Nat}:
  %e : {Nat.sub(_, n) == k : Nat}
  N.add_sub_cancel_left(n, k)

def gap.room(+n: Nat, +p: Nat, e: {Nat.add(n, 1n+p) == 8n : Nat}) -> N.le(n, 7n):
  N.le_of_lt_succ(n, 7n, (%e : N.lt(n, _); N.lt_add_of_pos_right(n, p)))

def acc(xs: List<&2, U32>, ys: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      ys
    case Con{x, t}:
      acc(t, x <> ys)

def slots(xs: List<&2, U32>) -> Netip.Slots:
  match xs:
    case Nil{}:
      Netip.Slots{0, 0, 0, 0, 0, 0, 0, 0}
    case Con{x, t}:
      Netip.push(slots(t), x)

def len.acc(+xs: List<&2, U32>, +a: List<&2, U32>) -> {len(acc(xs, a)) == Nat.add(len(xs), len(a)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(Nat, len(acc(t, x <> a)), Nat.add(len(t), 1n+len(a)), 1n+Nat.add(len(t), len(a)), len.acc(t, x <> a), N.add_succ(len(t), len(a)))

def len.rev(+xs: List<&2, U32>) -> {len(acc(xs, Nil{})) == len(xs) : Nat}:
  %N.add_zero(len(xs)) : {len(acc(xs, Nil{})) == _ : Nat}
  len.acc(xs, Nil{})

def pushes(+xs: List<&2, U32>, +a: List<&2, U32>, +n: Nat) ->
  {P.pushes(xs, Netip.Walk{n, None{}, slots(a)}) == Netip.Walk{Nat.add(len(xs), n), None{}, slots(acc(xs, a))} : Netip.Walk}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %N.add_succ(len(t), n) : {P.pushes(t, Netip.Walk{1n+n, None{}, slots(x <> a)}) == Netip.Walk{_, None{}, slots(acc(t, x <> a))} : Netip.Walk}
      pushes(t, x <> a, 1n+n)

def pushes.start(+xs: List<&2, U32>) -> {P.pushes(xs, Netip.start()) == Netip.Walk{len(xs), None{}, slots(acc(xs, Nil{}))} : Netip.Walk}:
  %N.add_zero(len(xs)) : {P.pushes(xs, Netip.start()) == Netip.Walk{_, None{}, slots(acc(xs, Nil{}))} : Netip.Walk}
  pushes(xs, Nil{}, 0n)

def pushes.post(+xs: List<&2, U32>, +a: List<&2, U32>, +n: Nat, +p: Nat) ->
  {P.pushes(xs, Netip.Walk{n, Some{p}, slots(a)}) == Netip.Walk{Nat.add(len(xs), n), Some{Nat.add(len(xs), p)}, slots(acc(xs, a))} : Netip.Walk}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +s = slots(acc(t, x <> a))
      +w = P.pushes(t, Netip.Walk{1n+n, Some{1n+p}, slots(x <> a)})
      %N.add_succ(len(t), n) : {w == Netip.Walk{_, Some{1n+Nat.add(len(t), p)}, s} : Netip.Walk}
      %N.add_succ(len(t), p) : {w == Netip.Walk{Nat.add(len(t), 1n+n), Some{_}, s} : Netip.Walk}
      pushes.post(t, x <> a, 1n+n, 1n+p)

def pad.one(+xs: List<&2, U32>, +x: U32, +p: Nat, +k: Nat, limit: N.le(len(xs), 7n)) ->
  {Netip.pad(1n+p, k, slots(x <> xs)) == Netip.push(Netip.pad(p, k, slots(xs)), x) : Netip.Slots}:
  match xs:
    case Nil{}:
      {==}
    case Con{a, Nil{}}:
      {==}
    case Con{a, Con{b, Nil{}}}:
      {==}
    case Con{a, Con{b, Con{c, Nil{}}}}:
      {==}
    case Con{a, Con{b, Con{c, Con{d, Nil{}}}}}:
      {==}
    case Con{a, Con{b, Con{c, Con{d, Con{e, Nil{}}}}}}:
      {==}
    case Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Nil{}}}}}}}:
      {==}
    case Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Nil{}}}}}}}}:
      {==}
    case Con{+a, Con{+b, Con{+c, Con{+d, Con{+e, Con{+f, Con{+g, Con{+h, +t}}}}}}}}:
      +xs : List<&2, U32> = a <> b <> c <> d <> e <> f <> g <> h <> t
      Empty.absurd({Netip.pad(1n+p, k, slots(x <> xs)) == Netip.push(Netip.pad(p, k, slots(xs)), x) : Netip.Slots}, B.false_ne_true()(limit))

def pad.move(+xs: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>, +p: Nat, +k: Nat,
  +h: N.le(Nat.add(len(xs), len(a)), 7n), e: {Netip.pad(p, k, slots(a)) == slots(b) : Netip.Slots}) ->
  {Netip.pad(Nat.add(len(xs), p), k, slots(acc(xs, a))) == slots(acc(xs, b)) : Netip.Slots}:
  match xs:
    case Nil{}:
      e
    case Con{+x, +t}:
      +room = N.le_trans(len(a), Nat.add(len(t), len(a)), 7n, N.le_add_left(len(a), len(t)), N.le_trans(Nat.add(len(t), len(a)), 1n+Nat.add(len(t), len(a)), 7n, N.le_succ(Nat.add(len(t), len(a))), h))
      +step = Equal.trans(Netip.Slots, Netip.pad(1n+p, k, slots(x <> a)), Netip.push(Netip.pad(p, k, slots(a)), x), slots(x <> b),
        pad.one(a, x, p, k, room), Equal.cong(Netip.Slots, Netip.Slots, s => Netip.push(s, x), Netip.pad(p, k, slots(a)), slots(b), e))
      %N.add_succ(len(t), p) : {Netip.pad(_, k, slots(acc(t, x <> a))) == slots(acc(t, x <> b)) : Netip.Slots}
      pad.move(t, x <> a, x <> b, 1n+p, k, (%Equal.sym(Nat, Nat.add(len(t), 1n+len(a)), 1n+Nat.add(len(t), len(a)), N.add_succ(len(t), len(a))) : N.le(_, 7n); h), step)

def pad.zeros(+k: Nat, +a: List<&2, U32>) -> {Netip.zeros(k, slots(a)) == slots(acc(zeros(k), a)) : Netip.Slots}:
  match k:
    case 0n:
      {==}
    case 1n+ +p:
      pad.zeros(p, 0 <> a)

def pad(+post: List<&2, U32>, +a: List<&2, U32>, +k: Nat, h: N.le(Nat.add(len(post), len(a)), 7n)) ->
  {Netip.pad(len(post), k, slots(acc(post, a))) == slots(acc(post, acc(zeros(k), a))) : Netip.Slots}:
  %N.add_zero(len(post)) : {Netip.pad(_, k, slots(acc(post, a))) == slots(acc(post, acc(zeros(k), a))) : Netip.Slots}
  pad.move(post, a, acc(zeros(k), a), 0n, k, h, pad.zeros(k, a))

def acc.app(+xs: List<&2, U32>, +ys: List<&2, U32>, +a: List<&2, U32>) -> {acc(app(xs, ys), a) == acc(ys, acc(xs, a)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      acc.app(t, ys, x <> a)

def words(gs: List<&2, U32>) -> Maybe<&2, Netip.Addr>:
  Netip.pack(slots(acc(gs, Nil{})))

def pack.gap(+pre: List<&2, U32>, +post: List<&2, U32>, +k: Nat) ->
  {Netip.pack(slots(acc(post, acc(zeros(k), acc(pre, Nil{}))))) == words(expanded(pre, k, post)) : Maybe<&2, Netip.Addr>}:
  +a = acc(pre, Nil{})
  +tail = app(zeros(k), post)
  +eq = Equal.trans(List<&2, U32>, acc(expanded(pre, k, post), Nil{}), acc(tail, a), acc(post, acc(zeros(k), a)),
    acc.app(pre, tail, Nil{}), acc.app(zeros(k), post, a))
  Equal.sym(Maybe<&2, Netip.Addr>, words(expanded(pre, k, post)), Netip.pack(slots(acc(post, acc(zeros(k), a)))),
    Equal.cong(List<&2, U32>, Maybe<&2, Netip.Addr>, xs => Netip.pack(slots(xs)), acc(expanded(pre, k, post), Nil{}), acc(post, acc(zeros(k), a)), eq))

def fill.gap(+pre: List<&2, U32>, +post: List<&2, U32>, +p: Nat, +e: {Nat.add(Nat.add(len(pre), len(post)), 1n+p) == 8n : Nat}) ->
  {Netip.fill(P.pushes(post, Netip.Walk{len(pre), Some{0n}, slots(acc(pre, Nil{}))})) == words(expanded(pre, 1n+p, post)) : Maybe<&2, Netip.Addr>}:
  +a = acc(pre, Nil{})
  +s = slots(acc(post, a))
  +dst = words(expanded(pre, 1n+p, post))
  +n = Nat.add(len(post), len(pre))
  +k : Nat = 1n+p
  +total : {Nat.add(n, k) == 8n : Nat} = (%Equal.sym(Nat, n, Nat.add(len(pre), len(post)), N.add_comm(len(post), len(pre))) : {Nat.add(_, k) == 8n : Nat}; e)
  +room = gap.room(n, p, total)
  +fits : N.le(Nat.add(len(post), len(a)), 7n) = (%Equal.sym(Nat, len(a), len(pre), len.rev(pre)) : N.le(Nat.add(len(post), _), 7n); room)
  %Equal.sym(Netip.Walk, P.pushes(post, Netip.Walk{len(pre), Some{0n}, slots(a)}), Netip.Walk{n, Some{Nat.add(len(post), 0n)}, s}, pushes.post(post, a, len(pre), 0n)) :
    {Netip.fill(_) == dst : Maybe<&2, Netip.Addr>}
  %Equal.sym(Nat, Nat.add(len(post), 0n), len(post), N.add_zero(len(post))) : {Netip.fill(Netip.Walk{n, Some{_}, s}) == dst : Maybe<&2, Netip.Addr>}
  %Equal.sym(Bool, Nat.is_le(n, 7n), True{}, room) : {Netip.compress(_, len(post), Nat.sub(8n, n), s) == dst : Maybe<&2, Netip.Addr>}
  %Equal.sym(Nat, Nat.sub(8n, n), k, gap.length(n, k, total)) : {Netip.pack(Netip.pad(len(post), _, s)) == dst : Maybe<&2, Netip.Addr>}
  %Equal.sym(Netip.Slots, Netip.pad(len(post), k, s), slots(acc(post, acc(zeros(k), a))), pad(post, a, k, fits)) : {Netip.pack(_) == dst : Maybe<&2, Netip.Addr>}
  pack.gap(pre, post, k)

def gap.start(+pre: List<&2, U32>, +post: List<&2, U32>, r: F.Ready(pre)) ->
  {Netip.parse(F.gap(pre, post)) == P.scan(F.plain(post), Netip.Walk{len(pre), Some{0n}, slots(acc(pre, Nil{}))}) : Maybe<&2, Netip.Addr>}:
  match pre:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +pre : List<&2, U32> = x <> t
      +s : String = SCon{F.colon(), F.plain(post)}
      +w : Netip.Walk = Netip.Walk{len(pre), None{}, slots(acc(pre, Nil{}))}
      Equal.trans(Maybe<&2, Netip.Addr>, Netip.parse(F.gap(pre, post)), P.scan(s, P.pushes(pre, Netip.start())), P.scan(s, w),
        P.before(pre, Netip.start(), s, r), Equal.cong(Netip.Walk, Maybe<&2, Netip.Addr>, v => P.scan(s, v), P.pushes(pre, Netip.start()), w, pushes.start(pre)))

def parse.gap(+pre: List<&2, U32>, +post: List<&2, U32>, +p: Nat, r: F.Ready(pre), h: F.Ready(post),
  total: {Nat.add(Nat.add(len(pre), len(post)), 1n+p) == 8n : Nat}) ->
  {Netip.parse(F.gap(pre, post)) == words(expanded(pre, 1n+p, post)) : Maybe<&2, Netip.Addr>}:
  +s = slots(acc(pre, Nil{}))
  +w : Netip.Walk = Netip.Walk{len(pre), Some{0n}, s}
  +mid = P.scan(F.plain(post), w)
  +dst = words(expanded(pre, 1n+p, post))
  %Equal.sym(Maybe<&2, Netip.Addr>, Netip.parse(F.gap(pre, post)), mid, gap.start(pre, post, r)) : {_ == dst : Maybe<&2, Netip.Addr>}
  Equal.trans(Maybe<&2, Netip.Addr>, mid, Netip.fill(P.pushes(post, w)), dst, P.post(post, len(pre), s, h), fill.gap(pre, post, p, total))

def parse.plain(+x: U32, +t: List<&2, U32>, r: F.Ready(x <> t), size: {len(x <> t) == 8n : Nat}) ->
  {Netip.parse(F.plain(x <> t)) == words(x <> t) : Maybe<&2, Netip.Addr>}:
  +gs : List<&2, U32> = x <> t
  +s = slots(acc(gs, Nil{}))
  %Equal.sym(Maybe<&2, Netip.Addr>, Netip.parse(F.plain(gs)), Netip.fill(P.pushes(gs, Netip.start())), P.plain(t, x, Netip.start(), r)) : {_ == words(gs) : Maybe<&2, Netip.Addr>}
  %Equal.sym(Netip.Walk, P.pushes(gs, Netip.start()), Netip.Walk{len(gs), None{}, s}, pushes.start(gs)) : {Netip.fill(_) == words(gs) : Maybe<&2, Netip.Addr>}
  %Equal.sym(Nat, len(gs), 8n, size) : {Netip.fill(Netip.Walk{_, None{}, s}) == words(gs) : Maybe<&2, Netip.Addr>}
  {==}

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

def groups.join(+a: U32, +b: U32, +c: U32, +d: U32) -> {words(Netip.groups(a, b, c, d)) == Some{Netip.V6{a, b, c, d}} : Maybe<&2, Netip.Addr>}:
  %Equal.sym(U32, pack(a), a, W.join(a, 16, {==})) : {Some{Netip.V6{_, pack(b), pack(c), pack(d)}} == Some{Netip.V6{a, b, c, d}} : Maybe<&2, Netip.Addr>}
  %Equal.sym(U32, pack(b), b, W.join(b, 16, {==})) : {Some{Netip.V6{a, _, pack(c), pack(d)}} == Some{Netip.V6{a, b, c, d}} : Maybe<&2, Netip.Addr>}
  %Equal.sym(U32, pack(c), c, W.join(c, 16, {==})) : {Some{Netip.V6{a, b, _, pack(d)}} == Some{Netip.V6{a, b, c, d}} : Maybe<&2, Netip.Addr>}
  %Equal.sym(U32, pack(d), d, W.join(d, 16, {==})) : {Some{Netip.V6{a, b, c, _}} == Some{Netip.V6{a, b, c, d}} : Maybe<&2, Netip.Addr>}
  {==}
