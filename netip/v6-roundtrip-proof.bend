import Base
import ./netip.bend as Netip
import ./v6-run-model.bend as Model
import ./v6-run-proof.bend as Run
import ./v6-run-witness.bend as W
import ./v6-render-index-proof.bend as R
import ./v6-render-shape-proof.bend as Shape
import ./show-v6-fields-proof.bend as F
import ./show-v6-decode-proof.bend as D
import ./show-v4-word-proof.bend as WordProof
import ./show-string-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def len.app(+a: List<&2, U32>, +b: List<&2, U32>) -> {D.len(D.app(a, b)) == Nat.add(D.len(a), D.len(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, n => 1n+n, D.len(D.app(t, b)), Nat.add(D.len(t), D.len(b)), len.app(t, b))

def len.zeros(+k: Nat) -> {D.len(D.zeros(k)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, D.len(D.zeros(p)), p, len.zeros(p))

def len.expanded(+a: List<&2, U32>, +b: List<&2, U32>, +k: Nat) ->
  {D.len(D.expanded(a, k, b)) == Nat.add(Nat.add(D.len(a), k), D.len(b)) : Nat}:
  +p = D.len(a)
  +q = D.len(b)
  +rest = D.app(D.zeros(k), b)
  %Equal.sym(Nat, D.len(D.expanded(a, k, b)), Nat.add(p, D.len(rest)), len.app(a, rest)) : {_ == Nat.add(Nat.add(p, k), q) : Nat}
  %Equal.sym(Nat, D.len(rest), Nat.add(D.len(D.zeros(k)), q), len.app(D.zeros(k), b)) : {Nat.add(p, _) == Nat.add(Nat.add(p, k), q) : Nat}
  %Equal.sym(Nat, D.len(D.zeros(k)), k, len.zeros(k)) : {Nat.add(p, Nat.add(_, q)) == Nat.add(Nat.add(p, k), q) : Nat}
  N.add_assoc_sym(p, k, q)

def width.expand(+a: List<&2, U32>, +b: List<&2, U32>, +k: Nat, h: {D.len(D.expanded(a, k, b)) == 8n : Nat}) ->
  N.le(Nat.add(D.len(a), k), 8n):
  %h : N.le(Nat.add(D.len(a), k), _)
  %Equal.sym(Nat, D.len(D.expanded(a, k, b)), Nat.add(Nat.add(D.len(a), k), D.len(b)), len.expanded(a, b, k)) : N.le(Nat.add(D.len(a), k), _)
  N.le_add_right(Nat.add(D.len(a), k), D.len(b))

def width.order(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(a, c), b) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), N.add_assoc(a, b, c)) : {_ == Nat.add(Nat.add(a, c), b) : Nat}
  %Equal.sym(Nat, Nat.add(b, c), Nat.add(c, b), N.add_comm(b, c)) : {Nat.add(a, _) == Nat.add(Nat.add(a, c), b) : Nat}
  N.add_assoc_sym(a, c, b)

def width.parse(+a: List<&2, U32>, +b: List<&2, U32>, +k: Nat, h: {D.len(D.expanded(a, k, b)) == 8n : Nat}) ->
  {Nat.add(Nat.add(D.len(a), D.len(b)), k) == 8n : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(D.len(a), D.len(b)), k), Nat.add(Nat.add(D.len(a), k), D.len(b)), width.order(D.len(a), D.len(b), k)) : {_ == 8n : Nat}
  %len.expanded(a, b, k) : {_ == 8n : Nat}
  h

def word.width(+n: Nat, h: N.le(n, 8n)) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  L.u32_to_from_nat(n, R.lim.small(n, h))

def long.word(+p: Nat, e: {U32.to_nat(U32.from_nat(2n+p)) == 2n+p : Nat}) -> {U32.is_ge(U32.from_nat(2n+p), 2) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(U32.from_nat(2n+p), 2), Nat.cmp(2n+p, 2n), R.cmp.nat(U32.from_nat(2n+p), 2, 2n+p, 2n, e, {==})) :
    {Cmp.is_ge(_) == True{} : Bool}
  N.ge_of_le(2n+p, 2n, N.le_add_right(2n, p))

def chosen(+gs: List<&2, U32>, +s: Nat, +k: Nat) -> String:
  +a = U32.from_nat(s)
  +b = U32.from_nat(k)
  +long = U32.is_ge(b, 2)
  Netip.v6.render(gs, 0, Bool.pick(U32, long, a, 8), Bool.pick(U32, long, b, 0))

def show.expanded(+pre: List<&2, U32>, +post: List<&2, U32>, +p: Nat, +same: {D.len(D.expanded(pre, 2n+p, post)) == 8n : Nat}) ->
  {chosen(D.expanded(pre, 2n+p, post), D.len(pre), 2n+p) == F.gap(pre, post) : String}:
  +gs = D.expanded(pre, 2n+p, post)
  +s = D.len(pre)
  +k : Nat = 2n+p
  +end = Nat.add(s, k)
  +fits = width.expand(pre, post, k, same)
  +hs = N.le_trans(s, end, 8n, N.le_add_right(s, k), fits)
  +hk = N.le_trans(k, end, 8n, N.le_add_left(k, s), fits)
  +es = word.width(s, hs)
  +ek = word.width(k, hk)
  +a = U32.from_nat(s)
  +b = U32.from_nat(k)
  +end_eq = WordProof.add.model(a, b, s, k, es, ek, R.lim.small(end, fits))
  +size : N.le(D.len(gs), 8n) = (%Equal.sym(Nat, D.len(gs), 8n, same) : N.le(_, 8n); N.le_refl(8n))
  %Equal.sym(Bool, U32.is_ge(b, 2), True{}, long.word(p, ek)) :
    {Netip.v6.render(gs, 0, Bool.pick(U32, _, a, 8), Bool.pick(U32, _, b, 0)) == F.gap(pre, post) : String}
  Equal.trans(String, Netip.v6.render(gs, 0, a, b), R.render(gs, 0n, s, end), F.gap(pre, post),
    R.render.model(gs, 0n, s, end, a, b, es, end_eq, size), Shape.compress(pre, post, 1n+p))

def show.plain(+gs: List<&2, U32>, +size: {D.len(gs) == 8n : Nat}) -> {Netip.v6.render(gs, 0, 8, 0) == F.plain(gs) : String}:
  match gs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +s : Nat = 1n+D.len(t)
      +room : N.le(s, 8n) = (%Equal.sym(Nat, s, 8n, size) : N.le(_, 8n); N.le_refl(8n))
      +e : {U32.to_nat(8) == s : Nat} = Equal.sym(Nat, s, 8n, size)
      Equal.trans(String, Netip.v6.render(x <> t, 0, 8, 0), R.render(x <> t, 0n, s, s), F.plain(x <> t), R.render.model(x <> t, 0n, s, s, 8, 0, e, e, room), Shape.plain(x, t))

def choose.render(+gs: List<&2, U32>, +s: Nat, k: Nat, size: {D.len(gs) == 8n : Nat}, r: W.window.len(gs, 0n, s, k)) ->
  {chosen(gs, s, k) == W.text.len(gs, s, k) : String}:
  match k:
    case 0n:
      show.plain(gs, size)
    case 1n:
      show.plain(gs, size)
    case 2n+ +p:
      (+pre, +post, start, +split) = r
      +out = D.expanded(pre, 2n+p, post)
      +idx = D.len(pre)
      %Equal.sym(List<&2, U32>, gs, out, split) : {chosen(_, s, 2n+p) == W.text.len(_, s, 2n+p) : String}
      %Equal.sym(Nat, s, idx, start) : {chosen(out, _, 2n+p) == W.text.len(out, _, 2n+p) : String}
      Equal.trans(String, chosen(out, idx, 2n+p), F.gap(pre, post), W.text.len(out, idx, 2n+p),
        show.expanded(pre, post, p, (%split : {D.len(_) == 8n : Nat}; size)),
        Equal.sym(String, W.text.len(out, idx, 2n+p), F.gap(pre, post), W.text.expanded(pre, post, p)))

def spec(+a: U32, +b: U32, +c: U32, +d: U32) -> String:
  +gs = Netip.groups(a, b, c, d)
  W.text(gs, Model.best(Model.flags(gs), 0n))

def select.render(+a: U32, +b: U32, +c: U32, +d: U32, +r: Model.Run, cert: W.RunWindow(Netip.groups(a, b, c, d), 0n, r)) ->
  {Netip.v6.show.run(a, b, c, d, Model.words(r)) == W.text(Netip.groups(a, b, c, d), r) : String}:
  match r:
    case Model.Run{+s, +k}:
      choose.render(Netip.groups(a, b, c, d), s, k, {==}, cert)

def show(+a: U32, +b: U32, +c: U32, +d: U32) -> {Netip.v6.show.mapped(False{}, a, b, c, d) == spec(a, b, c, d) : String}:
  +gs = Netip.groups(a, b, c, d)
  +r = Model.best(Model.flags(gs), 0n)
  %Equal.sym(U32 & U32, Netip.zeros.best(gs, 0, 0, 0, 0, 0), Model.words(r), Run.agrees(gs, {==})) :
    {Netip.v6.show.run(a, b, c, d, _) == spec(a, b, c, d) : String}
  select.render(a, b, c, d, r, W.best(gs, 0n))

def ready.left(+pre: List<&2, U32>, +post: List<&2, U32>, r: F.Ready(D.app(pre, post))) -> F.Ready(pre):
  match pre:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (head, tail) = r
      (head, ready.left(t, post, tail))

def ready.right(+pre: List<&2, U32>, +post: List<&2, U32>, r: F.Ready(D.app(pre, post))) -> F.Ready(post):
  match pre:
    case Nil{}:
      r
    case Con{+x, +t}:
      (head, tail) = r
      ready.right(t, post, tail)

def Decoded(+gs: List<&2, U32>, +s: String) -> Data:
  +Sigma<{Netip.parse(s) == Netip.v6.words(gs) : Maybe<&2, Netip.Addr>}, _ => S.Clean(F.slash(), s)>

def decode.expanded(+pre: List<&2, U32>, +post: List<&2, U32>, +p: Nat,
  +r: F.Ready(D.expanded(pre, 1n+p, post)), size: {D.len(D.expanded(pre, 1n+p, post)) == 8n : Nat}) ->
  Decoded(D.expanded(pre, 1n+p, post), F.gap(pre, post)):
  +zs = D.zeros(1n+p)
  +a = ready.left(pre, D.app(zs, post), r)
  +b = ready.right(zs, post, ready.right(pre, D.app(zs, post), r))
  (D.parse.gap(pre, post, p, a, b, width.parse(pre, post, 1n+p, size)), F.clean.gap(pre, post, a, b))

def decode.plain(+gs: List<&2, U32>, +r: F.Ready(gs), size: {D.len(gs) == 8n : Nat}) -> Decoded(gs, F.plain(gs)):
  match gs:
    case Nil{}:
      Empty.absurd(Decoded(Nil{}, F.plain(Nil{})), N.zero_ne_succ(7n)(size))
    case Con{+x, +t}:
      match t:
        case Nil{}:
          Empty.absurd(Decoded([x], F.plain([x])), N.zero_ne_succ(6n)(Equal.cong(Nat, Nat, n => Nat.sub(n, 1n), 1n, 8n, size)))
        case Con{+y, +t}:
          (D.parse.plain(x, y, t, r), F.clean.plain(x <> y <> t, F.clean.slash(x <> y <> t, r)))

def choose.decode(+gs: List<&2, U32>, +s: Nat, k: Nat, +size: {D.len(gs) == 8n : Nat}, +r: F.Ready(gs), w: W.window.len(gs, 0n, s, k)) ->
  Decoded(gs, W.text.len(gs, s, k)):
  match k:
    case 0n:
      decode.plain(gs, r, size)
    case 1n:
      decode.plain(gs, r, size)
    case 2n+ +p:
      (+pre, +post, start, +split) = w
      +out = D.expanded(pre, 2n+p, post)
      +idx = D.len(pre)
      %Equal.sym(List<&2, U32>, gs, out, split) : Decoded(_, W.text.len(_, s, 2n+p))
      %Equal.sym(Nat, s, idx, start) : Decoded(out, W.text.len(out, _, 2n+p))
      %Equal.sym(String, W.text.len(out, idx, 2n+p), F.gap(pre, post), W.text.expanded(pre, post, p)) : Decoded(out, _)
      decode.expanded(pre, post, 1n+p,
        (%split : F.Ready(_); r),
        (%split : {D.len(_) == 8n : Nat}; size))

def decode.run(+gs: List<&2, U32>, +r: Model.Run, size: {D.len(gs) == 8n : Nat}, ready: F.Ready(gs), h: W.RunWindow(gs, 0n, r)) ->
  Decoded(gs, W.text(gs, r)):
  match r:
    case Model.Run{+s, +k}:
      choose.decode(gs, s, k, size, ready, h)

def AddressText(+a: Netip.Addr, +s: String) -> Data:
  +Sigma<{Netip.parse(s) == Some{a} : Maybe<&2, Netip.Addr>}, _ => S.Clean(F.slash(), s)>

def decode.words(+a: U32, +b: U32, +c: U32, +d: U32, h: Decoded(Netip.groups(a, b, c, d), spec(a, b, c, d))) ->
  AddressText(Netip.V6{a, b, c, d}, spec(a, b, c, d)):
  (rd, clean) = h
  (Equal.trans(Maybe<&2, Netip.Addr>, Netip.parse(spec(a, b, c, d)), Netip.v6.words(Netip.groups(a, b, c, d)), Some{Netip.V6{a, b, c, d}}, rd, D.groups.join(a, b, c, d)), clean)

def decode(+a: U32, +b: U32, +c: U32, +d: U32) -> AddressText(Netip.V6{a, b, c, d}, spec(a, b, c, d)):
  +gs = Netip.groups(a, b, c, d)
  decode.words(a, b, c, d, decode.run(gs, Model.best(Model.flags(gs), 0n), {==}, D.groups.ready(a, b, c, d), W.best(gs, 0n)))
