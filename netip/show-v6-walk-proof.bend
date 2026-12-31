import Base
import ./netip.bend as Netip
import ./show-string-proof.bend as S
import ./show-v6-fields-proof.bend as F
import ./show-hex-proof.bend as H
import bend-mathlib@0.8.0.0/bool.bend as B

def impossible(+x: U32, e: {None{} == Some{x} : Maybe<&2, U32>}) -> Empty:
  B.false_ne_true()(Equal.cong(Maybe<&2, U32>, Bool, m => Maybe.is_some(&2, U32, m), None{}, Some{x}, e))

def mid(+f: Netip.Field, +x: U32, +w: Netip.Walk, h: {Netip.hex(f) == Some{x} : Maybe<&2, U32>}) ->
  {Netip.colon(f, Netip.Groups{w}) == Netip.Groups{Netip.add(w, x)} : Netip.State}:
  match f:
    case Netip.Blank{}:
      Empty.absurd({Netip.gap(Netip.Groups{w}) == Netip.Groups{Netip.add(w, x)} : Netip.State}, impossible(x, h))
    case Netip.One{+a}:
      Equal.cong(Maybe<&2, U32>, Netip.State, m => Netip.group(w, m), Netip.hex(Netip.One{a}), Some{x}, h)
    case Netip.Two{+a, +b}:
      Equal.cong(Maybe<&2, U32>, Netip.State, m => Netip.group(w, m), Netip.hex(Netip.Two{a, b}), Some{x}, h)
    case Netip.Three{+a, +b, +c}:
      Equal.cong(Maybe<&2, U32>, Netip.State, m => Netip.group(w, m), Netip.hex(Netip.Three{a, b, c}), Some{x}, h)
    case Netip.Four{+a, +b, +c, +d}:
      Equal.cong(Maybe<&2, U32>, Netip.State, m => Netip.group(w, m), Netip.hex(Netip.Four{a, b, c, d}), Some{x}, h)
    case Netip.Long{}:
      Equal.cong(Maybe<&2, U32>, Netip.State, m => Netip.group(w, m), Netip.hex(Netip.Long{}), Some{x}, h)

def last(+f: Netip.Field, +x: U32, +w: Netip.Walk, h: {Netip.hex(f) == Some{x} : Maybe<&2, U32>}) ->
  {Netip.finish.hex(f, w) == Netip.fill(Netip.add(w, x)) : Maybe<&2, Netip.Addr>}:
  match f:
    case Netip.Blank{}:
      Empty.absurd({Netip.trail(w) == Netip.fill(Netip.add(w, x)) : Maybe<&2, Netip.Addr>}, impossible(x, h))
    case Netip.One{+a}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, Netip.Addr>, m => Netip.finish.group(w, m), Netip.hex(Netip.One{a}), Some{x}, h)
    case Netip.Two{+a, +b}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, Netip.Addr>, m => Netip.finish.group(w, m), Netip.hex(Netip.Two{a, b}), Some{x}, h)
    case Netip.Three{+a, +b, +c}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, Netip.Addr>, m => Netip.finish.group(w, m), Netip.hex(Netip.Three{a, b, c}), Some{x}, h)
    case Netip.Four{+a, +b, +c, +d}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, Netip.Addr>, m => Netip.finish.group(w, m), Netip.hex(Netip.Four{a, b, c, d}), Some{x}, h)
    case Netip.Long{}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, Netip.Addr>, m => Netip.finish.group(w, m), Netip.hex(Netip.Long{}), Some{x}, h)

def cursor(w: Netip.Walk) -> Netip.Cursor():
  (Netip.Groups{w}, Netip.Blank{})

def scan(s: String, w: Netip.Walk) -> Maybe<&2, Netip.Addr>:
  Netip.address(Netip.scan(s, cursor(w)))

def pushes(gs: List<&2, U32>, w: Netip.Walk) -> Netip.Walk:
  match gs:
    case Nil{}:
      w
    case Con{x, t}:
      pushes(t, Netip.add(w, x))

def advance(+s: String, +x: U32, +t: String, +w: Netip.Walk, h: H.Text(x, s)) ->
  {scan(s ++ SCon{F.colon(), t}, w) == scan(t, Netip.add(w, x)) : Maybe<&2, Netip.Addr>}:
  (rd, dot, slash, colon) = h
  +u : Netip.Cursor() = (Netip.Groups{w}, S.field(s))
  +tail : String = SCon{F.colon(), t}
  +e = S.scan(s, Netip.Groups{w}, Netip.Blank{}, dot, slash, colon)
  %Equal.sym(Netip.Cursor(), Netip.scan(s ++ tail, cursor(w)), Netip.scan(tail, u), S.followed(s, tail, cursor(w), u, e)) :
    {Netip.address(_) == scan(t, Netip.add(w, x)) : Maybe<&2, Netip.Addr>}
  Equal.cong(Netip.State, Maybe<&2, Netip.Addr>, st => Netip.address(Netip.scan(t, (st, Netip.Blank{}))),
    Netip.colon(S.field(s), Netip.Groups{w}), Netip.Groups{Netip.add(w, x)}, mid(S.field(s), x, w, rd))

def end(+s: String, +x: U32, +w: Netip.Walk, h: H.Text(x, s)) ->
  {scan(s ++ SNil{}, w) == Netip.fill(Netip.add(w, x)) : Maybe<&2, Netip.Addr>}:
  (rd, dot, slash, colon) = h
  %Equal.sym(String, s ++ SNil{}, s, S.append.nil(s)) : {scan(_, w) == Netip.fill(Netip.add(w, x)) : Maybe<&2, Netip.Addr>}
  %Equal.sym(Netip.Cursor(), Netip.scan(s, cursor(w)), (Netip.Groups{w}, S.field(s)), S.scan(s, Netip.Groups{w}, Netip.Blank{}, dot, slash, colon)) :
    {Netip.address(_) == Netip.fill(Netip.add(w, x)) : Maybe<&2, Netip.Addr>}
  last(S.field(s), x, w, rd)

def plain(+t: List<&2, U32>, +x: U32, +w: Netip.Walk, r: F.Ready(x <> t)) ->
  {scan(F.plain(x <> t), w) == Netip.fill(pushes(x <> t, w)) : Maybe<&2, Netip.Addr>}:
  match t:
    case Nil{}:
      (h, rest) = r
      end(Netip.hex.group(x), x, w, h)
    case Con{+y, +ys}:
      (h, rest) = r
      +s = F.plain(y <> ys)
      Equal.trans(Maybe<&2, Netip.Addr>, scan(F.plain(x <> y <> ys), w), scan(s, Netip.add(w, x)), Netip.fill(pushes(x <> y <> ys, w)),
        advance(Netip.hex.group(x), x, s, w, h), plain(ys, y, Netip.add(w, x), rest))

def before(+xs: List<&2, U32>, +w: Netip.Walk, +s: String, r: F.Ready(xs)) ->
  {scan(F.before(xs, s), w) == scan(s, pushes(xs, w)) : Maybe<&2, Netip.Addr>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      (h, rest) = r
      +u = F.before(t, s)
      Equal.trans(Maybe<&2, Netip.Addr>, scan(F.before(x <> t, s), w), scan(u, Netip.add(w, x)), scan(s, pushes(x <> t, w)),
        advance(Netip.hex.group(x), x, u, w, h), before(t, Netip.add(w, x), s, rest))

def post(+xs: List<&2, U32>, +n: Nat, +s: Netip.Slots, r: F.Ready(xs)) ->
  {scan(F.plain(xs), Netip.Walk{n, Some{0n}, s}) == Netip.fill(pushes(xs, Netip.Walk{n, Some{0n}, s})) : Maybe<&2, Netip.Addr>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      plain(t, x, Netip.Walk{n, Some{0n}, s}, r)
