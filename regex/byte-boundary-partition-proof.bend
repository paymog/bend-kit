import Base
import ./byte-anchor-boundary-proof.bend as Boundary
import ./utf8-input-proof.bend as Input
import ../encoding/utf8-spec.bend as S
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N
import ./regex.bend as R
import ./utf8-aligned-proof.bend as Align
import ./byte-position-proof.bend as Pos
import ../encoding/encoding.bend as E
import ../encoding/utf8-arithmetic-proof.bend as A
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def width(c: U32) -> Nat:
  String.length(S.encode(SCon{Chr{c}, SNil{}}))

def max.three(small: Bool, c: U32) -> N.le(String.length(S.point.three(small, c, SNil{})), 4n):
  match small:
    case True{}:
      {==}
    case False{}:
      {==}

def max.two(small: Bool, +c: U32) -> N.le(String.length(S.point.two(small, c, SNil{})), 4n):
  match small:
    case True{}:
      {==}
    case False{}:
      max.three(U32.is_lt(c, 65536), c)

def max.one(ascii: Bool, +c: U32) -> N.le(String.length(S.point(ascii, c, SNil{})), 4n):
  match ascii:
    case True{}:
      {==}
    case False{}:
      max.two(U32.is_lt(c, 2048), c)

def Lane(+n: Nat) -> Data:
  +Sigma<Boundary.Back, d => {n == U32.to_nat(Boundary.off(d)) : Nat}>

def lane(n: Nat, h: N.lt(n, 4n)) -> Lane(n):
  match n:
    case 0n:
      (Boundary.AtLead{}, {==})
    case 1n:
      (Boundary.OneBack{}, {==})
    case 2n:
      (Boundary.TwoBack{}, {==})
    case 3n:
      (Boundary.ThreeBack{}, {==})
    case 4n+k:
      Empty.absurd(Lane(4n+k), N.lt_zero(k)(h))

def length.cons(+c: U32, +tail: String) ->
    {String.length(S.encode(SCon{Chr{c}, tail})) == Nat.add(width(c), String.length(S.encode(tail))) : Nat}:
  +one = {SCon{Chr{c}, SNil{}} : String}
  +enc = S.encode(one) ++ S.encode(tail)
  %Equal.sym(String, S.encode(SCon{Chr{c}, tail}), enc, Input.encode.append(one, tail)) :
    {String.length(_) == Nat.add(width(c), String.length(S.encode(tail))) : Nat}
  Packed.length_append(S.encode(one), S.encode(tail))

def offset.left(+base: Nat, +n: Nat, +m: Nat, +reach: N.lt(Nat.add(base, n), Nat.add(base, m))) -> N.lt(n, m):
  match base:
    case 0n:
      reach
    case 1n+p:
      offset.left(p, n, m, reach)

def offset.tail(+n: Nat, +w: Nat, +m: Nat, le: N.le(w, n), within: N.lt(n, Nat.add(w, m))) -> N.lt(Nat.sub(n, w), m):
  +q = Nat.sub(n, w)
  +eq = Equal.trans(Nat, Nat.add(w, q), Nat.add(q, w), n, N.add_comm(w, q), N.sub_add_cancel(n, w, le))
  offset.left(w, q, m, (%Equal.sym(Nat, Nat.add(w, q), n, eq) : N.lt(_, Nat.add(w, m)); within))

type Found<-s: String, -n: Nat> is Data:
  Found{pre: String, c: U32, after: String, j: Nat,
    split: {s == pre ++ SCon{Chr{c}, after} : String},
    at: {n == Nat.add(String.length(S.encode(pre)), j) : Nat},
    inside: N.lt(j, width(c)), valid: S.scalar(c), tail_ok: S.scalars(after)}

def prepend(+c: U32, +s: String, +n: Nat, +j: Nat,
    eq: {n == Nat.add(width(c), j) : Nat}, got: Found<s, j>) -> Found<SCon{Chr{c}, s}, n>:
  Found{+pre, +d, +rest, +k, split, off, inside, valid, ok} = got
  +pre2 = {SCon{Chr{c}, pre} : String}
  +u = width(c)
  +v = String.length(S.encode(pre))
  +at : {n == Nat.add(String.length(S.encode(pre2)), k) : Nat} = (
    %Equal.sym(Nat, String.length(S.encode(pre2)), Nat.add(u, v), length.cons(c, pre)) : {n == Nat.add(_, k) : Nat}
    %Equal.sym(Nat, Nat.add(Nat.add(u, v), k), Nat.add(u, Nat.add(v, k)), N.add_assoc(u, v, k)) : {n == _ : Nat}
    %off : {n == Nat.add(u, _) : Nat}
    eq)
  Found{pre2, d, rest, k, Equal.cong(String, String, t => SCon{Chr{c}, t}, s, pre ++ SCon{Chr{d}, rest}, split), at, inside, valid, ok}

def locate.step(within: Bool, +c: U32, +s: String, +n: Nat, valid: S.scalars(SCon{Chr{c}, s}),
    e: {Nat.is_lt(n, width(c)) == within : Bool}, bound: N.lt(n, Nat.add(width(c), String.length(S.encode(s)))),
    below: @+k:Nat -> N.lt(k, String.length(S.encode(s))) -> S.scalars(s) -> Found<s, k>) -> Found<SCon{Chr{c}, s}, n>:
  match within:
    case True{}:
      (lead, tail) = valid
      Found{SNil{}, c, s, n, {==}, {==}, e, lead, tail}
    case False{}:
      (_, tail) = valid
      +w = width(c)
      +j = Nat.sub(n, w)
      +le = N.le_of_not_lt(n, w, e)
      +eq = Equal.trans(Nat, Nat.add(w, j), Nat.add(j, w), n, N.add_comm(w, j), N.sub_add_cancel(n, w, le))
      prepend(c, s, n, j, Equal.sym(Nat, Nat.add(w, j), n, eq), below(j, offset.tail(n, w, String.length(S.encode(s)), le, bound), tail))

def locate(+s: String, +n: Nat, bound: N.lt(n, String.length(S.encode(s))), valid: S.scalars(s)) -> Found<s, n>:
  match s:
    case SNil{}:
      Empty.absurd(Found<SNil{}, n>, N.lt_zero(n)(bound))
    case SCon{Chr{+c}, +tail}:
      +sum = Nat.add(width(c), String.length(S.encode(tail)))
      next : N.lt(n, sum) = (%length.cons(c, tail) : N.lt(n, _); bound)
      locate.step(Nat.is_lt(n, width(c)), c, tail, n, valid, {==}, next, k => h => ok => locate(tail, k, h, ok))

def width.three(small: Bool, c: U32) ->
    {U32.to_nat(Bool.pick(U32, small, 3, 4)) == String.length(S.point.three(small, c, SNil{})) : Nat}:
  match small:
    case True{}:
      {==}
    case False{}:
      {==}

def width.two(small: Bool, +c: U32) ->
    {U32.to_nat(Bool.pick(U32, small, 2, Bool.pick(U32, U32.is_lt(c, 65536), 3, 4))) ==
      String.length(S.point.two(small, c, SNil{})) : Nat}:
  match small:
    case True{}:
      {==}
    case False{}:
      width.three(U32.is_lt(c, 65536), c)

def width.one(ascii: Bool, +c: U32) ->
    {U32.to_nat(Bool.pick(U32, ascii, 1, Bool.pick(U32, U32.is_lt(c, 2048), 2, Bool.pick(U32, U32.is_lt(c, 65536), 3, 4)))) ==
      String.length(S.point(ascii, c, SNil{})) : Nat}:
  match ascii:
    case True{}:
      {==}
    case False{}:
      width.two(U32.is_lt(c, 2048), c)

def width.nat(+c: U32) -> {U32.to_nat(R.u8w(c)) == width(c) : Nat}:
  width.one(U32.is_lt(c, 128), c)

def fits.lane(+c: U32, +j: Nat, +d: Boundary.Back, e: {j == U32.to_nat(Boundary.off(d)) : Nat},
    inside: N.lt(j, width(c))) -> {U32.is_lt(Boundary.off(d), R.u8w(c)) == True{} : Bool}:
  A.u32.lt(Boundary.off(d), R.u8w(c),
    (%e : N.lt(_, U32.to_nat(R.u8w(c))); %Equal.sym(Nat, U32.to_nat(R.u8w(c)), width(c), width.nat(c)) : N.lt(j, _); inside))

def add.word(+i: U32, +j: U32, +k: U32, +sum: {U32.to_nat(k) == Nat.add(U32.to_nat(i), U32.to_nat(j)) : Nat}) ->
    {k == (i + j : U32) : U32}:
  +n = Nat.add(U32.to_nat(i), U32.to_nat(j))
  +fit : N.lt(n, L.pow2(32n)) = (%sum : N.lt(_, L.pow2(32n)); L.u32_to_nat_lt(k))
  L.u32_to_nat_inj(k, (i + j : U32), Equal.trans(Nat, U32.to_nat(k), n, U32.to_nat((i + j : U32)),
    sum, Equal.sym(Nat, U32.to_nat((i + j : U32)), n, L.u32_add_nat(i, j, fit))))

def raw.word(d: Boundary.Back, +i: U32, +k: U32,
    sum: {U32.to_nat(k) == Nat.add(U32.to_nat(i), U32.to_nat(Boundary.off(d))) : Nat}) ->
    {k == Boundary.raw(d, i) : U32}:
  match d:
    case Boundary.AtLead{}:
      L.u32_to_nat_inj(k, i, Equal.trans(Nat, U32.to_nat(k), Nat.add(U32.to_nat(i), 0n), U32.to_nat(i), sum, N.add_zero(U32.to_nat(i))))
    case Boundary.OneBack{}:
      add.word(i, 1, k, sum)
    case Boundary.TwoBack{}:
      add.word(i, 2, k, sum)
    case Boundary.ThreeBack{}:
      add.word(i, 3, k, sum)

def Round(+whole: String, +k: U32, +i: U32) -> Data:
  {R.need.fromb.k(Some{k}, T.reify(U32, Packed.from_string(S.encode(whole))), Local.count(S.encode(whole), 0)) ==
    (E.utf8.encode(whole), Some{i}) : Bytes.Bytes & Maybe<&2, U32>}

type Rounded<-whole: String, -k: U32> is Data:
  Rounded{pre: String, suffix: String, split: {whole == pre ++ suffix : String},
    before: N.le(U32.to_nat(Align.byte.pos(pre)), U32.to_nat(k)), ran: Round(whole, k, Align.byte.pos(pre))}

def use.round(+whole: String, +i: U32, +k: U32, +target: U32,
    eq: {k == target : U32}, h: Round(whole, target, i)) -> Round(whole, k, i):
  %Equal.sym(U32, k, target, eq) : Round(whole, _, i)
  h

def earlier(+i: U32, +j: Nat, +k: U32, sum: {U32.to_nat(k) == Nat.add(U32.to_nat(i), j) : Nat}) ->
    N.le(U32.to_nat(i), U32.to_nat(k)):
  %Equal.sym(Nat, U32.to_nat(k), Nat.add(U32.to_nat(i), j), sum) : N.le(U32.to_nat(i), _)
  N.le_add_right(U32.to_nat(i), j)

def rounded.lane(+whole: String, +k: U32, +limit: Nat, +fit: N.le(limit, L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    +pre: String, +c: U32, +after: String, +j: Nat,
    +split: {whole == pre ++ SCon{Chr{c}, after} : String},
    at: {U32.to_nat(k) == Nat.add(String.length(S.encode(pre)), j) : Nat}, inside: N.lt(j, width(c)),
    valid: S.scalar(c), tail_ok: S.scalars(after), which: Lane(j)) -> Rounded<whole, k>:
  (+d, +lane_eq) = which
  +i = Align.byte.pos(pre)
  +suf = {SCon{Chr{c}, after} : String}
  +pi = Pos.position.nat(pre, i, limit, fit, Align.bound.prefix(whole, pre, suf, limit, split, bound), {==})
  +raw = Boundary.raw(d, i)
  +off : {U32.to_nat(k) == Nat.add(U32.to_nat(i), j) : Nat} = (
    %Equal.sym(Nat, U32.to_nat(i), String.length(S.encode(pre)), pi) : {U32.to_nat(k) == Nat.add(_, j) : Nat}
    at)
  +sum : {U32.to_nat(k) == Nat.add(U32.to_nat(i), U32.to_nat(Boundary.off(d))) : Nat} =
    (%lane_eq : {U32.to_nat(k) == Nat.add(U32.to_nat(i), _) : Nat}; off)
  Rounded{pre, suf, split, earlier(i, j, k, off), use.round(whole, i, k, raw, raw.word(d, i, k, sum),
    Boundary.encoded(d, whole, pre, c, after, limit, fit, bound, split, valid, tail_ok, fits.lane(c, j, d, lane_eq, inside)))}

def rounded.found(+whole: String, +k: U32, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit), witness: Found<whole, U32.to_nat(k)>) ->
    Rounded<whole, k>:
  Found{pre, +c, after, +j, split, at, +inside, valid, tail_ok} = witness
  rounded.lane(whole, k, limit, fit, bound, pre, c, after, j, split, at, inside, valid, tail_ok,
    lane(j, N.lt_of_lt_of_le(j, width(c), 4n, inside, max.one(U32.is_lt(c, 128), c))))

# Every in-range byte is assigned to the lead of its containing scalar.
def rounded(+whole: String, +k: U32, +limit: Nat, fit: N.le(limit, L.pow2(32n)),
    bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    within: N.lt(U32.to_nat(k), String.length(S.encode(whole))), valid: S.scalars(whole)) -> Rounded<whole, k>:
  rounded.found(whole, k, limit, fit, bound, locate(whole, U32.to_nat(k), within, valid))

type Aligned<-whole: String, -k: U32> is Data:
  Aligned{pre: String, suffix: String, split: {whole == pre ++ suffix : String}, at: {k == Align.byte.pos(pre) : U32}}

def address(r: Bytes.Bytes & Maybe<&2, U32>) -> U32:
  (_, hint) = r
  match hint:
    case None{}:
      0
    case Some{i}:
      i

# The actual rounder cannot leave an interior byte unchanged.
def fixed(+whole: String, +k: U32, same: Round(whole, k, k), got: Rounded<whole, k>) -> Aligned<whole, k>:
  Rounded{+pre, suffix, split, _, ran} = got
  +i = Align.byte.pos(pre)
  -b : Bytes.Bytes = E.utf8.encode(whole)
  -pair = R.need.fromb.k(Some{k}, T.reify(U32, Packed.from_string(S.encode(whole))), Local.count(S.encode(whole), 0))
  eq = Equal.trans(Bytes.Bytes & Maybe<&2, U32>, (b, Some{k}), pair, (b, Some{i}),
    Equal.sym(Bytes.Bytes & Maybe<&2, U32>, pair, (b, Some{k}), same), ran)
  Aligned{pre, suffix, split, Equal.cong(Bytes.Bytes & Maybe<&2, U32>, U32, address, (b, Some{k}), (b, Some{i}), eq)}
