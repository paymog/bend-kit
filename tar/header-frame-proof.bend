import Base
import ./tar.bend as Tar
import ./header-proof.bend as Header
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def byte.next(+j: U32, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)), end: MNat.lt(1n+U32.to_nat(j), limit)) ->
  {U32.to_nat(U32.add(j, 1)) == 1n+U32.to_nat(j) : Nat}:
  Packed.add_one_nat(j, MNat.lt_of_lt_of_le(1n+U32.to_nat(j), limit, Lemmas.pow2(32n), end, hu))

def put.shape(+d: Nat, +t: Tree.Tree<U32>, +i: U32, +v: U32, shape: Bound.shape(d, Packed.as_bits(t))) ->
  Bound.shape(d, Packed.as_bits(Packed.poke(t, i, v))):
  +k = U32.shrn(i, 2n)
  +w = Tree.read(U32, t, k)
  +s = Bytes.shift(i)
  Packed.set_shape(d, t, k, U32.or(U32.and(w, U32.xor(U32.shln(255, s), 4294967295)), U32.shln(Bytes.b8(v), s)), shape)

def span.next(+i: U32, +j: U32, +n: Nat, +limit: Nat,
  ej: {U32.to_nat(U32.add(j, 1)) == 1n+U32.to_nat(j) : Nat},
  order: MNat.lt(U32.to_nat(i), U32.to_nat(j)), end: MNat.lt(1n+Nat.add(n, U32.to_nat(j)), limit)) ->
  MNat.lt(U32.to_nat(i), U32.to_nat(U32.add(j, 1))) & MNat.lt(Nat.add(n, U32.to_nat(U32.add(j, 1))), limit):
  +a = U32.to_nat(i)
  +b = U32.to_nat(j)
  +j1 = U32.add(j, 1)
  %Equal.sym(Nat, U32.to_nat(j1), 1n+b, ej) : (MNat.lt(a, _) & MNat.lt(Nat.add(n, _), limit))
  (MNat.lt_trans(a, b, 1n+b, order, MNat.lt_succ_self(b)),
    (%Equal.sym(Nat, Nat.add(n, 1n+b), 1n+Nat.add(n, b), MNat.add_succ(n, b)) : MNat.lt(_, limit); end))

def span.put.head(+t: Tree.Tree<U32>, +d: Nat, +limit: Nat, +i: U32, +j: U32, +v: U32, +c: U32,
  sh: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n), hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)),
  +order: MNat.lt(U32.to_nat(i), U32.to_nat(j)), end: MNat.lt(U32.to_nat(j), limit),
  head: {Packed.peek(t, j) == c : U32}) -> {Packed.peek(Packed.poke(t, i, v), j) == c : U32}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(j)
  +cap = Nat.mul(Lemmas.pow2(d), 4n)
  +bc = MNat.lt_of_lt_of_le(b, limit, cap, end, hl)
  +ac = MNat.lt_trans(a, b, cap, order, bc)
  apart = Packed.byte_apart_bounded(d, t, i, j, sh, hd, ac, bc, e => Packed.u32_ne_gt(j, i, order, Equal.sym(U32, i, j, e)))
  Equal.trans(U32, Packed.peek(Packed.poke(t, i, v), j), Packed.peek(t, j), c, Packed.poke_other(t, i, j, v, apart), head)

def span.byte.next(+j: U32, +n: Nat, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)), end: MNat.lt(1n+Nat.add(n, U32.to_nat(j)), limit)) ->
  {U32.to_nat(U32.add(j, 1)) == 1n+U32.to_nat(j) : Nat}:
  +b = U32.to_nat(j)
  byte.next(j, limit, hu, MNat.lt_of_le_of_lt(1n+b, 1n+Nat.add(n, b), limit, MNat.succ_le_succ(b, Nat.add(n, b), Packed.le_add_left(b, n)), end))

def span.with(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +limit: Nat, +i: U32, +j: U32, +v: U32,
  bounds: MNat.lt(U32.to_nat(i), U32.to_nat(j)) & MNat.lt(Nat.add(Header.span.len(xs), U32.to_nat(j)), limit),
  go: MNat.lt(U32.to_nat(i), U32.to_nat(j)) -> MNat.lt(Nat.add(Header.span.len(xs), U32.to_nat(j)), limit) -> Header.ReadSpan(xs, Packed.poke(t, i, v), j)) ->
  Header.ReadSpan(xs, Packed.poke(t, i, v), j):
  (order, end) = bounds
  go(order, end)

def span.descend(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +d: Nat, +limit: Nat, +i: U32, +j: U32, +v: U32,
  sh: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 32n),
  +hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +order: MNat.lt(U32.to_nat(i), U32.to_nat(j)), +end: MNat.lt(Nat.add(Header.span.len(xs), U32.to_nat(j)), limit),
  old: Header.ReadSpan(xs, t, j)) -> Header.ReadSpan(xs, Packed.poke(t, i, v), j):
  match xs sh old:
    case Nil{} _ _:
      Unit{}
    case +c <> +cs Tuple{s1, s2} Tuple{head, rest}:
      +n = Header.span.len(cs)
      +b = U32.to_nat(j)
      +bj = MNat.lt_of_le_of_lt(b, Nat.add(1n+n, b), limit, Packed.le_add_left(b, 1n+n), end)
      (span.put.head(t, d, limit, i, j, v, c, s1, hd, hl, order, bj, head),
        span.with(cs, t, limit, i, U32.add(j, 1), v, span.next(i, j, n, limit, span.byte.next(j, n, limit, hu, end), order, end),
          later => next => span.descend(cs, t, d, limit, i, U32.add(j, 1), v, Bound.shape_copy(d, Packed.as_bits(t), s2), hd, hl, hu, later, next, rest)))

def advance.next(+p: Nat, +j: U32) -> {Packed.advance(1n+p, j) == U32.add(Packed.advance(p, j), 1) : U32}:
  %Equal.sym(Nat, Nat.add(1n, p), Nat.add(p, 1n), MNat.add_comm(1n, p)) :
    {Packed.advance(_, j) == U32.add(Packed.advance(p, j), 1) : U32}
  Packed.advance_add(p, 1n, j)

def span.prepend(+tail: List<&2, U32>, +t: Tree.Tree<U32>, +j: U32, +c: U32, +d: Nat, +limit: Nat,
  sh: Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 32n),
  +hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +end: MNat.lt(1n+Nat.add(Header.span.len(tail), U32.to_nat(j)), limit),
  +ej: {U32.to_nat(U32.add(j, 1)) == 1n+U32.to_nat(j) : Nat},
  old: Header.ReadSpan(tail, t, U32.add(j, 1)), byte: {Bytes.b8(c) == c : U32}) ->
  Header.ReadSpan(c <> tail, Packed.poke(t, j, c), j):
  +k = U32.add(j, 1)
  +n = Header.span.len(tail)
  +b = U32.to_nat(j)
  +lt : MNat.lt(b, U32.to_nat(k)) = (%Equal.sym(Nat, U32.to_nat(k), 1n+b, ej) : MNat.lt(b, _); MNat.lt_succ_self(b))
  +next : MNat.lt(Nat.add(n, U32.to_nat(k)), limit) = (
    %Equal.sym(Nat, U32.to_nat(k), 1n+b, ej) : MNat.lt(Nat.add(n, _), limit)
    %Equal.sym(Nat, Nat.add(n, 1n+b), 1n+Nat.add(n, b), MNat.add_succ(n, b)) : MNat.lt(_, limit)
    end)
  (Equal.trans(U32, Packed.peek(Packed.poke(t, j, c), j), Bytes.b8(c), c,
    Packed.poke_same(t, j, c), byte),
    span.descend(tail, t, d, limit, j, k, c, Bound.shape_copy(d, Packed.as_bits(t), sh), hd, hl, hu, lt, next, old))

def oct.span.tail(+tail: List<&2, U32>, +t: Tree.Tree<U32>, +j: U32, +v: U32, +d: Nat, +limit: Nat,
  sh: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n),
  hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), hu: MNat.le(limit, Lemmas.pow2(32n)),
  end: MNat.lt(1n+Nat.add(Header.span.len(tail), U32.to_nat(j)), limit),
  ej: {U32.to_nat(U32.add(j, 1)) == 1n+U32.to_nat(j) : Nat},
  old: Header.ReadSpan(tail, t, U32.add(j, 1))) ->
  Header.ReadSpan(U32.add(48, U32.and(v, 7)) <> tail, Packed.poke(t, j, U32.add(48, U32.and(v, 7))), j):
  span.prepend(tail, t, j, U32.add(48, U32.and(v, 7)), d, limit, sh, hd, hl, hu, end, ej, old, Header.digit.byte(v, Header.low.digit(v)))

def oct.advance(+p: Nat, +j: U32, +n: Nat, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)),
  end: MNat.lt(1n+Nat.add(n, Nat.add(p, U32.to_nat(j))), limit)) ->
  {U32.to_nat(Packed.advance(p, j)) == Nat.add(p, U32.to_nat(j)) : Nat}:
  +q = Nat.add(p, U32.to_nat(j))
  +r = Nat.add(n, q)
  +le = Packed.le_add_left(q, n)
  Packed.advance_nat(p, j, limit, hu, MNat.lt_of_le_of_lt(q, 1n+r, limit, MNat.le_trans(q, r, 1n+r, le, MNat.le_of_lt(r, 1n+r, MNat.lt_succ_self(r))), end))

def retreat.one(+k: U32, +i: U32, e: {k == U32.add(i, 1) : U32}, ej: {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}) ->
  {U32.sub(k, 1) == i : U32}:
  %Equal.sym(U32, k, U32.add(i, 1), e) : {U32.sub(_, 1) == i : U32}
  Packed.sub_add_one.of(i, U32.add(i, 1), 1, ej, {==})

def span.at(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +i: U32, +j: U32, e: {i == j : U32}, old: Header.ReadSpan(xs, t, i)) ->
  Header.ReadSpan(xs, t, j):
  %e : Header.ReadSpan(xs, t, _)
  old

def oct.span.recur(+p: Nat, +tail: List<&2, U32>, +t: Tree.Tree<U32>, +j: U32, +v: U32, +i: U32,
  back: {U32.sub(Packed.advance(1n+p, j), 1) == i : U32},
  proof: Header.ReadSpan(Header.digits(p, U32.shrn(v, 3n), U32.add(48, U32.and(v, 7)) <> tail),
    Header.oct(p, Packed.poke(t, i, U32.add(48, U32.and(v, 7))), U32.sub(i, 1), U32.shrn(v, 3n)), j)) ->
  Header.ReadSpan(Header.digits(1n+p, v, tail), Header.oct(1n+p, t, U32.sub(Packed.advance(1n+p, j), 1), v), j):
  +c = U32.add(48, U32.and(v, 7))
  +z = U32.shrn(v, 3n)
  %Equal.sym(U32, U32.sub(Packed.advance(1n+p, j), 1), i, back) :
    Header.ReadSpan(Header.digits(p, z, c <> tail), Header.oct(p, Packed.poke(t, _, c), U32.sub(_, 1), z), j)
  proof

def oct.span.bound(+i: U32, +q: Nat, +n: Nat, +limit: Nat, ei: {U32.to_nat(i) == q : Nat},
  end: MNat.lt(1n+Nat.add(n, q), limit)) -> MNat.lt(1n+Nat.add(n, U32.to_nat(i)), limit):
  %Equal.sym(Nat, U32.to_nat(i), q, ei) : MNat.lt(1n+Nat.add(n, _), limit)
  end

def oct.span(+f: Nat, +tail: List<&2, U32>, +t: Tree.Tree<U32>, +j: U32, +v: U32, +d: Nat, +limit: Nat,
  sh: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 32n),
  +hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +end: MNat.lt(Nat.add(Header.span.len(tail), Nat.add(f, U32.to_nat(j))), limit),
  old: Header.ReadSpan(tail, t, Packed.advance(f, j))) ->
  Header.ReadSpan(Header.digits(f, v, tail), Header.oct(f, t, U32.sub(Packed.advance(f, j), 1), v), j):
  match f sh:
    case 0n _:
      old
    case 1n+ +p Tuple{sl, sr}:
      +c = U32.add(48, U32.and(v, 7))
      +z = U32.shrn(v, 3n)
      +n = Header.span.len(tail)
      +q = Nat.add(p, U32.to_nat(j))
      +i = Packed.advance(p, j)
      +next : MNat.lt(1n+Nat.add(n, q), limit) =
        (%MNat.add_succ(n, q) : MNat.lt(_, limit); end)
      +at = oct.span.bound(i, q, n, limit, oct.advance(p, j, n, limit, hu, next), next)
      +ej : {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat} = span.byte.next(i, n, limit, hu, at)
      +e = advance.next(p, j)
      +t1 = Packed.poke(t, i, c)
      after = oct.span.tail(tail, t, i, v, d, limit, sl, hd, hl, hu, at, ej,
        span.at(tail, t, Packed.advance(1n+p, j), U32.add(i, 1), e, old))
      oct.span.recur(p, tail, t, j, v, i, retreat.one(Packed.advance(1n+p, j), i, e, ej),
        oct.span(p, c <> tail, t1, j, z, d, limit, Bound.shape_copy(d, Packed.as_bits(t1), put.shape(d, t, i, c, sr)), hd, hl, hu, next, after))

def size.write(+d: Nat, +limit: Nat, +t: Tree.Tree<U32>, +j: U32, +v: U32,
  sh: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n),
  hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), hu: MNat.le(limit, Lemmas.pow2(32n)),
  end: MNat.lt(Nat.add(12n, U32.to_nat(j)), limit), nul: {Packed.peek(t, Packed.advance(11n, j)) == 0 : U32}) ->
  Header.ReadSpan(Header.digits(11n, v, 0 <> Nil{}), Header.oct(11n, t, U32.sub(Packed.advance(11n, j), 1), v), j):
  oct.span(11n, 0 <> Nil{}, t, j, v, d, limit, Bound.shape_copy(d, Packed.as_bits(t), sh), hd, hl, hu, end, (nul, Unit{}))

def size.roundtrip(+d: Nat, +limit: Nat, +t: Tree.Tree<U32>, +j: U32, +v: U32,
  sh: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n),
  hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), hu: MNat.le(limit, Lemmas.pow2(32n)),
  end: MNat.lt(Nat.add(12n, U32.to_nat(j)), limit), nul: {Packed.peek(t, Packed.advance(11n, j)) == 0 : U32}) ->
  {Tar.oct(Tar.oct.put(11n, Tree.reify(U32, t), U32.sub(Packed.advance(11n, j), 1), v), j, 12) ==
    (Tar.oct.put(11n, Tree.reify(U32, t), U32.sub(Packed.advance(11n, j), 1), v), v, True{}) : Array<U32> & U32 & Bool}:
  +k = U32.sub(Packed.advance(11n, j), 1)
  %Equal.sym(Array<U32>, Tar.oct.put(11n, Tree.reify(U32, t), k, v), Tree.reify(U32, Header.oct(11n, t, k, v)), Header.write.oct(11n, t, k, v)) :
    {Tar.oct(_, j, 12) == (_, v, True{}) : Array<U32> & U32 & Bool}
  Header.size.read(Header.oct(11n, t, k, v), j, v, size.write(d, limit, t, j, v, sh, hd, hl, hu, end, nul))

def checksum.span(+d: Nat, +limit: Nat, +t: Tree.Tree<U32>, +j: U32, +v: U32,
  sh: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n),
  hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), hu: MNat.le(limit, Lemmas.pow2(32n)),
  end: MNat.lt(Nat.add(8n, U32.to_nat(j)), limit),
  trailer: Header.ReadSpan(0 <> 32 <> Nil{}, t, Packed.advance(6n, j))) ->
  Header.ReadSpan(Header.digits(6n, v, 0 <> 32 <> Nil{}), Header.oct(6n, t, U32.sub(Packed.advance(6n, j), 1), v), j):
  oct.span(6n, 0 <> 32 <> Nil{}, t, j, v, d, limit, Bound.shape_copy(d, Packed.as_bits(t), sh), hd, hl, hu, end, trailer)

def text.bytes(s: String) -> List<&2, U32>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{Chr{c}, tail}:
      Bytes.b8(c) <> text.bytes(tail)

def text.frame.head(+t: Tree.Tree<U32>, +d: Nat, +limit: Nat, +i: U32, +j: U32, +v: U32,
  sh: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n), hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)),
  +h: MNat.lt(U32.to_nat(i), U32.to_nat(j)), end: MNat.lt(U32.to_nat(j), limit)) ->
  {Packed.peek(Packed.poke(t, j, v), i) == Packed.peek(t, i) : U32}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(j)
  +cap = Nat.mul(Lemmas.pow2(d), 4n)
  +bc = MNat.lt_of_lt_of_le(b, limit, cap, end, hl)
  +ac = MNat.lt_trans(a, b, cap, h, bc)
  Packed.poke_other(t, j, i, v, Packed.byte_apart_bounded(d, t, j, i, sh, hd, bc, ac, z => Packed.u32_ne_gt(j, i, h, z)))

def text.frame(s: String, +t: Tree.Tree<U32>, +d: Nat, +limit: Nat, +i: U32, +j: U32,
  sh: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 32n),
  +hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +h: MNat.lt(U32.to_nat(i), U32.to_nat(j)), +end: MNat.lt(Nat.add(String.length(s), U32.to_nat(j)), limit)) ->
  {Packed.peek(Header.text(s, t, j), i) == Packed.peek(t, i) : U32}:
  match s sh:
    case SNil{} _:
      {==}
    case SCon{Chr{+c}, +tail} Tuple{a, b}:
      +k = U32.to_nat(j)
      +n = String.length(tail)
      +j1 = U32.add(j, 1)
      +dst = Packed.poke(t, j, c)
      +ej : {U32.to_nat(j1) == 1n+k : Nat} = span.byte.next(j, n, limit, hu, end)
      +here = MNat.lt_of_le_of_lt(k, 1n+Nat.add(n, k), limit, Packed.le_add_left(k, 1n+n), end)
      +later : MNat.lt(U32.to_nat(i), U32.to_nat(j1)) =
        (%Equal.sym(Nat, U32.to_nat(j1), 1n+k, ej) : MNat.lt(U32.to_nat(i), _);
          MNat.lt_trans(U32.to_nat(i), k, 1n+k, h, MNat.lt_succ_self(k)))
      +next : MNat.lt(Nat.add(n, U32.to_nat(j1)), limit) =
        (%Equal.sym(Nat, U32.to_nat(j1), 1n+k, ej) : MNat.lt(Nat.add(n, _), limit)
         %Equal.sym(Nat, Nat.add(n, 1n+k), 1n+Nat.add(n, k), MNat.add_succ(n, k)) : MNat.lt(_, limit)
         end)
      Equal.trans(U32, Packed.peek(Header.text(tail, dst, j1), i), Packed.peek(dst, i), Packed.peek(t, i),
        text.frame(tail, dst, d, limit, i, j1, Bound.shape_copy(d, Packed.as_bits(dst), put.shape(d, t, j, c, b)), hd, hl, hu, later, next),
        text.frame.head(t, d, limit, i, j, c, a, hd, hl, h, here))

def text.end(+j: U32, +n: Nat, +limit: Nat, e: {U32.to_nat(U32.add(j, 1)) == 1n+U32.to_nat(j) : Nat},
  end: MNat.lt(1n+Nat.add(n, U32.to_nat(j)), limit)) ->
  MNat.lt(Nat.add(n, U32.to_nat(U32.add(j, 1))), limit):
  +k = U32.to_nat(j)
  %Equal.sym(Nat, U32.to_nat(U32.add(j, 1)), 1n+k, e) : MNat.lt(Nat.add(n, _), limit)
  %Equal.sym(Nat, Nat.add(n, 1n+k), 1n+Nat.add(n, k), MNat.add_succ(n, k)) : MNat.lt(_, limit)
  end

def text.next(+j: U32, e: {U32.to_nat(U32.add(j, 1)) == 1n+U32.to_nat(j) : Nat}) ->
  MNat.lt(U32.to_nat(j), U32.to_nat(U32.add(j, 1))):
  %Equal.sym(Nat, U32.to_nat(U32.add(j, 1)), 1n+U32.to_nat(j), e) : MNat.lt(U32.to_nat(j), _)
  MNat.lt_succ_self(U32.to_nat(j))

def text.reads(+s: String, +t: Tree.Tree<U32>, +d: Nat, +limit: Nat, +j: U32,
  shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +end: MNat.lt(Nat.add(String.length(s), U32.to_nat(j)), limit)) -> Header.ReadSpan(text.bytes(s), Header.text(s, t, j), j):
  match s shape:
    case SNil{} _:
      Unit{}
    case SCon{Chr{+c}, +tail} Tuple{a, b}:
      +next = U32.add(j, 1)
      +dst = Packed.poke(t, j, c)
      +q = String.length(tail)
      +e : {U32.to_nat(next) == 1n+U32.to_nat(j) : Nat} = span.byte.next(j, q, limit, hu, end)
      +later = text.end(j, q, limit, e, end)
      (Equal.trans(U32, Packed.peek(Header.text(tail, dst, next), j), Packed.peek(dst, j), Bytes.b8(c),
        text.frame(tail, dst, d, limit, j, next, Bound.shape_copy(d, Packed.as_bits(dst), put.shape(d, t, j, c, a)), hd, hl, hu, text.next(j, e), later),
        Packed.poke_same(t, j, c)),
        text.reads(tail, dst, d, limit, next, Bound.shape_copy(d, Packed.as_bits(dst), put.shape(d, t, j, c, b)), hd, hl, hu, later))

def span.advance.le(+k: U32, +n: Nat, +end: Nat, e: {U32.to_nat(U32.add(k, 1)) == 1n+U32.to_nat(k) : Nat},
  h: MNat.le(1n+Nat.add(n, U32.to_nat(k)), end)) -> MNat.le(Nat.add(n, U32.to_nat(U32.add(k, 1))), end):
  +b = U32.to_nat(k)
  %Equal.sym(Nat, U32.to_nat(U32.add(k, 1)), 1n+b, e) : MNat.le(Nat.add(n, _), end)
  %Equal.sym(Nat, Nat.add(n, 1n+b), 1n+Nat.add(n, b), MNat.add_succ(n, b)) : MNat.le(_, end)
  h

def span.order(+i: U32, +j: U32, +n: Nat, h: MNat.le(1n+Nat.add(n, U32.to_nat(i)), U32.to_nat(j))) ->
  MNat.lt(U32.to_nat(i), U32.to_nat(j)):
  +a = U32.to_nat(i)
  +b = Nat.add(n, a)
  MNat.lt_of_lt_of_le(a, 1n+b, U32.to_nat(j),
    MNat.lt_of_le_of_lt(a, b, 1n+b, MNat.le_add_left(a, n), MNat.lt_succ_self(b)), h)


def span.succ.le(+i: Nat, +j: Nat, +n: Nat, h: MNat.le(1n+Nat.add(n, i), j)) -> MNat.le(1n+i, j):
  MNat.le_trans(1n+i, 1n+Nat.add(n, i), j, MNat.succ_le_succ(i, Nat.add(n, i), MNat.le_add_left(i, n)), h)

def span.increment(+i: U32, +j: U32, +n: Nat, +limit: Nat,
  h: MNat.le(1n+Nat.add(n, U32.to_nat(i)), U32.to_nat(j)), end: MNat.lt(U32.to_nat(j), limit),
  hu: MNat.le(limit, Lemmas.pow2(32n))) ->
  {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(j)
  +h1 : MNat.lt(1n+a, limit) = MNat.lt_of_le_of_lt(1n+a, b, limit, span.succ.le(a, b, n, h), end)
  byte.next(i, limit, hu, h1)

def span.before.text(+xs: List<&2, U32>, +s: String, +t: Tree.Tree<U32>, +d: Nat, +limit: Nat, +i: U32, +j: U32,
  shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +h: MNat.le(Nat.add(Header.span.len(xs), U32.to_nat(i)), U32.to_nat(j)),
  +end: MNat.lt(Nat.add(String.length(s), U32.to_nat(j)), limit), old: Header.ReadSpan(xs, t, i)) ->
  Header.ReadSpan(xs, Header.text(s, t, j), i):
  match xs shape old:
    case Nil{} _ _:
      Unit{}
    case +v <> +tail Tuple{a, b} Tuple{head, rest}:
      +n = Header.span.len(tail)
      +p = U32.to_nat(j)
      +jbound = MNat.lt_of_le_of_lt(p, Nat.add(String.length(s), p), limit, MNat.le_add_left(p, String.length(s)), end)
      +ei : {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat} = span.increment(i, j, n, limit, h, jbound, hu)
      (Equal.trans(U32, Packed.peek(Header.text(s, t, j), i), Packed.peek(t, i), v,
        text.frame(s, t, d, limit, i, j, Bound.shape_copy(d, Packed.as_bits(t), a), hd, hl, hu, span.order(i, j, n, h), end), head),
        span.before.text(tail, s, t, d, limit, U32.add(i, 1), j, Bound.shape_copy(d, Packed.as_bits(t), b), hd, hl, hu,
          span.advance.le(i, n, p, ei, h), end, rest))
def oct.shape(f: Nat, +d: Nat, +t: Tree.Tree<U32>, +k: U32, +v: U32, sh: Bound.shape(d, Packed.as_bits(t))) ->
  Bound.shape(d, Packed.as_bits(Header.oct(f, t, k, v))):
  match f:
    case 0n:
      sh
    case 1n+p:
      +c = U32.add(48, U32.and(v, 7))
      oct.shape(p, d, Packed.poke(t, k, c), U32.sub(k, 1), U32.shrn(v, 3n), put.shape(d, t, k, c, sh))

def text.shape(s: String, +d: Nat, +t: Tree.Tree<U32>, +i: U32, sh: Bound.shape(d, Packed.as_bits(t))) ->
  Bound.shape(d, Packed.as_bits(Header.text(s, t, i))):
  match s:
    case SNil{}:
      sh
    case SCon{Chr{+c}, +tail}:
      text.shape(tail, d, Packed.poke(t, i, c), U32.add(i, 1), put.shape(d, t, i, c, sh))

def span.before.poke(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +d: Nat, +limit: Nat, +i: U32, +j: U32, +v: U32,
  shape: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n), hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)),
  hu: MNat.le(limit, Lemmas.pow2(32n)), h: MNat.le(Nat.add(Header.span.len(xs), U32.to_nat(i)), U32.to_nat(j)),
  end: MNat.lt(1n+U32.to_nat(j), limit), old: Header.ReadSpan(xs, t, i)) -> Header.ReadSpan(xs, Packed.poke(t, j, v), i):
  span.before.text(xs, SCon{Chr{v}, SNil{}}, t, d, limit, i, j, Bound.shape_copy(d, Packed.as_bits(t), shape), hd, hl, hu, h, end, old)

def advance.limit(+p: Nat, +j: U32, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)), h: MNat.lt(1n+Nat.add(p, U32.to_nat(j)), limit)) ->
  {U32.to_nat(Packed.advance(p, j)) == Nat.add(p, U32.to_nat(j)) : Nat}:
  +q = Nat.add(p, U32.to_nat(j))
  Packed.advance_nat(p, j, limit, hu, MNat.lt_trans(q, 1n+q, limit, MNat.lt_succ_self(q), h))

def oct.frame.join(+p: Nat, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +i: U32, +j: U32, +v: U32, +k: U32,
  back: {U32.sub(Packed.advance(1n+p, j), 1) == k : U32},
  kept: Header.ReadSpan(xs, Header.oct(p, Packed.poke(t, k, U32.add(48, U32.and(v, 7))), U32.sub(k, 1), U32.shrn(v, 3n)), i)) ->
  Header.ReadSpan(xs, Header.oct(1n+p, t, U32.sub(Packed.advance(1n+p, j), 1), v), i):
  +c = U32.add(48, U32.and(v, 7))
  %Equal.sym(U32, U32.sub(Packed.advance(1n+p, j), 1), k, back) :
    Header.ReadSpan(xs, Header.oct(p, Packed.poke(t, _, c), U32.sub(_, 1), U32.shrn(v, 3n)), i)
  kept

def oct.position.bound(+k: U32, +q: Nat, +m: Nat, +limit: Nat, e: {U32.to_nat(k) == q : Nat},
  h: MNat.le(1n+q, m), end: MNat.lt(m, limit)) -> MNat.lt(1n+U32.to_nat(k), limit):
  %Equal.sym(Nat, U32.to_nat(k), q, e) : MNat.lt(1n+_, limit)
  MNat.lt_of_le_of_lt(1n+q, m, limit, h, end)

def span.after.text(+xs: List<&2, U32>, +s: String, +t: Tree.Tree<U32>, +d: Nat, +limit: Nat, +i: U32, +j: U32,
  shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +before: MNat.le(Nat.add(String.length(s), U32.to_nat(j)), U32.to_nat(i)),
  +end: MNat.lt(Nat.add(Header.span.len(xs), U32.to_nat(i)), limit), old: Header.ReadSpan(xs, t, i)) ->
  Header.ReadSpan(xs, Header.text(s, t, j), i):
  match s shape:
    case SNil{} _:
      old
    case SCon{Chr{+c}, +tail} Tuple{a, b}:
      +u = U32.to_nat(i)
      +n = Header.span.len(xs)
      +q = String.length(tail)
      +dst = Packed.poke(t, j, c)
      +total = MNat.lt_of_le_of_lt(u, Nat.add(n, u), limit, MNat.le_add_left(u, n), end)
      +lt = span.order(j, i, q, before)
      +e : {U32.to_nat(U32.add(j, 1)) == 1n+U32.to_nat(j) : Nat} = span.increment(j, i, q, limit, before, total, hu)
      framed = span.descend(xs, t, d, limit, j, i, c, Bound.shape_copy(d, Packed.as_bits(t), a), hd, hl, hu, lt, end, old)
      span.after.text(xs, tail, dst, d, limit, i, U32.add(j, 1), Bound.shape_copy(d, Packed.as_bits(dst), put.shape(d, t, j, c, b)), hd, hl, hu,
        span.advance.le(j, q, u, e, before), end, framed)

def oct.before.bound(+i: Nat, +j: Nat, +k: U32, +q: Nat, +p: Nat, e: {U32.to_nat(k) == q : Nat},
  eq: {Nat.add(p, j) == q : Nat}, h: MNat.le(i, j)) -> MNat.le(i, U32.to_nat(k)):
  %Equal.sym(Nat, U32.to_nat(k), q, e) : MNat.le(i, _)
  %eq : MNat.le(i, _)
  MNat.le_trans(i, j, Nat.add(p, j), h, MNat.le_add_left(j, p))

def oct.retreat(+last: U32, +k: U32, +limit: Nat, e: {last == U32.add(k, 1) : U32},
  end: MNat.lt(1n+U32.to_nat(k), limit), hu: MNat.le(limit, Lemmas.pow2(32n))) -> {U32.sub(last, 1) == k : U32}:
  retreat.one(last, k, e, byte.next(k, limit, hu, end))

def span.before.oct(+f: Nat, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +d: Nat, +limit: Nat, +i: U32, +j: U32, +v: U32,
  shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +h: MNat.le(Nat.add(Header.span.len(xs), U32.to_nat(i)), U32.to_nat(j)),
  +end: MNat.lt(Nat.add(f, U32.to_nat(j)), limit), old: Header.ReadSpan(xs, t, i)) ->
  Header.ReadSpan(xs, Header.oct(f, t, U32.sub(Packed.advance(f, j), 1), v), i):
  match f shape:
    case 0n _:
      old
    case 1n+ +p Tuple{a, b}:
      +c = U32.add(48, U32.and(v, 7))
      +k = Packed.advance(p, j)
      +q = Nat.add(p, U32.to_nat(j))
      +dst = Packed.poke(t, k, c)
      +w = U32.shrn(v, 3n)
      +e : {U32.to_nat(k) == q : Nat} = advance.limit(p, j, limit, hu, end)
      +kh = oct.before.bound(Nat.add(Header.span.len(xs), U32.to_nat(i)), U32.to_nat(j), k, q, p, e, {==}, h)
      +kt : MNat.lt(1n+U32.to_nat(k), limit) = oct.position.bound(k, q, 1n+q, limit, e, MNat.le_refl(1n+q), end)
      +back = oct.retreat(Packed.advance(1n+p, j), k, limit, advance.next(p, j), kt, hu)
      framed = span.before.poke(xs, t, d, limit, i, k, c, a, hd, hl, hu, kh, kt, old)
      oct.frame.join(p, xs, t, i, j, v, k, back,
        span.before.oct(p, xs, dst, d, limit, i, j, w, Bound.shape_copy(d, Packed.as_bits(dst), put.shape(d, t, k, c, b)), hd, hl, hu, h,
          MNat.lt_trans(q, 1n+q, limit, MNat.lt_succ_self(q), end), framed))

def oct.after.bound(+k: U32, +q: Nat, +end: Nat, e: {U32.to_nat(k) == q : Nat}, h: MNat.le(1n+q, end)) ->
  MNat.lt(U32.to_nat(k), end):
  %Equal.sym(Nat, U32.to_nat(k), q, e) : MNat.lt(_, end)
  MNat.lt_of_lt_of_le(q, 1n+q, end, MNat.lt_succ_self(q), h)

def span.after.oct(+f: Nat, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +d: Nat, +limit: Nat, +i: U32, +j: U32, +v: U32,
  shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)),
  +hd: MNat.lt(d, 32n), +hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +before: MNat.le(Nat.add(f, U32.to_nat(j)), U32.to_nat(i)),
  +end: MNat.lt(Nat.add(Header.span.len(xs), U32.to_nat(i)), limit), old: Header.ReadSpan(xs, t, i)) ->
  Header.ReadSpan(xs, Header.oct(f, t, U32.sub(Packed.advance(f, j), 1), v), i):
  match f shape:
    case 0n _:
      old
    case 1n+ +p Tuple{a, b}:
      +u = U32.to_nat(i)
      +n = Header.span.len(xs)
      +q = Nat.add(p, U32.to_nat(j))
      +c = U32.add(48, U32.and(v, 7))
      +k = Packed.advance(p, j)
      +w = U32.shrn(v, 3n)
      +dst = Packed.poke(t, k, c)
      +total = MNat.lt_of_le_of_lt(u, Nat.add(n, u), limit, MNat.le_add_left(u, n), end)
      +at = MNat.lt_of_le_of_lt(1n+q, u, limit, before, total)
      +e : {U32.to_nat(k) == q : Nat} = advance.limit(p, j, limit, hu, at)
      +kt = oct.position.bound(k, q, u, limit, e, before, total)
      +lt = oct.after.bound(k, q, u, e, before)
      +back = oct.retreat(Packed.advance(1n+p, j), k, limit, advance.next(p, j), kt, hu)
      framed = span.descend(xs, t, d, limit, k, i, c, Bound.shape_copy(d, Packed.as_bits(t), a), hd, hl, hu, lt, end, old)
      oct.frame.join(p, xs, t, i, j, v, k, back,
        span.after.oct(p, xs, dst, d, limit, i, j, w, Bound.shape_copy(d, Packed.as_bits(dst), put.shape(d, t, k, c, b)), hd, hl, hu,
          MNat.le_trans(q, 1n+q, u, MNat.le_of_lt(q, 1n+q, MNat.lt_succ_self(q)), before), end, framed))

