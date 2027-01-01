import Base
import ./tar.bend as Tar
import ./header-proof.bend as Header
import ./header-frame-proof.bend as Frame
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bits/array-proof.bend as Bound
import ../bytes/lane-proof.bend as Lane
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def mask.bound(+w: U32) -> MNat.le(U32.to_nat(U32.and(w, 255)), 255n):
  %Equal.sym(Nat, U32.to_nat(U32.and(w, 255)), Nat.mod(U32.to_nat(w), 256n), Field.mask_mod(w, 8, {==})) : MNat.le(_, 255n)
  MNat.le_of_lt_succ(Nat.mod(U32.to_nat(w), 256n), 255n, MNat.mod_lt(U32.to_nat(w), 255n))

def high.word(k: Nat, +n: Nat, w: Word(Nat.add(k, n))) ->
  MNat.lt(Field.high(Nat.add(k, n), k, w), Lemmas.pow2(n)):
  match k:
    case 0n:
      match n:
        case 0n:
          {==}
        case 1n+ +p:
          Lemmas.word_to_nat_lt(1n+p, w)
    case 1n+ +q:
      match w:
        case WCon{bit, tail}:
          high.word(q, n, tail)

def high.bound(+w: U32) -> MNat.le(U32.to_nat(U32.shrn(w, 24n)), 255n):
  match w:
    case U32{+x}:
      %Equal.sym(Nat, U32.to_nat(U32.shrn(U32{x}, 24n)), Field.high(32n, 24n, x), Field.shrn_high(24n, U32{x})) :
        MNat.le(_, 255n)
      MNat.le_of_lt_succ(Field.high(32n, 24n, x), 255n, high.word(24n, 8n, x))

def add.nat.le(+a: U32, +b: U32, +x: Nat, +y: Nat, ha: MNat.le(U32.to_nat(a), x), hb: MNat.le(U32.to_nat(b), y)) ->
  MNat.le(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(x, y)):
  +an = U32.to_nat(a)
  +bn = U32.to_nat(b)
  MNat.le_trans(Nat.add(an, bn), Nat.add(x, bn), Nat.add(x, y),
    MNat.add_le_add_right(an, x, bn, ha), MNat.add_le_add_left(bn, y, x, hb))

def add.bound(+a: U32, +b: U32, +x: Nat, +y: Nat, +cap: Nat, +ha: MNat.le(U32.to_nat(a), x), +hb: MNat.le(U32.to_nat(b), y),
  max: MNat.lt(Nat.add(x, y), cap), width: MNat.le(cap, Lemmas.pow2(32n))) -> MNat.le(U32.to_nat(U32.add(a, b)), Nat.add(x, y)):
  +an = U32.to_nat(a)
  +bn = U32.to_nat(b)
  +m = Nat.add(x, y)
  +l : MNat.le(Nat.add(an, bn), m) = add.nat.le(a, b, x, y, ha, hb)
  +next : MNat.lt(Nat.add(an, bn), Lemmas.pow2(32n)) = MNat.lt_of_lt_of_le(Nat.add(an, bn), cap, Lemmas.pow2(32n),
    MNat.lt_of_le_of_lt(Nat.add(an, bn), m, cap, l, max), width)
  %Equal.sym(Nat, U32.to_nat(U32.add(a, b)), Nat.add(an, bn), Lemmas.u32_add_nat(a, b, next)) : MNat.le(_, m)
  l

def word.bound(+w: U32, +cap: Nat, +width: MNat.le(cap, Lemmas.pow2(32n)),
  lt2: MNat.lt(510n, cap), lt3: MNat.lt(765n, cap), lt4: MNat.lt(1020n, cap)) ->
  MNat.le(U32.to_nat(Tar.wsum(w)), 1020n):
  +a = U32.and(w, 255)
  +b = U32.and(U32.shrn(w, 8n), 255)
  +c = U32.and(U32.shrn(w, 16n), 255)
  +d = U32.shrn(w, 24n)
  +ab = add.bound(a, b, 255n, 255n, cap, mask.bound(w), mask.bound(U32.shrn(w, 8n)), lt2, width)
  +abc = add.bound(U32.add(a, b), c, 510n, 255n, cap, ab, mask.bound(U32.shrn(w, 16n)), lt3, width)
  add.bound(U32.add(U32.add(a, b), c), d, 765n, 255n, cap, abc, high.bound(w), lt4, width)

def sum.reassoc(+x: Nat, +w: Nat, +f: Nat) ->
  {Nat.add(x, Nat.mul(1n+f, w)) == Nat.add(Nat.add(x, w), Nat.mul(f, w)) : Nat}:
  MNat.add_assoc_sym(x, w, Nat.mul(f, w))

def sum.limit(+x: Nat, +w: Nat, +f: Nat, +cap: Nat, h: MNat.lt(Nat.add(x, Nat.mul(1n+f, w)), cap)) ->
  MNat.lt(Nat.add(x, w), cap):
  +a = Nat.add(x, w)
  +b = Nat.add(a, Nat.mul(f, w))
  MNat.lt_of_le_of_lt(a, b, cap, MNat.le_add_right(a, Nat.mul(f, w)),
    (%sum.reassoc(x, w, f) : MNat.lt(_, cap); h))

def sum.bound(f: Nat, +t: Tree.Tree<U32>, +k: U32, +acc: U32, +x: Nat, +cap: Nat,
  +ac: MNat.le(U32.to_nat(acc), x), +end: MNat.lt(Nat.add(x, Nat.mul(f, 1020n)), cap), +width: MNat.le(cap, Lemmas.pow2(32n)),
  +b2: MNat.lt(510n, cap), +b3: MNat.lt(765n, cap), +b4: MNat.lt(1020n, cap)) ->
  MNat.le(U32.to_nat(Header.sum(f, t, k, acc)), Nat.add(x, Nat.mul(f, 1020n))):
  match f:
    case 0n:
      %MNat.add_zero_sym(x) : MNat.le(U32.to_nat(acc), _)
      ac
    case 1n+ +p:
      +w = Tree.read(U32, t, k)
      +s = Tar.wsum(w)
      +a = U32.add(acc, s)
      +y = Nat.add(x, 1020n)
      +next : MNat.lt(Nat.add(y, Nat.mul(p, 1020n)), cap) = (%sum.reassoc(x, 1020n, p) : MNat.lt(_, cap); end)
      %Equal.sym(Nat, Nat.add(x, Nat.mul(1n+p, 1020n)), Nat.add(y, Nat.mul(p, 1020n)), sum.reassoc(x, 1020n, p)) :
        MNat.le(U32.to_nat(Header.sum(p, t, U32.add(k, 1), a)), _)
      sum.bound(p, t, U32.add(k, 1), a, y, cap,
        add.bound(acc, s, x, 1020n, cap, ac, word.bound(w, cap, width, b2, b3, b4), sum.limit(x, 1020n, p, cap, end), width),
        next, width, b2, b3, b4)

def small.drop(+v: U32, +max: Nat, e: {1n+max == Lemmas.pow2(18n) : Nat}, h: MNat.le(U32.to_nat(v), max)) ->
  {Header.drop.digits(6n, v) == 0 : U32}:
  %Equal.sym(U32, Header.drop.digits(6n, v), U32{Field.wshr(18n, 32n, Field.word(v))}, Header.drop.shift(6n, v)) :
    {_ == 0 : U32}
  %Field.shrn_word(18n, v) : {_ == 0 : U32}
  Lemmas.u32_to_nat_inj(U32.shrn(v, 18n), 0, (
    %Equal.sym(Nat, U32.to_nat(U32.shrn(v, 18n)), Nat.div(U32.to_nat(v), Lemmas.pow2(18n)), Field.shrn_nat(v, 18n)) :
      {_ == 0n : Nat}
    %e : {Nat.div(U32.to_nat(v), _) == 0n : Nat}
    MNat.div_eq_zero_of_le(U32.to_nat(v), max, h)))

def field.read(+t: Tree.Tree<U32>, +j: U32, +v: U32, high: {Header.drop.digits(6n, v) == 0 : U32},
  reads: Header.ReadSpan(Header.digits(6n, v, 0 <> 32 <> Nil{}), t, j)) ->
  {Tar.oct(Tree.reify(U32, t), j, 8) == (Tree.reify(U32, t), v, True{}) : Array<U32> & U32 & Bool}:
  +s = {Header.Oct{0, 0, True{}} : Header.Oct}
  +tail : List<&2, U32> = 0 <> 32 <> Nil{}
  +xs = Header.digits(6n, v, tail)
  +r = Header.oct.read(8n, t, j, s)
  %Equal.sym(Array<U32> & U32 & Bool, Header.oct.actual(8n, t, j, s), Header.oct.last(t, r), Header.oct.bridge(8n, t, j, s)) :
    {_ == (Tree.reify(U32, t), v, True{}) : Array<U32> & U32 & Bool}
  %Equal.sym(Header.Oct, r, Header.scan(xs, s), Header.read.scan(xs, t, j, s, reads)) :
    {Header.oct.last(t, _) == (Tree.reify(U32, t), v, True{}) : Array<U32> & U32 & Bool}
  %Equal.sym(Header.Oct, Header.scan(xs, s), Header.scan(tail, Header.Oct{1, v, True{}}), Header.digits.scan(6n, v, tail, high)) :
    {Header.oct.last(t, _) == (Tree.reify(U32, t), v, True{}) : Array<U32> & U32 & Bool}
  {==}

def plain.sum(f: Nat, +t: Tree.Tree<U32>, +k: U32) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+p:
      Nat.add(U32.to_nat(Tar.wsum(Tree.read(U32, t, k))), plain.sum(p, t, U32.add(k, 1)))

def add.exact(+a: U32, +b: U32, +x: Nat, +y: Nat, +cap: Nat, ha: MNat.le(U32.to_nat(a), x), hb: MNat.le(U32.to_nat(b), y),
  max: MNat.lt(Nat.add(x, y), cap), width: MNat.le(cap, Lemmas.pow2(32n))) ->
  {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +an = U32.to_nat(a)
  +bn = U32.to_nat(b)
  +m = Nat.add(x, y)
  Lemmas.u32_add_nat(a, b, MNat.lt_of_lt_of_le(Nat.add(an, bn), cap, Lemmas.pow2(32n),
    MNat.lt_of_le_of_lt(Nat.add(an, bn), m, cap, add.nat.le(a, b, x, y, ha, hb), max), width))

def sum.join(+before: Nat, +word: Nat, +after: Nat, +acc: Nat, e: {acc == Nat.add(before, word) : Nat}) ->
  {Nat.add(acc, after) == Nat.add(before, Nat.add(word, after)) : Nat}:
  %Equal.sym(Nat, acc, Nat.add(before, word), e) : {Nat.add(_, after) == Nat.add(before, Nat.add(word, after)) : Nat}
  MNat.add_assoc(before, word, after)

def sum.exact(f: Nat, +t: Tree.Tree<U32>, +k: U32, +acc: U32, +x: Nat, +cap: Nat,
  +ac: MNat.le(U32.to_nat(acc), x), +end: MNat.lt(Nat.add(x, Nat.mul(f, 1020n)), cap), +width: MNat.le(cap, Lemmas.pow2(32n)),
  +b2: MNat.lt(510n, cap), +b3: MNat.lt(765n, cap), +b4: MNat.lt(1020n, cap)) ->
  {U32.to_nat(Header.sum(f, t, k, acc)) == Nat.add(U32.to_nat(acc), plain.sum(f, t, k)) : Nat}:
  match f:
    case 0n:
      MNat.add_zero_sym(U32.to_nat(acc))
    case 1n+ +p:
      +w = Tree.read(U32, t, k)
      +s = Tar.wsum(w)
      +a = U32.add(acc, s)
      +y = Nat.add(x, 1020n)
      +i = U32.add(k, 1)
      +hb = word.bound(w, cap, width, b2, b3, b4)
      +limit = sum.limit(x, 1020n, p, cap, end)
      +next : MNat.lt(Nat.add(y, Nat.mul(p, 1020n)), cap) = (%sum.reassoc(x, 1020n, p) : MNat.lt(_, cap); end)
      Equal.trans(Nat, U32.to_nat(Header.sum(p, t, i, a)), Nat.add(U32.to_nat(a), plain.sum(p, t, i)),
        Nat.add(U32.to_nat(acc), Nat.add(U32.to_nat(s), plain.sum(p, t, i))),
        sum.exact(p, t, i, a, y, cap, add.bound(acc, s, x, 1020n, cap, ac, hb, limit, width), next, width, b2, b3, b4),
        sum.join(U32.to_nat(acc), U32.to_nat(s), plain.sum(p, t, i), U32.to_nat(a), add.exact(acc, s, x, 1020n, cap, ac, hb, limit, width)))

def WordsSame(f: Nat, +old: Tree.Tree<U32>, +new: Tree.Tree<U32>, +k: U32) -> Type:
  match f:
    case 0n:
      Unit
    case 1n+p:
      {Tree.read(U32, old, k) == Tree.read(U32, new, k) : U32} & WordsSame(p, old, new, U32.add(k, 1))

def plain.same(f: Nat, +old: Tree.Tree<U32>, +new: Tree.Tree<U32>, +k: U32, eq: WordsSame(f, old, new, k)) ->
  {plain.sum(f, old, k) == plain.sum(f, new, k) : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+ +p:
      (head, rest) = eq
      +j = U32.add(k, 1)
      %head : {Nat.add(U32.to_nat(Tar.wsum(Tree.read(U32, old, k))), plain.sum(p, old, j)) == Nat.add(U32.to_nat(Tar.wsum(_)), plain.sum(p, new, j)) : Nat}
      %plain.same(p, old, new, j, rest) :
        {Nat.add(U32.to_nat(Tar.wsum(Tree.read(U32, old, k))), plain.sum(p, old, j)) ==
         Nat.add(U32.to_nat(Tar.wsum(Tree.read(U32, old, k))), _) : Nat}
      {==}

def plain.split(f: Nat, +tail: Nat, +t: Tree.Tree<U32>, +k: U32) ->
  {plain.sum(Nat.add(f, tail), t, k) == Nat.add(plain.sum(f, t, k), plain.sum(tail, t, Packed.advance(f, k))) : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+ +p:
      +w = U32.to_nat(Tar.wsum(Tree.read(U32, t, k)))
      +i = U32.add(k, 1)
      %Equal.sym(Nat, plain.sum(Nat.add(p, tail), t, i),
        Nat.add(plain.sum(p, t, i), plain.sum(tail, t, Packed.advance(p, i))), plain.split(p, tail, t, i)) :
        {Nat.add(w, _) == Nat.add(Nat.add(w, plain.sum(p, t, i)), plain.sum(tail, t, Packed.advance(p, i))) : Nat}
      MNat.add_assoc_sym(w, plain.sum(p, t, i), plain.sum(tail, t, Packed.advance(p, i)))

def subtract.field(+sum: U32, +a: U32, +b: U32, +outside: Nat,
  +es: {U32.to_nat(sum) == Nat.add(U32.to_nat(a), Nat.add(U32.to_nat(b), outside)) : Nat}) ->
  {U32.to_nat(U32.sub(U32.sub(sum, a), b)) == outside : Nat}:
  +n = U32.to_nat(sum)
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +first : MNat.le(x, n) = (%Equal.sym(Nat, n, Nat.add(x, Nat.add(y, outside)), es) : MNat.le(x, _); MNat.le_add_right(x, Nat.add(y, outside)))
  +mid = U32.sub(sum, a)
  +em : {U32.to_nat(mid) == Nat.add(y, outside) : Nat} =
    Equal.trans(Nat, U32.to_nat(mid), Nat.sub(n, x), Nat.add(y, outside), Lemmas.u32_sub_nat(sum, a, first),
      (%Equal.sym(Nat, n, Nat.add(x, Nat.add(y, outside)), es) : {Nat.sub(_, x) == Nat.add(y, outside) : Nat}; MNat.add_sub_cancel_left(x, Nat.add(y, outside))))
  +second : MNat.le(y, U32.to_nat(mid)) =
    (%Equal.sym(Nat, U32.to_nat(mid), Nat.add(y, outside), em) : MNat.le(y, _); MNat.le_add_right(y, outside))
  %Equal.sym(Nat, U32.to_nat(U32.sub(mid, b)), Nat.sub(U32.to_nat(mid), y), Lemmas.u32_sub_nat(mid, b, second)) : {_ == outside : Nat}
  %Equal.sym(Nat, U32.to_nat(mid), Nat.add(y, outside), em) : {Nat.sub(_, y) == outside : Nat}
  MNat.add_sub_cancel_left(y, outside)

def checksum.tree(+t: Tree.Tree<U32>, +v: U32) -> Tree.Tree<U32>:
  Header.oct(6n, Packed.poke(t, 154, 0), 153, v)

def checksum.actual(+t: Tree.Tree<U32>, +v: U32) ->
  {Tar.hdr.ck((Tree.reify(U32, t), v)) == Tree.reify(U32, checksum.tree(t, v)) : Array<U32>}:
  %Hub.poke(t, 154, 0) : {Tar.oct.put(6n, _, 153, v) == Tree.reify(U32, checksum.tree(t, v)) : Array<U32>}
  Header.write.oct(6n, Packed.poke(t, 154, 0), 153, v)

def checksum.write(+d: Nat, +limit: Nat, +t: Tree.Tree<U32>, +v: U32,
  shape: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 32n),
  +hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +end: MNat.lt(156n, limit), trailer: {Packed.peek(t, 155) == 32 : U32}) ->
  Header.ReadSpan(Header.digits(6n, v, 0 <> 32 <> Nil{}), checksum.tree(t, v), 148):
  (before, after) = shape
  +dst = Packed.poke(t, 154, 0)
  Frame.checksum.span(d, limit, dst, 148, v, Frame.put.shape(d, t, 154, 0, after), hd, hl, hu, end,
    (Packed.poke_same(t, 154, 0), Frame.span.put.head(t, d, limit, 154, 155, 0, 32, before, hd, hl, {==},
      MNat.lt_trans(155n, 156n, limit, {==}, end), trailer), Unit{}))

def checksum.read.link(-a: Array<U32>, -b: Array<U32>, +v: U32, eq: {a == b : Array<U32>},
  ok: {Tar.oct(b, 148, 8) == (b, v, True{}) : Array<U32> & U32 & Bool}) ->
  {Tar.oct(a, 148, 8) == (a, v, True{}) : Array<U32> & U32 & Bool}:
  %Equal.sym(Array<U32>, a, b, eq) : {Tar.oct(_, 148, 8) == (_, v, True{}) : Array<U32> & U32 & Bool}
  ok

def checksum.roundtrip(+d: Nat, +limit: Nat, +t: Tree.Tree<U32>, +v: U32,
  shape: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n),
  hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), hu: MNat.le(limit, Lemmas.pow2(32n)),
  end: MNat.lt(156n, limit), trailer: {Packed.peek(t, 155) == 32 : U32}, high: {Header.drop.digits(6n, v) == 0 : U32}) ->
  {Tar.oct(Tar.hdr.ck((Tree.reify(U32, t), v)), 148, 8) == (Tar.hdr.ck((Tree.reify(U32, t), v)), v, True{}) : Array<U32> & U32 & Bool}:
  checksum.read.link(Tar.hdr.ck((Tree.reify(U32, t), v)), Tree.reify(U32, checksum.tree(t, v)), v, checksum.actual(t, v),
    field.read(checksum.tree(t, v), 148, v, high, checksum.write(d, limit, t, v, Bound.shape_copy(d, Packed.as_bits(t), shape), hd, hl, hu, end, trailer)))

def outside.range(+f: Nat, +g: Nat, +t: Tree.Tree<U32>) -> Nat:
  Nat.add(plain.sum(f, t, 0), plain.sum(g, t, 39))

def outside.sum(+t: Tree.Tree<U32>) -> Nat:
  outside.range(37n, 89n, t)

def front.field(+p: Nat, +x: Nat, +y: Nat, +q: Nat) ->
  {Nat.add(p, Nat.add(x, Nat.add(y, q))) == Nat.add(x, Nat.add(y, Nat.add(p, q))) : Nat}:
  %MNat.add_left_comm_sym(p, x, Nat.add(y, q)) :
    {_ == Nat.add(x, Nat.add(y, Nat.add(p, q))) : Nat}
  Equal.cong(Nat, Nat, r => Nat.add(x, r), Nat.add(p, Nat.add(y, q)), Nat.add(y, Nat.add(p, q)), MNat.add_left_comm(p, y, q))

def partition(+prefix: Nat, +suffix: Nat, +t: Tree.Tree<U32>, +j: U32) ->
  {plain.sum(Nat.add(prefix, 2n+suffix), t, j) ==
    Nat.add(U32.to_nat(Tar.wsum(Tree.read(U32, t, Packed.advance(prefix, j)))),
      Nat.add(U32.to_nat(Tar.wsum(Tree.read(U32, t, U32.add(Packed.advance(prefix, j), 1)))),
        Nat.add(plain.sum(prefix, t, j), plain.sum(suffix, t, Packed.advance(2n+prefix, j))))) : Nat}:
  +k = Packed.advance(prefix, j)
  +l = U32.add(k, 1)
  +p = plain.sum(prefix, t, j)
  +q = plain.sum(suffix, t, U32.add(l, 1))
  +x = U32.to_nat(Tar.wsum(Tree.read(U32, t, k)))
  +y = U32.to_nat(Tar.wsum(Tree.read(U32, t, l)))
  %Equal.sym(Nat, plain.sum(Nat.add(prefix, 2n+suffix), t, j),
    Nat.add(p, plain.sum(2n+suffix, t, k)), plain.split(prefix, 2n+suffix, t, j)) :
    {_ == Nat.add(x, Nat.add(y, Nat.add(p, plain.sum(suffix, t, Packed.advance(2n+prefix, j))))) : Nat}
  %Equal.sym(Nat, Nat.add(2n, prefix), Nat.add(prefix, 2n), MNat.add_comm(2n, prefix)) :
    {Nat.add(p, Nat.add(x, Nat.add(y, q))) == Nat.add(x, Nat.add(y, Nat.add(p, plain.sum(suffix, t, Packed.advance(_, j))))) : Nat}
  %Equal.sym(U32, Packed.advance(Nat.add(prefix, 2n), j), U32.add(l, 1), Packed.advance_add(prefix, 2n, j)) :
    {Nat.add(p, Nat.add(x, Nat.add(y, q))) == Nat.add(x, Nat.add(y, Nat.add(p, plain.sum(suffix, t, _)))) : Nat}
  front.field(p, x, y, q)

def outside.same(+old: Tree.Tree<U32>, +new: Tree.Tree<U32>, pre: WordsSame(37n, old, new, 0), post: WordsSame(89n, old, new, 39)) ->
  {outside.sum(old) == outside.sum(new) : Nat}:
  Equal.trans(Nat, outside.sum(old), Nat.add(plain.sum(37n, old, 0), plain.sum(89n, new, 39)), outside.sum(new),
    Equal.cong(Nat, Nat, q => Nat.add(plain.sum(37n, old, 0), q), plain.sum(89n, old, 39), plain.sum(89n, new, 39), plain.same(89n, old, new, 39, post)),
    Equal.cong(Nat, Nat, p => Nat.add(p, plain.sum(89n, new, 39)), plain.sum(37n, old, 0), plain.sum(37n, new, 0), plain.same(37n, old, new, 0, pre)))

def add.spaces(+body: U32, +spaces: U32, +stored: U32, +e: {Nat.add(U32.to_nat(body), U32.to_nat(spaces)) == U32.to_nat(stored) : Nat}) ->
  {U32.add(body, spaces) == stored : U32}:
  +n = Nat.add(U32.to_nat(body), U32.to_nat(spaces))
  +lt : MNat.lt(n, Lemmas.pow2(32n)) = Lemmas.lt_rw(n, U32.to_nat(stored), Lemmas.pow2(32n), e, Lemmas.u32_to_nat_lt(stored))
  Lemmas.u32_to_nat_inj(U32.add(body, spaces), stored,
    Equal.trans(Nat, U32.to_nat(U32.add(body, spaces)), n, U32.to_nat(stored), Lemmas.u32_add_nat(body, spaces, lt), e))

def adjusted(+sum: U32, +a: U32, +b: U32, +stored: U32, +old: Nat, +new: Nat,
  es: {U32.to_nat(sum) == Nat.add(U32.to_nat(a), Nat.add(U32.to_nat(b), new)) : Nat},
  source: {U32.to_nat(stored) == Nat.add(old, 256n) : Nat}, outside: {old == new : Nat}) ->
  {U32.add(U32.sub(U32.sub(sum, a), b), 256) == stored : U32}:
  +sub = U32.sub(U32.sub(sum, a), b)
  +left = Nat.add(old, 256n)
  +right = Nat.add(U32.to_nat(sub), 256n)
  +e = subtract.field(sum, a, b, new, es)
  +rl : {right == left : Nat} = Equal.cong(Nat, Nat, n => Nat.add(n, 256n), U32.to_nat(sub), old,
    Equal.trans(Nat, U32.to_nat(sub), new, old, e, Equal.sym(Nat, old, new, outside)))
  add.spaces(sub, 256, stored, Equal.trans(Nat, right, left, U32.to_nat(stored), rl, Equal.sym(Nat, U32.to_nat(stored), left, source)))

def header.equation(+prefix: Nat, +suffix: Nat, +t: Tree.Tree<U32>, +cap: Nat,
  end: MNat.lt(Nat.mul(Nat.add(prefix, 2n+suffix), 1020n), cap), width: MNat.le(cap, Lemmas.pow2(32n)),
  b2: MNat.lt(510n, cap), b3: MNat.lt(765n, cap), b4: MNat.lt(1020n, cap)) ->
  {U32.to_nat(Header.sum(Nat.add(prefix, 2n+suffix), t, 0, 0)) ==
    Nat.add(U32.to_nat(Tar.wsum(Tree.read(U32, t, Packed.advance(prefix, 0)))),
      Nat.add(U32.to_nat(Tar.wsum(Tree.read(U32, t, U32.add(Packed.advance(prefix, 0), 1)))),
        Nat.add(plain.sum(prefix, t, 0), plain.sum(suffix, t, Packed.advance(2n+prefix, 0))))) : Nat}:
  +f = Nat.add(prefix, 2n+suffix)
  +x = U32.to_nat(Tar.wsum(Tree.read(U32, t, Packed.advance(prefix, 0))))
  +y = U32.to_nat(Tar.wsum(Tree.read(U32, t, U32.add(Packed.advance(prefix, 0), 1))))
  +rest = Nat.add(plain.sum(prefix, t, 0), plain.sum(suffix, t, Packed.advance(2n+prefix, 0)))
  Equal.trans(Nat, U32.to_nat(Header.sum(f, t, 0, 0)), plain.sum(f, t, 0), Nat.add(x, Nat.add(y, rest)),
    sum.exact(f, t, 0, 0, 0n, cap, {==}, end, width, b2, b3, b4), partition(prefix, suffix, t, 0))

def spaced(+value: Nat, +a: Nat, +b: Nat, +rest: Nat, eq: {value == Nat.add(a, Nat.add(b, rest)) : Nat},
  ea: {a == 128n : Nat}, eb: {b == 128n : Nat}) ->
  {value == Nat.add(rest, 256n) : Nat}:
  %Equal.sym(Nat, value, Nat.add(a, Nat.add(b, rest)), eq) :
    {_ == Nat.add(rest, 256n) : Nat}
  %Equal.sym(Nat, a, 128n, ea) : {Nat.add(_, Nat.add(b, rest)) == Nat.add(rest, 256n) : Nat}
  %Equal.sym(Nat, b, 128n, eb) : {Nat.add(128n, Nat.add(_, rest)) == Nat.add(rest, 256n) : Nat}
  MNat.add_comm(256n, rest)

def word.spaces(+w: U32, a: {Lane.head_byte(Lane.lanes(4n, w)) == 32 : U32},
  b: {Lane.head_byte(Lane.lanes(3n, U32.shrn(w, 8n))) == 32 : U32},
  c: {Lane.head_byte(Lane.lanes(2n, U32.shrn(w, 16n))) == 32 : U32},
  d: {Lane.head_byte(Lane.lanes(1n, U32.shrn(w, 24n))) == 32 : U32}) -> {w == 538976288 : U32}:
  +z : U32 = 538976288
  Lane.ext(4n, w, z, Lane.full(w), Lane.full(z), (
    %Equal.sym(U32, Lane.head_byte(Lane.lanes(4n, w)), 32, a) :
      {SCon{Chr{_}, Lane.lanes(3n, U32.shrn(w, 8n))} == Lane.lanes(4n, z) : String}
    %Equal.sym(U32, Lane.head_byte(Lane.lanes(3n, U32.shrn(w, 8n))), 32, b) :
      {SCon{Chr{32}, SCon{Chr{_}, Lane.lanes(2n, U32.shrn(w, 16n))}} == Lane.lanes(4n, z) : String}
    %Equal.sym(U32, Lane.head_byte(Lane.lanes(2n, U32.shrn(w, 16n))), 32, c) :
      {SCon{Chr{32}, SCon{Chr{32}, SCon{Chr{_}, Lane.lanes(1n, U32.shrn(w, 24n))}}} == Lane.lanes(4n, z) : String}
    %Equal.sym(U32, Lane.head_byte(Lane.lanes(1n, U32.shrn(w, 24n))), 32, d) :
      {SCon{Chr{32}, SCon{Chr{32}, SCon{Chr{32}, SCon{Chr{_}, SNil{}}}}} == Lane.lanes(4n, z) : String}
    {==}))

def spaces.left(+t: Tree.Tree<U32>, span: Header.ReadSpan(32 <> 32 <> 32 <> 32 <> Nil{}, t, 148)) ->
  {Tree.read(U32, t, 37) == 538976288 : U32}:
  (a, b, c, d, tail) = span
  word.spaces(Tree.read(U32, t, 37), a, b, c, d)

def spaces.right(+t: Tree.Tree<U32>, span: Header.ReadSpan(32 <> 32 <> 32 <> 32 <> Nil{}, t, 152)) ->
  {Tree.read(U32, t, 38) == 538976288 : U32}:
  (a, b, c, d, tail) = span
  word.spaces(Tree.read(U32, t, 38), a, b, c, d)

def product.limit(+f: Nat, +w: Nat, +x: Nat, +top: Nat, +cap: Nat,
  bound: MNat.le(w, x), prod: {Nat.mul(f, x) == top : Nat}, room: MNat.lt(top, cap)) ->
  MNat.lt(Nat.mul(f, w), cap):
  MNat.lt_of_le_of_lt(Nat.mul(f, w), Nat.mul(f, x), cap, MNat.mul_le_mul_left(w, x, f, bound),
    Lemmas.lt_rw(Nat.mul(f, x), top, cap, prod, room))

def product.power(+a: Nat, +b: Nat, +c: Nat, +f: Nat, +cap: Nat, +w: Nat, ef: {f == Lemmas.pow2(a) : Nat},
  ec: {cap == Lemmas.pow2(c) : Nat}, weight: MNat.le(w, Lemmas.pow2(b)), room: MNat.lt(Nat.add(a, b), c)) ->
  MNat.lt(Nat.mul(f, w), cap):
  +x = Lemmas.pow2(b)
  +p = Lemmas.pow2(a)
  +sum = Nat.add(a, b)
  +top = Lemmas.pow2(sum)
  +prod : {Nat.mul(f, x) == top : Nat} = Equal.trans(Nat, Nat.mul(f, x), Nat.mul(p, x), top,
    Equal.cong(Nat, Nat, v => Nat.mul(v, x), f, p, ef),
    Equal.sym(Nat, top, Nat.mul(p, x), Field.pow2_add(a, b)))
  +upper : MNat.lt(top, cap) =
    (%Equal.sym(Nat, cap, Lemmas.pow2(c), ec) : MNat.lt(top, _); Field.pow2_lt(sum, c, room))
  product.limit(f, w, x, top, cap, weight, prod, upper)

def header.sum.limit(+f: Nat, +cap: Nat, ef: {f == Lemmas.pow2(7n) : Nat}, ec: {cap == Lemmas.pow2(18n) : Nat}) ->
  MNat.lt(Nat.mul(f, 1020n), cap):
  product.power(7n, 10n, 18n, f, cap, 1020n, ef, ec, {==}, {==})

def small.cut(cap: Nat, +v: U32, e: {cap == Lemmas.pow2(18n) : Nat}, h: MNat.lt(U32.to_nat(v), cap)) ->
  {Header.drop.digits(6n, v) == 0 : U32}:
  match cap:
    case 0n:
      Empty.absurd({Header.drop.digits(6n, v) == 0 : U32}, MNat.lt_zero(U32.to_nat(v))(h))
    case 1n+ +max:
      small.drop(v, max, e, MNat.le_of_lt_succ(U32.to_nat(v), max, h))

def cap.bound(+n: Nat, +cap: Nat, ec: {cap == Lemmas.pow2(18n) : Nat}, hn: MNat.le(n, Lemmas.pow2(10n))) -> MNat.lt(n, cap):
  %Equal.sym(Nat, cap, Lemmas.pow2(18n), ec) : MNat.lt(n, _)
  MNat.lt_of_le_of_lt(n, Lemmas.pow2(10n), Lemmas.pow2(18n), hn, Field.pow2_lt(10n, 18n, {==}))

def cap.width(+cap: Nat, ec: {cap == Lemmas.pow2(18n) : Nat}) -> MNat.le(cap, Lemmas.pow2(32n)):
  %Equal.sym(Nat, cap, Lemmas.pow2(18n), ec) : MNat.le(_, Lemmas.pow2(32n))
  MNat.le_of_lt(Lemmas.pow2(18n), Lemmas.pow2(32n), Field.pow2_lt(18n, 32n, {==}))

def header.small(+f: Nat, +cap: Nat, +t: Tree.Tree<U32>, +ef: {f == Lemmas.pow2(7n) : Nat}, +ec: {cap == Lemmas.pow2(18n) : Nat}) ->
  {Header.drop.digits(6n, Header.sum(f, t, 0, 0)) == 0 : U32}:
  +end = header.sum.limit(f, cap, ef, ec)
  +a = Header.sum(f, t, 0, 0)
  +u = Nat.mul(f, 1020n)
  +total = sum.bound(f, t, 0, 0, 0n, cap, {==}, end, cap.width(cap, ec),
    cap.bound(510n, cap, ec, {==}), cap.bound(765n, cap, ec, {==}), cap.bound(1020n, cap, ec, {==}))
  small.cut(cap, a, ec, MNat.lt_of_le_of_lt(U32.to_nat(a), u, cap, total, end))

def add.right.bound(+a: U32, +b: U32, e: {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}) ->
  MNat.le(U32.to_nat(b), U32.to_nat(U32.add(a, b))):
  %Equal.sym(Nat, U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b)), e) :
    MNat.le(U32.to_nat(b), _)
  MNat.le_add_left(U32.to_nat(b), U32.to_nat(a))

def word.high.lower(+w: U32, +cap: Nat, +width: MNat.le(cap, Lemmas.pow2(32n)),
  b2: MNat.lt(510n, cap), b3: MNat.lt(765n, cap), b4: MNat.lt(1020n, cap)) ->
  MNat.le(U32.to_nat(U32.shrn(w, 24n)), U32.to_nat(Tar.wsum(w))):
  +a = U32.and(w, 255)
  +b = U32.and(U32.shrn(w, 8n), 255)
  +c = U32.and(U32.shrn(w, 16n), 255)
  +d = U32.shrn(w, 24n)
  +ab = U32.add(a, b)
  +abc = U32.add(ab, c)
  +hab = add.bound(a, b, 255n, 255n, cap, mask.bound(w), mask.bound(U32.shrn(w, 8n)), b2, width)
  +habc = add.bound(ab, c, 510n, 255n, cap, hab, mask.bound(U32.shrn(w, 16n)), b3, width)
  add.right.bound(abc, d, add.exact(abc, d, 765n, 255n, cap, habc, high.bound(w), b4, width))

def mask.contradiction(+d: U32, z: {d == 0 : U32}, e: {U32.and(d, 255) == 32 : U32}) -> Empty:
  Packed.u32_ne_gt(32, 0, {==}, Equal.trans(U32, 32, U32.and(d, 255), 0,
    Equal.sym(U32, U32.and(d, 255), 32, e), Equal.cong(U32, U32, x => U32.and(x, 255), d, 0, z)))

def mask.positive(zero: Bool, +d: U32, z: {Nat.is_le(U32.to_nat(d), 0n) == zero : Bool},
  e: {U32.and(d, 255) == 32 : U32}) -> MNat.lt(0n, U32.to_nat(d)):
  match zero:
    case False{}:
      MNat.lt_of_not_le(U32.to_nat(d), 0n, z)
    case True{}:
      Empty.absurd(MNat.lt(0n, U32.to_nat(d)), mask.contradiction(d, Lemmas.u32_to_nat_inj(d, 0, MNat.le_zero_eq(U32.to_nat(d), z)), e))

def word.high.positive(+w: U32, +cap: Nat, high: {U32.and(U32.shrn(w, 24n), 255) == 32 : U32},
  width: MNat.le(cap, Lemmas.pow2(32n)), b2: MNat.lt(510n, cap), b3: MNat.lt(765n, cap), b4: MNat.lt(1020n, cap)) ->
  MNat.lt(0n, U32.to_nat(Tar.wsum(w))):
  +d = U32.shrn(w, 24n)
  MNat.lt_of_lt_of_le(0n, U32.to_nat(d), U32.to_nat(Tar.wsum(w)),
    mask.positive(Nat.is_le(U32.to_nat(d), 0n), d, {==}, high),
    word.high.lower(w, cap, width, b2, b3, b4))

def header.nonzero(+s: U32, +a: Nat, +w: U32, +rest: Nat, +cap: Nat,
  exact: {U32.to_nat(s) == Nat.add(a, Nat.add(U32.to_nat(Tar.wsum(w)), rest)) : Nat},
  high: {U32.and(U32.shrn(w, 24n), 255) == 32 : U32},
  width: MNat.le(cap, Lemmas.pow2(32n)), b2: MNat.lt(510n, cap), b3: MNat.lt(765n, cap), b4: MNat.lt(1020n, cap)) ->
  {U32.is_eq(s, 0) == False{} : Bool}:
  +b = U32.to_nat(Tar.wsum(w))
  +br = Nat.add(b, rest)
  +sum = Nat.add(a, br)
  +h = word.high.positive(w, cap, high, width, b2, b3, b4)
  +pos = MNat.lt_of_lt_of_le(0n, b, sum, h, MNat.le_trans(b, br, sum, MNat.le_add_right(b, rest), MNat.le_add_left(br, a)))
  Packed.u32_eq_false_gt(0, s, (%Equal.sym(Nat, U32.to_nat(s), sum, exact) : MNat.lt(0n, _); pos))
