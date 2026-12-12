import Base
import ./tar.bend as Tar
import ./header-proof.bend as H
import ./header-frame-proof.bend as F
import ../bits/array-proof.bend as Bound
import ../bytes/append-proof.bend as Packed
import ../bytes/ascii-proof.bend as ASCII
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bytes/bytes.bend as Local
import ../bytes/decimal-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def threshold(small: Bool, +v: U32, e: {U32.is_lt(v, 10) == small : Bool}) ->
  {U32.is_le(10, v) == Bool.not(small) : Bool}:
  match small:
    case True{}:
      +a = U32.to_nat(v)
      +b = U32.to_nat(10)
      +l = Lemmas.u32_is_lt_nat(v, 10)
      Equal.trans(Bool, U32.is_le(10, v), Nat.is_le(b, a), False{}, Lemmas.u32_is_le_nat(10, v),
        MNat.not_le_of_lt(a, b, Equal.trans(Bool, Nat.is_lt(a, b), U32.is_lt(v, 10), True{}, Equal.sym(Bool, U32.is_lt(v, 10), Nat.is_lt(a, b), l), e)))
    case False{}:
      +a = U32.to_nat(v)
      +b = U32.to_nat(10)
      +l = Lemmas.u32_is_lt_nat(v, 10)
      Equal.trans(Bool, U32.is_le(10, v), Nat.is_le(b, a), True{}, Lemmas.u32_is_le_nat(10, v),
        MNat.le_of_not_lt(a, b, Equal.trans(Bool, Nat.is_lt(a, b), U32.is_lt(v, 10), False{}, Equal.sym(Bool, U32.is_lt(v, 10), Nat.is_lt(a, b), l), e)))

def count.zero(f: Nat, +c: U32) -> {Tar.digits.go(f, 0, c) == c : U32}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      count.zero(p, c)

def width.step(small: Bool, +p: Nat, +v: U32, +c: U32, +e: {U32.is_lt(v, 10) == small : Bool},
  ih: {Tar.digits.go(p, D.quotient(v), U32.add(c, 1)) == Local.u32.width(p, U32.is_lt(D.quotient(v), 10), D.quotient(v), U32.add(c, 1)) : U32}) ->
  {Tar.digits.go(1n+p, v, c) == Local.u32.width(1n+p, small, v, c) : U32}:
  match small:
    case True{}:
      %Equal.sym(Bool, U32.is_le(10, v), False{}, threshold(True{}, v, e)) :
        {Tar.digits.go(p, D.quotient(v), Bool.pick(U32, _, U32.add(c, 1), c)) == c : U32}
      %Equal.sym(U32, D.quotient(v), 0, D.small_quotient(v, e)) : {Tar.digits.go(p, _, c) == c : U32}
      count.zero(p, c)
    case False{}:
      +q = D.quotient(v)
      %Equal.sym(Bool, U32.is_le(10, v), True{}, threshold(False{}, v, e)) :
        {Tar.digits.go(p, q, Bool.pick(U32, _, U32.add(c, 1), c)) == Local.u32.width(p, U32.is_lt(q, 10), q, U32.add(c, 1)) : U32}
      ih

def width.bridge(+f: Nat, +v: U32, +c: U32) ->
  {Tar.digits.go(f, v, c) == Local.u32.width(f, U32.is_lt(v, 10), v, c) : U32}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      width.step(U32.is_lt(v, 10), p, v, c, {==}, width.bridge(p, D.quotient(v), U32.add(c, 1)))

def nine.small(+v: U32) -> {U32.is_lt(D.divide(9n, v), 10) == True{} : Bool}:
  +q = D.divide(9n, v)
  +top = D.divide(9n, 4294967295)
  +le = D.divide_le(9n, v, 4294967295, D.u32_le_max(v))
  +ha = Equal.trans(Bool, Nat.is_le(U32.to_nat(q), U32.to_nat(top)), U32.is_le(q, top), True{},
    Equal.sym(Bool, U32.is_le(q, top), Nat.is_le(U32.to_nat(q), U32.to_nat(top)), Lemmas.u32_is_le_nat(q, top)), le)
  Equal.trans(Bool, U32.is_lt(q, 10), Nat.is_lt(U32.to_nat(q), U32.to_nat(10)), True{}, Lemmas.u32_is_lt_nat(q, 10),
    MNat.lt_of_le_of_lt(U32.to_nat(q), U32.to_nat(top), U32.to_nat(10), ha, {==}))

def advance.count(+v: U32, +c: U32) -> U32:
  Bool.pick(U32, U32.is_le(10, v), U32.add(c, 1), c)

def end.count(+v: U32, +c: U32, small: {U32.is_lt(v, 10) == True{} : Bool}) -> {Tar.digits.go(1n, v, c) == c : U32}:
  %Equal.sym(Bool, U32.is_le(10, v), False{}, threshold(True{}, v, small)) : {Bool.pick(U32, _, U32.add(c, 1), c) == c : U32}
  {==}

def digits.pad(+f: Nat, +v: U32, +c: U32, small: {U32.is_lt(D.divide(f, v), 10) == True{} : Bool}) ->
  {Tar.digits.go(1n+f, v, c) == Tar.digits.go(f, v, c) : U32}:
  match f:
    case 0n:
      end.count(v, c, small)
    case 1n+p:
      digits.pad(p, D.quotient(v), advance.count(v, c), small)

def digits.width(+v: U32) -> {Tar.digits(v) == Local.u32.width(10n, U32.is_lt(v, 10), v, 1) : U32}:
  +text = Local.u32.width(10n, U32.is_lt(v, 10), v, 1)
  +long = Tar.digits.go(10n, v, 1)
  Equal.trans(U32, Tar.digits(v), long, text, Equal.sym(U32, long, Tar.digits(v), digits.pad(9n, v, 1, nine.small(v))),
    width.bridge(10n, v, 1))

def digits.valid(+v: U32) -> {D.divide(U32.to_nat(Tar.digits(v)), v) == 0 : U32}:
  %Equal.sym(U32, Tar.digits(v), Local.u32.width(10n, U32.is_lt(v, 10), v, 1), digits.width(v)) :
    {D.divide(U32.to_nat(_), v) == 0 : U32}
  D.width_correct(v)

def digit(+v: U32) -> U32:
  U32.add(48, U32.mod(v, 10))

def digits(f: Nat, +v: U32, tail: List<&2, U32>) -> List<&2, U32>:
  match f:
    case 0n:
      tail
    case 1n+p:
      digits(p, D.quotient(v), digit(v) <> tail)

def put(f: Nat, +t: Tree.Tree<U32>, +j: U32, +v: U32) -> Tree.Tree<U32>:
  match f:
    case 0n:
      t
    case 1n+p:
      put(p, Packed.poke(t, j, digit(v)), U32.sub(j, 1), D.quotient(v))

def put.actual(+f: Nat, +t: Tree.Tree<U32>, +j: U32, +v: U32) ->
  {Tar.dec.put(f, Tree.reify(U32, t), j, v) == Tree.reify(U32, put(f, t, j, v)) : Array<U32>}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      %Hub.poke(t, j, digit(v)) : {Tar.dec.put(p, _, U32.sub(j, 1), D.quotient(v)) == Tree.reify(U32, put(1n+p, t, j, v)) : Array<U32>}
      put.actual(p, Packed.poke(t, j, digit(v)), U32.sub(j, 1), D.quotient(v))

def mod.small(+v: U32, h: MNat.lt(U32.to_nat(U32.mod(v, 10)), 10n)) -> {U32.is_lt(U32.mod(v, 10), 10) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.mod(v, 10), 10), Nat.is_lt(U32.to_nat(U32.mod(v, 10)), 10n), True{},
    Lemmas.u32_is_lt_nat(U32.mod(v, 10), 10), h)

def digit.byte(+v: U32, fact: {Nat.add(Nat.mul(U32.to_nat(D.quotient(v)), 10n), U32.to_nat(U32.mod(v, 10))) == U32.to_nat(v) : Nat}
  & MNat.lt(U32.to_nat(U32.mod(v, 10)), 10n)) -> {Local.b8(digit(v)) == digit(v) : U32}:
  (rebuild, h) = fact
  ASCII.b8_ascii(U32.mod(v, 10), mod.small(v, h))

def put.span.next(+p: Nat, +tail: List<&2, U32>, +t: Tree.Tree<U32>, +j: U32, +v: U32, +i: U32,
  back: {U32.sub(Packed.advance(1n+p, j), 1) == i : U32},
  proof: H.ReadSpan(digits(p, D.quotient(v), digit(v) <> tail), put(p, Packed.poke(t, i, digit(v)), U32.sub(i, 1), D.quotient(v)), j)) ->
  H.ReadSpan(digits(1n+p, v, tail), put(1n+p, t, U32.sub(Packed.advance(1n+p, j), 1), v), j):
  %Equal.sym(U32, U32.sub(Packed.advance(1n+p, j), 1), i, back) :
    H.ReadSpan(digits(p, D.quotient(v), digit(v) <> tail), put(p, Packed.poke(t, _, digit(v)), U32.sub(_, 1), D.quotient(v)), j)
  proof

def put.span(+f: Nat, +tail: List<&2, U32>, +t: Tree.Tree<U32>, +j: U32, +v: U32, +d: Nat, +limit: Nat,
  sh: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 32n),
  +hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +end: MNat.lt(Nat.add(H.span.len(tail), Nat.add(f, U32.to_nat(j))), limit),
  old: H.ReadSpan(tail, t, Packed.advance(f, j))) ->
  H.ReadSpan(digits(f, v, tail), put(f, t, U32.sub(Packed.advance(f, j), 1), v), j):
  match f sh:
    case 0n _:
      old
    case 1n+ +p Tuple{a, b}:
      +c = digit(v)
      +n = H.span.len(tail)
      +q = Nat.add(p, U32.to_nat(j))
      +i = Packed.advance(p, j)
      +next : MNat.lt(1n+Nat.add(n, q), limit) = (%MNat.add_succ(n, q) : MNat.lt(_, limit); end)
      +at = F.oct.span.bound(i, q, n, limit, F.oct.advance(p, j, n, limit, hu, next), next)
      +ej = F.span.byte.next(i, n, limit, hu, at)
      +e = F.advance.next(p, j)
      +dst = Packed.poke(t, i, c)
      keep = F.span.prepend(tail, t, i, c, d, limit, a, hd, hl, hu, at, ej,
        F.span.at(tail, t, Packed.advance(1n+p, j), U32.add(i, 1), e, old), digit.byte(v, Lemmas.u32_divmod_nat(v, 10, {==})))
      put.span.next(p, tail, t, j, v, i, F.retreat.one(Packed.advance(1n+p, j), i, e, ej),
        put.span(p, c <> tail, dst, j, D.quotient(v), d, limit,
          Bound.shape_copy(d, Packed.as_bits(dst), F.put.shape(d, t, i, c, b)), hd, hl, hu, next, keep))

def fit(+q: U32, +r: U32, +qmax: U32, +rmax: U32) -> Bool:
  Bool.or(U32.is_lt(q, qmax), Bool.and(U32.is_eq(q, qmax), U32.is_le(r, rmax)))

def remainder.limit(+q: Nat, +r: Nat, +rmax: Nat, +v: Nat, +max: Nat,
  h: MNat.le(v, max), e: {Nat.add(q, r) == v : Nat}, emax: {Nat.add(q, rmax) == max : Nat}) -> MNat.le(r, rmax):
  +le : MNat.le(Nat.add(q, r), Nat.add(q, rmax)) =
    (%Equal.sym(Nat, Nat.add(q, r), v, e) : MNat.le(_, Nat.add(q, rmax));
     %Equal.sym(Nat, Nat.add(q, rmax), max, emax) : MNat.le(v, _);
     h)
  %MNat.add_sub_cancel_left(q, r) : MNat.le(_, rmax)
  %MNat.add_sub_cancel_left(q, rmax) : MNat.le(Nat.sub(Nat.add(q, r), q), _)
  MNat.sub_le_sub_right(Nat.add(q, r), Nat.add(q, rmax), le, q)

def fit.equal(+q: U32, +r: U32, +rm: U32, +v: U32, +max: U32, +small: {U32.is_lt(q, q) == False{} : Bool},
  h: MNat.le(U32.to_nat(v), U32.to_nat(max)),
  e: {Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat(r)) == U32.to_nat(v) : Nat},
  em: {Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat(rm)) == U32.to_nat(max) : Nat}) -> {fit(q, r, q, rm) == True{} : Bool}:
  +le = Equal.trans(Bool, U32.is_le(r, rm), Nat.is_le(U32.to_nat(r), U32.to_nat(rm)), True{},
    Lemmas.u32_is_le_nat(r, rm), remainder.limit(Nat.mul(U32.to_nat(q), 10n), U32.to_nat(r), U32.to_nat(rm), U32.to_nat(v), U32.to_nat(max), h, e, em))
  %Equal.sym(Bool, U32.is_lt(q, q), False{}, small) : {Bool.or(_, Bool.and(U32.is_eq(q, q), U32.is_le(r, rm))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(q, q), True{}, D.eq_refl(q)) : {Bool.and(_, U32.is_le(r, rm)) == True{} : Bool}
  le

def fit.bounded(is_lt: Bool, +q: U32, +r: U32, +qm: U32, +rm: U32, +v: U32, +max: U32,
  +small: {U32.is_lt(q, qm) == is_lt : Bool}, less: MNat.le(U32.to_nat(q), U32.to_nat(qm)), h: MNat.le(U32.to_nat(v), U32.to_nat(max)),
  e: {Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat(r)) == U32.to_nat(v) : Nat},
  em: {Nat.add(Nat.mul(U32.to_nat(qm), 10n), U32.to_nat(rm)) == U32.to_nat(max) : Nat}) -> {fit(q, r, qm, rm) == True{} : Bool}:
  match is_lt:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(q, qm), True{}, small) : {Bool.or(_, Bool.and(U32.is_eq(q, qm), U32.is_le(r, rm))) == True{} : Bool}
      {==}
    case False{}:
      +a = U32.to_nat(q)
      +b = U32.to_nat(qm)
      +ge = MNat.le_of_not_lt(a, b, Equal.trans(Bool, Nat.is_lt(a, b), U32.is_lt(q, qm), False{},
        Equal.sym(Bool, U32.is_lt(q, qm), Nat.is_lt(a, b), Lemmas.u32_is_lt_nat(q, qm)), small))
      +qeq = Lemmas.u32_to_nat_inj(q, qm, MNat.le_antisymm(a, b, less, ge))
      %qeq : {fit(q, r, _, rm) == True{} : Bool}
      fit.equal(q, r, rm, v, max, (%Equal.sym(U32, q, qm, qeq) : {U32.is_lt(q, _) == False{} : Bool}; small), h, e,
        (%Equal.sym(U32, q, qm, qeq) : {Nat.add(Nat.mul(U32.to_nat(_), 10n), U32.to_nat(rm)) == U32.to_nat(max) : Nat}; em))

def fit.divmod(+v: U32, +max: U32, +h: {U32.is_le(v, max) == True{} : Bool},
  e: {Nat.add(Nat.mul(U32.to_nat(D.quotient(v)), 10n), U32.to_nat(U32.mod(v, 10))) == U32.to_nat(v) : Nat}
    & MNat.lt(U32.to_nat(U32.mod(v, 10)), 10n),
  em: {Nat.add(Nat.mul(U32.to_nat(D.quotient(max)), 10n), U32.to_nat(U32.mod(max, 10))) == U32.to_nat(max) : Nat}
    & MNat.lt(U32.to_nat(U32.mod(max, 10)), 10n)) ->
  {fit(D.quotient(v), U32.mod(v, 10), D.quotient(max), U32.mod(max, 10)) == True{} : Bool}:
  (rebuild, _) = e
  (max_rebuild, _) = em
  +q = D.quotient(v)
  +qm = D.quotient(max)
  +le = D.divide_le(1n, v, max, h)
  +qn = U32.to_nat(q)
  +qmn = U32.to_nat(qm)
  fit.bounded(U32.is_lt(q, qm), q, U32.mod(v, 10), qm, U32.mod(max, 10), v, max, {==},
    Equal.trans(Bool, Nat.is_le(qn, qmn), U32.is_le(q, qm), True{},
      Equal.sym(Bool, U32.is_le(q, qm), Nat.is_le(qn, qmn), Lemmas.u32_is_le_nat(q, qm)), le),
    Equal.trans(Bool, Nat.is_le(U32.to_nat(v), U32.to_nat(max)), U32.is_le(v, max), True{},
      Equal.sym(Bool, U32.is_le(v, max), Nat.is_le(U32.to_nat(v), U32.to_nat(max)), Lemmas.u32_is_le_nat(v, max)), h),
    rebuild, max_rebuild)

def fit.from.max(+v: U32, +max: U32, eq: {D.quotient(max) == 429496729 : U32}, er: {U32.mod(max, 10) == 5 : U32},
  h: {U32.is_le(v, max) == True{} : Bool}) ->
  {fit(D.quotient(v), U32.mod(v, 10), 429496729, 5) == True{} : Bool}:
  %eq : {fit(D.quotient(v), U32.mod(v, 10), _, 5) == True{} : Bool}
  %er : {fit(D.quotient(v), U32.mod(v, 10), D.quotient(max), _) == True{} : Bool}
  fit.divmod(v, max, h, Lemmas.u32_divmod_nat(v, 10, {==}), Lemmas.u32_divmod_nat(max, 10, {==}))

def fit.written(+v: U32) -> {fit(D.quotient(v), U32.mod(v, 10), 429496729, 5) == True{} : Bool}:
  fit.from.max(v, 4294967295, {==}, {==}, D.u32_le_max(v))

def cursor(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +lo: U32, +hi: U32) -> Bytes.Cursor:
  Bytes.Cursor{Bytes.Bytes{len, Tree.reify(U32, t)}, pos, lo, hi}

def scan(+n: Nat, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +lo: U32, +hi: U32, +acc: U32, +count: U32) -> Bytes.Cursor & Tar.Dec:
  Tar.dec.go(n, Bytes.Cursor.read(~Tar.DByte, ~Tar.dec.byte, cursor(len, t, pos, lo, hi), 1), acc, count, True{})

def read.byte(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +b: U32,
  at: {Packed.peek(t, pos) == b : U32}) ->
  {Tar.dec.byte(Bytes.Bytes{len, Tree.reify(U32, t)}, pos) ==
    (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{Tar.DByte{b, Bytes.in(48, b, 57)}}) : Bytes.Bytes & Maybe<&2, Tar.DByte>}:
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), pos), (Tree.reify(U32, t), Packed.peek(t, pos)), Hub.peek(t, pos)) :
    {Tar.dec.byte.of(len, _) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{Tar.DByte{b, Bytes.in(48, b, 57)}}) : Bytes.Bytes & Maybe<&2, Tar.DByte>}
  %Equal.sym(U32, Packed.peek(t, pos), b, at) :
    {Tar.dec.byte.of(len, (Tree.reify(U32, t), _)) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{Tar.DByte{b, Bytes.in(48, b, 57)}}) : Bytes.Bytes & Maybe<&2, Tar.DByte>}
  {==}

def read.one(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +lo: U32, +hi: U32, +b: U32, +test: Bool,
  room: {Bytes.Cursor.fits(len, pos, lo, hi, 1) == True{} : Bool}, at: {Packed.peek(t, pos) == b : U32},
  tag: {Bytes.in(48, b, 57) == test : Bool}) ->
  {Bytes.Cursor.read(~Tar.DByte, ~Tar.dec.byte, cursor(len, t, pos, lo, hi), 1) ==
    (cursor(len, t, U32.add(pos, 1), lo, hi), Some{Tar.DByte{b, test}}) : Bytes.Cursor & Maybe<&2, Tar.DByte>}:
  %Equal.sym(Bool, Bytes.Cursor.fits(len, pos, lo, hi, 1), True{}, room) :
    {Bytes.Cursor.read.if(~Tar.DByte, ~Tar.dec.byte, _, cursor(len, t, pos, lo, hi), 1) ==
      (cursor(len, t, U32.add(pos, 1), lo, hi), Some{Tar.DByte{b, test}}) : Bytes.Cursor & Maybe<&2, Tar.DByte>}
  %Equal.sym(Bytes.Bytes & Maybe<&2, Tar.DByte>, Tar.dec.byte(Bytes.Bytes{len, Tree.reify(U32, t)}, pos),
    (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{Tar.DByte{b, Bytes.in(48, b, 57)}}), read.byte(len, t, pos, b, at)) :
    {Bytes.Cursor.read.done(~Tar.DByte, pos, lo, hi, 1, _) ==
      (cursor(len, t, U32.add(pos, 1), lo, hi), Some{Tar.DByte{b, test}}) : Bytes.Cursor & Maybe<&2, Tar.DByte>}
  %Equal.sym(Bool, Bytes.in(48, b, 57), test, tag) :
    {(cursor(len, t, U32.add(pos, 1), lo, hi), Some{Tar.DByte{b, _}}) ==
      (cursor(len, t, U32.add(pos, 1), lo, hi), Some{Tar.DByte{b, test}}) : Bytes.Cursor & Maybe<&2, Tar.DByte>}
  {==}

def scan.digit(+n: Nat, +len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +v: U32, +count: U32,
  read: {Bytes.Cursor.read(~Tar.DByte, ~Tar.dec.byte, cursor(len, t, p, lo, hi), 1) ==
    (cursor(len, t, U32.add(p, 1), lo, hi), Some{Tar.DByte{digit(v), True{}}}) : Bytes.Cursor & Maybe<&2, Tar.DByte>},
  value: {U32.sub(digit(v), 48) == U32.mod(v, 10) : U32}) ->
  {scan(1n+n, len, t, p, lo, hi, D.quotient(v), count) == scan(n, len, t, U32.add(p, 1), lo, hi, v, U32.add(count, 1)) : Bytes.Cursor & Tar.Dec}:
  +q = D.quotient(v)
  +r = U32.mod(v, 10)
  +p1 = U32.add(p, 1)
  +c1 = U32.add(count, 1)
  -cur = cursor(len, t, p1, lo, hi)
  -next = Bytes.Cursor.read(~Tar.DByte, ~Tar.dec.byte, cur, 1)
  %Equal.sym(Bytes.Cursor & Maybe<&2, Tar.DByte>, Bytes.Cursor.read(~Tar.DByte, ~Tar.dec.byte, cursor(len, t, p, lo, hi), 1),
    (cur, Some{Tar.DByte{digit(v), True{}}}), read) :
    {Tar.dec.go(1n+n, _, q, count, True{}) == scan(n, len, t, p1, lo, hi, v, c1) : Bytes.Cursor & Tar.Dec}
  %Equal.sym(U32, U32.sub(digit(v), 48), r, value) :
    {Tar.dec.go(n, next, U32.add(U32.mul(q, 10), _), c1, Bool.and(True{}, fit(q, _, 429496729, 5))) ==
      scan(n, len, t, p1, lo, hi, v, c1) : Bytes.Cursor & Tar.Dec}
  %Equal.sym(Bool, fit(q, r, 429496729, 5), True{}, fit.written(v)) :
    {Tar.dec.go(n, next, U32.add(U32.mul(q, 10), r), c1, Bool.and(True{}, _)) == scan(n, len, t, p1, lo, hi, v, c1) : Bytes.Cursor & Tar.Dec}
  %Equal.sym(U32, U32.add(U32.mul(q, 10), r), v, Lemmas.u32_div_mul_add_mod(v, 10, {==})) :
    {Tar.dec.go(n, next, _, c1, True{}) == scan(n, len, t, p1, lo, hi, v, c1) : Bytes.Cursor & Tar.Dec}
  {==}

def scan.space(+n: Nat, +len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +v: U32, +count: U32,
  room: {Bytes.Cursor.fits(len, p, lo, hi, 1) == True{} : Bool}, space: {Packed.peek(t, p) == 32 : U32}) ->
  {scan(1n+n, len, t, p, lo, hi, v, count) ==
    (cursor(len, t, U32.add(p, 1), lo, hi), Tar.Dec{v, count, 32, False{}, True{}}) : Bytes.Cursor & Tar.Dec}:
  -cur = cursor(len, t, U32.add(p, 1), lo, hi)
  %Equal.sym(Bytes.Cursor & Maybe<&2, Tar.DByte>, Bytes.Cursor.read(~Tar.DByte, ~Tar.dec.byte, cursor(len, t, p, lo, hi), 1),
    (cur, Some{Tar.DByte{32, False{}}}), read.one(len, t, p, lo, hi, 32, False{}, room, space, {==})) :
    {Tar.dec.go(1n+n, _, v, count, True{}) == (cur, Tar.Dec{v, count, 32, False{}, True{}}) : Bytes.Cursor & Tar.Dec}
  {==}

def Readable(xs: List<&2, U32>, +len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32) -> Type:
  match xs:
    case Nil{}:
      Unit
    case x <> tail:
      {Packed.peek(t, p) == x : U32} & {Bytes.Cursor.fits(len, p, lo, hi, 1) == True{} : Bool}
        & Readable(tail, len, t, U32.add(p, 1), lo, hi)

def scan.next(+g: Nat, +len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +v: U32, +count: U32,
  +tail: List<&2, U32>, ready: Readable(digit(v) <> tail, len, t, p, lo, hi),
  mod: {Nat.add(Nat.mul(U32.to_nat(D.quotient(v)), 10n), U32.to_nat(U32.mod(v, 10))) == U32.to_nat(v) : Nat}
    & MNat.lt(U32.to_nat(U32.mod(v, 10)), 10n)) ->
  {scan(1n+g, len, t, p, lo, hi, D.quotient(v), count) == scan(g, len, t, U32.add(p, 1), lo, hi, v, U32.add(count, 1)) : Bytes.Cursor & Tar.Dec}
    & Readable(tail, len, t, U32.add(p, 1), lo, hi):
  (head, fit, rest) = ready
  (raw, lt) = mod
  +small = mod.small(v, lt)
  +r = U32.mod(v, 10)
  (scan.digit(g, len, t, p, lo, hi, v, count,
    read.one(len, t, p, lo, hi, digit(v), True{}, fit, head, ASCII.in_ascii(r, small)), ASCII.sub_ascii(r, small)), rest)

def scan.join(+g: Nat, +len: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32, +lo: U32, +hi: U32, +v: U32, +acc: U32, +count: U32, +dc: U32,
  +p: Nat, +tail: List<&2, U32>,
  before: {scan(Nat.add(p, 1n+g), len, t, i, lo, hi, acc, count) ==
    scan(1n+g, len, t, j, lo, hi, D.quotient(v), dc) : Bytes.Cursor & Tar.Dec},
  after: {scan(1n+g, len, t, j, lo, hi, D.quotient(v), dc) == scan(g, len, t, U32.add(j, 1), lo, hi, v, U32.add(dc, 1)) : Bytes.Cursor & Tar.Dec}
    & Readable(tail, len, t, U32.add(j, 1), lo, hi)) ->
  {scan(Nat.add(p, 1n+g), len, t, i, lo, hi, acc, count) == scan(g, len, t, U32.add(j, 1), lo, hi, v, U32.add(dc, 1)) : Bytes.Cursor & Tar.Dec}
    & Readable(tail, len, t, U32.add(j, 1), lo, hi):
  (one, rest) = after
  (Equal.trans(Bytes.Cursor & Tar.Dec, scan(Nat.add(p, 1n+g), len, t, i, lo, hi, acc, count),
    scan(1n+g, len, t, j, lo, hi, D.quotient(v), dc), scan(g, len, t, U32.add(j, 1), lo, hi, v, U32.add(dc, 1)), before, one), rest)

def scan.compose(+p: Nat, +g: Nat, +len: U32, +t: Tree.Tree<U32>, +i: U32, +lo: U32, +hi: U32, +v: U32, +count: U32,
  +tail: List<&2, U32>,
  ih: {scan(Nat.add(p, 1n+g), len, t, i, lo, hi, D.divide(p, D.quotient(v)), count) ==
    scan(1n+g, len, t, Packed.advance(p, i), lo, hi, D.quotient(v), Packed.advance(p, count)) : Bytes.Cursor & Tar.Dec}
    & Readable(digit(v) <> tail, len, t, Packed.advance(p, i), lo, hi)) ->
  {scan(Nat.add(1n+p, g), len, t, i, lo, hi, D.divide(1n+p, v), count) ==
    scan(g, len, t, Packed.advance(1n+p, i), lo, hi, v, Packed.advance(1n+p, count)) : Bytes.Cursor & Tar.Dec}
    & Readable(tail, len, t, Packed.advance(1n+p, i), lo, hi):
  (before, readable) = ih
  %Equal.sym(U32, Packed.advance(1n+p, i), U32.add(Packed.advance(p, i), 1), F.advance.next(p, i)) :
    ({scan(Nat.add(1n+p, g), len, t, i, lo, hi, D.divide(1n+p, v), count) ==
      scan(g, len, t, _, lo, hi, v, Packed.advance(1n+p, count)) : Bytes.Cursor & Tar.Dec}
      & Readable(tail, len, t, _, lo, hi))
  %Equal.sym(U32, Packed.advance(1n+p, count), U32.add(Packed.advance(p, count), 1), F.advance.next(p, count)) :
    ({scan(Nat.add(1n+p, g), len, t, i, lo, hi, D.divide(1n+p, v), count) ==
      scan(g, len, t, U32.add(Packed.advance(p, i), 1), lo, hi, v, _) : Bytes.Cursor & Tar.Dec}
      & Readable(tail, len, t, U32.add(Packed.advance(p, i), 1), lo, hi))
  %MNat.add_succ(p, g) :
    ({scan(_, len, t, i, lo, hi, D.divide(1n+p, v), count) ==
      scan(g, len, t, U32.add(Packed.advance(p, i), 1), lo, hi, v, U32.add(Packed.advance(p, count), 1)) : Bytes.Cursor & Tar.Dec}
      & Readable(tail, len, t, U32.add(Packed.advance(p, i), 1), lo, hi))
  scan.join(g, len, t, i, Packed.advance(p, i), lo, hi, v, D.divide(1n+p, v), count, Packed.advance(p, count), p, tail, before,
    scan.next(g, len, t, Packed.advance(p, i), lo, hi, v, Packed.advance(p, count), tail, readable, Lemmas.u32_divmod_nat(v, 10, {==})))

def scan.prefix(+f: Nat, +g: Nat, +len: U32, +t: Tree.Tree<U32>, +i: U32, +lo: U32, +hi: U32, +v: U32, +count: U32,
  +tail: List<&2, U32>, ready: Readable(digits(f, v, tail), len, t, i, lo, hi)) ->
  {scan(Nat.add(f, g), len, t, i, lo, hi, D.divide(f, v), count) ==
    scan(g, len, t, Packed.advance(f, i), lo, hi, v, Packed.advance(f, count)) : Bytes.Cursor & Tar.Dec}
    & Readable(tail, len, t, Packed.advance(f, i), lo, hi):
  match f:
    case 0n:
      ({==}, ready)
    case 1n+p:
      scan.compose(p, g, len, t, i, lo, hi, v, count, tail,
        scan.prefix(p, 1n+g, len, t, i, lo, hi, D.quotient(v), count, digit(v) <> tail, ready))

def scan.end(+g: Nat, +len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +v: U32, +count: U32,
  ready: Readable(32 <> Nil{}, len, t, p, lo, hi)) ->
  {scan(1n+g, len, t, p, lo, hi, v, count) ==
    (cursor(len, t, U32.add(p, 1), lo, hi), Tar.Dec{v, count, 32, False{}, True{}}) : Bytes.Cursor & Tar.Dec}:
  (head, room, tail) = ready
  scan.space(g, len, t, p, lo, hi, v, count, room, head)

def scan.delimited(+f: Nat, +g: Nat, +len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +v: U32, +count: U32,
  proof: {scan(Nat.add(f, 1n+g), len, t, p, lo, hi, D.divide(f, v), 0) ==
    scan(1n+g, len, t, Packed.advance(f, p), lo, hi, v, Packed.advance(f, 0)) : Bytes.Cursor & Tar.Dec}
    & Readable(32 <> Nil{}, len, t, Packed.advance(f, p), lo, hi),
  zero: {D.divide(f, v) == 0 : U32}, counted: {Packed.advance(f, 0) == count : U32}) ->
  {scan(Nat.add(f, 1n+g), len, t, p, lo, hi, 0, 0) ==
    (cursor(len, t, U32.add(Packed.advance(f, p), 1), lo, hi), Tar.Dec{v, count, 32, False{}, True{}}) : Bytes.Cursor & Tar.Dec}:
  (run, space) = proof
  +p1 = Packed.advance(f, p)
  +k = Packed.advance(f, 0)
  %zero :
    {scan(Nat.add(f, 1n+g), len, t, p, lo, hi, _, 0) ==
      (cursor(len, t, U32.add(p1, 1), lo, hi), Tar.Dec{v, count, 32, False{}, True{}}) : Bytes.Cursor & Tar.Dec}
  %counted :
    {scan(Nat.add(f, 1n+g), len, t, p, lo, hi, D.divide(f, v), 0) ==
      (cursor(len, t, U32.add(p1, 1), lo, hi), Tar.Dec{v, _, 32, False{}, True{}}) : Bytes.Cursor & Tar.Dec}
  Equal.trans(Bytes.Cursor & Tar.Dec, scan(Nat.add(f, 1n+g), len, t, p, lo, hi, D.divide(f, v), 0),
    scan(1n+g, len, t, p1, lo, hi, v, k), (cursor(len, t, U32.add(p1, 1), lo, hi), Tar.Dec{v, k, 32, False{}, True{}}),
    run, scan.end(g, len, t, p1, lo, hi, v, k, space))

def scan.written(+g: Nat, +len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +v: U32,
  ready: Readable(digits(U32.to_nat(Tar.digits(v)), v, 32 <> Nil{}), len, t, p, lo, hi)) ->
  {scan(Nat.add(U32.to_nat(Tar.digits(v)), 1n+g), len, t, p, lo, hi, 0, 0) ==
    (cursor(len, t, U32.add(Packed.advance(U32.to_nat(Tar.digits(v)), p), 1), lo, hi), Tar.Dec{v, Tar.digits(v), 32, False{}, True{}}) : Bytes.Cursor & Tar.Dec}:
  +count = Tar.digits(v)
  +f = U32.to_nat(count)
  scan.delimited(f, g, len, t, p, lo, hi, v, count, scan.prefix(f, 1n+g, len, t, p, lo, hi, v, 0, 32 <> Nil{}, ready),
    digits.valid(v), Packed.advance_value(count, Lemmas.pow2(32n), Lemmas.u32_to_nat_lt(count), MNat.le_refl(Lemmas.pow2(32n))))

def le.word(+a: U32, +b: U32, h: MNat.le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)), True{}, Lemmas.u32_is_le_nat(a, b), h)

def one.remaining(+p: U32, +hi: U32, +h: MNat.le(1n+U32.to_nat(p), U32.to_nat(hi))) ->
  {Bytes.fits(hi, p, 1) == True{} : Bool}:
  +pn = U32.to_nat(p)
  +hn = U32.to_nat(hi)
  +one = MNat.le_trans(1n, 1n+pn, hn, MNat.le_add_right(1n, pn), h)
  +z = Nat.sub(hn, 1n)
  +e = Lemmas.u32_sub_nat(hi, 1, one)
  +le : MNat.le(pn, U32.to_nat(U32.sub(hi, 1))) =
    (%Equal.sym(Nat, U32.to_nat(U32.sub(hi, 1)), z, e) : MNat.le(pn, _);
     %MNat.add_sub_cancel_left(1n, pn) : MNat.le(_, z);
     MNat.sub_le_sub_right(1n+pn, hn, h, 1n))
  %Equal.sym(Bool, U32.is_le(1, hi), True{}, le.word(1, hi, one)) :
    {Bool.and(_, U32.is_le(p, U32.sub(hi, 1))) == True{} : Bool}
  le.word(p, U32.sub(hi, 1), le)

def cursor.one(+len: U32, +p: U32, +lo: U32, +hi: U32,
  start: MNat.le(U32.to_nat(lo), U32.to_nat(p)), end: {U32.is_le(hi, len) == True{} : Bool},
  at: MNat.le(1n+U32.to_nat(p), U32.to_nat(hi))) -> {Bytes.Cursor.fits(len, p, lo, hi, 1) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(lo, p), True{}, le.word(lo, p, start)) :
    {Bool.and(Bool.and(_, U32.is_le(hi, len)), Bytes.fits(hi, p, 1)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_le(hi, len), True{}, end) : {Bool.and(_, Bytes.fits(hi, p, 1)) == True{} : Bool}
  one.remaining(p, hi, at)

def readable.next(+p: U32, +lo: U32, +hi: U32, +tail: List<&2, U32>,
  e: {U32.to_nat(U32.add(p, 1)) == 1n+U32.to_nat(p) : Nat},
  start: MNat.le(U32.to_nat(lo), U32.to_nat(p)),
  end: MNat.le(1n+Nat.add(H.span.len(tail), U32.to_nat(p)), U32.to_nat(hi))) ->
  MNat.le(U32.to_nat(lo), U32.to_nat(U32.add(p, 1))) &
  MNat.le(Nat.add(H.span.len(tail), U32.to_nat(U32.add(p, 1))), U32.to_nat(hi)):
  +a = U32.to_nat(p)
  +n = H.span.len(tail)
  %Equal.sym(Nat, U32.to_nat(U32.add(p, 1)), 1n+a, e) :
    (MNat.le(U32.to_nat(lo), _) & MNat.le(Nat.add(n, _), U32.to_nat(hi)))
  (MNat.le_trans(U32.to_nat(lo), a, 1n+a, start, MNat.le_of_lt(a, 1n+a, MNat.lt_succ_self(a))),
   (%Equal.sym(Nat, Nat.add(n, 1n+a), 1n+Nat.add(n, a), MNat.add_succ(n, a)) : MNat.le(_, U32.to_nat(hi)); end))

def readable.more(+len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +tail: List<&2, U32>,
  facts: MNat.le(U32.to_nat(lo), U32.to_nat(p)) & MNat.le(Nat.add(H.span.len(tail), U32.to_nat(p)), U32.to_nat(hi)),
  go: MNat.le(U32.to_nat(lo), U32.to_nat(p)) -> MNat.le(Nat.add(H.span.len(tail), U32.to_nat(p)), U32.to_nat(hi)) ->
    Readable(tail, len, t, p, lo, hi)) -> Readable(tail, len, t, p, lo, hi):
  (start, room) = facts
  go(start, room)

def readable.span(+xs: List<&2, U32>, +len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32,
  +start: MNat.le(U32.to_nat(lo), U32.to_nat(p)), +end: {U32.is_le(hi, len) == True{} : Bool},
  +room: MNat.le(Nat.add(H.span.len(xs), U32.to_nat(p)), U32.to_nat(hi)), span: H.ReadSpan(xs, t, p)) ->
  Readable(xs, len, t, p, lo, hi):
  match xs span:
    case Nil{} _:
      Unit{}
    case x <> +tail Tuple{head, rest}:
      +a = U32.to_nat(p)
      +b = U32.to_nat(hi)
      +n = H.span.len(tail)
      +at = MNat.le_trans(1n+a, 1n+Nat.add(n, a), b, MNat.succ_le_succ(a, Nat.add(n, a), MNat.le_add_left(a, n)), room)
      +e = Packed.add_one_nat(p, MNat.lt_of_le_of_lt(1n+a, b, Lemmas.pow2(32n), at, Lemmas.u32_to_nat_lt(hi)))
      (head, cursor.one(len, p, lo, hi, start, end, at),
        readable.more(len, t, U32.add(p, 1), lo, hi, tail, readable.next(p, lo, hi, tail, e, start, room),
          low => bound => readable.span(tail, len, t, U32.add(p, 1), lo, hi, low, end, bound, rest)))

def digits.length(+f: Nat, +v: U32, +tail: List<&2, U32>) ->
  {H.span.len(digits(f, v, tail)) == Nat.add(f, H.span.len(tail)) : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      +n = H.span.len(tail)
      Equal.trans(Nat, H.span.len(digits(p, D.quotient(v), digit(v) <> tail)), Nat.add(p, 1n+n), 1n+Nat.add(p, n),
        digits.length(p, D.quotient(v), digit(v) <> tail), MNat.add_succ(p, n))

def scan.after.put(+g: Nat, +d: Nat, +limit: Nat, +len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +v: U32,
  sh: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n),
  hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), hu: MNat.le(limit, Lemmas.pow2(32n)),
  end: MNat.lt(1n+Nat.add(U32.to_nat(Tar.digits(v)), U32.to_nat(p)), limit),
  room: MNat.le(Nat.add(Nat.add(U32.to_nat(Tar.digits(v)), 1n), U32.to_nat(p)), U32.to_nat(hi)),
  low: MNat.le(U32.to_nat(lo), U32.to_nat(p)), high: {U32.is_le(hi, len) == True{} : Bool},
  space: H.ReadSpan(32 <> Nil{}, t, Packed.advance(U32.to_nat(Tar.digits(v)), p))) ->
  {scan(Nat.add(U32.to_nat(Tar.digits(v)), 1n+g), len, put(U32.to_nat(Tar.digits(v)), t, U32.sub(Packed.advance(U32.to_nat(Tar.digits(v)), p), 1), v), p, lo, hi, 0, 0) ==
    (cursor(len, put(U32.to_nat(Tar.digits(v)), t, U32.sub(Packed.advance(U32.to_nat(Tar.digits(v)), p), 1), v),
      U32.add(Packed.advance(U32.to_nat(Tar.digits(v)), p), 1), lo, hi), Tar.Dec{v, Tar.digits(v), 32, False{}, True{}}) : Bytes.Cursor & Tar.Dec}:
  +f = U32.to_nat(Tar.digits(v))
  +tree = put(f, t, U32.sub(Packed.advance(f, p), 1), v)
  +tail : List<&2, U32> = 32 <> Nil{}
  +ds = digits(f, v, tail)
  +fits : MNat.le(Nat.add(H.span.len(ds), U32.to_nat(p)), U32.to_nat(hi)) =
    (%Equal.sym(Nat, H.span.len(ds), Nat.add(f, 1n), digits.length(f, v, tail)) : MNat.le(Nat.add(_, U32.to_nat(p)), U32.to_nat(hi)); room)
  scan.written(g, len, tree, p, lo, hi, v, readable.span(ds, len, tree, p, lo, hi, low, high, fits,
    put.span(f, tail, t, p, v, d, limit, Bound.shape_copy(d, Packed.as_bits(t), sh), hd, hl, hu, end, space)))

def scan.actual(+f: Nat, +len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32,
  fuel: {U32.to_nat(U32.sub(hi, U32.min(p, hi))) == f : Nat}) ->
  {Tar.dec(cursor(len, t, p, lo, hi)) == scan(f, len, t, p, lo, hi, 0, 0) : Bytes.Cursor & Tar.Dec}:
  %Equal.sym(Nat, U32.to_nat(U32.sub(hi, U32.min(p, hi))), f, fuel) :
    {scan(_, len, t, p, lo, hi, 0, 0) == scan(f, len, t, p, lo, hi, 0, 0) : Bytes.Cursor & Tar.Dec}
  {==}

def dec.output(+f: Nat, +len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +next: U32, +v: U32, +count: U32,
  -a: Array<U32>, built: {a == Tree.reify(U32, t) : Array<U32>},
  fuel: {U32.to_nat(U32.sub(hi, U32.min(p, hi))) == f : Nat},
  scanned: {scan(f, len, t, p, lo, hi, 0, 0) ==
    (cursor(len, t, next, lo, hi), Tar.Dec{v, count, 32, False{}, True{}}) : Bytes.Cursor & Tar.Dec}) ->
  {Tar.dec(Bytes.Cursor{Bytes.Bytes{len, a}, p, lo, hi}) ==
    (Bytes.Cursor{Bytes.Bytes{len, a}, next, lo, hi}, Tar.Dec{v, count, 32, False{}, True{}}) : Bytes.Cursor & Tar.Dec}:
  %Equal.sym(Array<U32>, a, Tree.reify(U32, t), built) :
    {Tar.dec(Bytes.Cursor{Bytes.Bytes{len, _}, p, lo, hi}) ==
      (Bytes.Cursor{Bytes.Bytes{len, _}, next, lo, hi}, Tar.Dec{v, count, 32, False{}, True{}}) : Bytes.Cursor & Tar.Dec}
  Equal.trans(Bytes.Cursor & Tar.Dec, Tar.dec(cursor(len, t, p, lo, hi)), scan(f, len, t, p, lo, hi, 0, 0),
    (cursor(len, t, next, lo, hi), Tar.Dec{v, count, 32, False{}, True{}}), scan.actual(f, len, t, p, lo, hi, fuel), scanned)

def dec.put.read(+g: Nat, +d: Nat, +limit: Nat, +len: U32, +t: Tree.Tree<U32>, +p: U32, +lo: U32, +hi: U32, +v: U32,
  sh: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n),
  hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), hu: MNat.le(limit, Lemmas.pow2(32n)),
  end: MNat.lt(1n+Nat.add(U32.to_nat(Tar.digits(v)), U32.to_nat(p)), limit),
  room: MNat.le(Nat.add(Nat.add(U32.to_nat(Tar.digits(v)), 1n), U32.to_nat(p)), U32.to_nat(hi)),
  low: MNat.le(U32.to_nat(lo), U32.to_nat(p)), high: {U32.is_le(hi, len) == True{} : Bool},
  space: H.ReadSpan(32 <> Nil{}, t, Packed.advance(U32.to_nat(Tar.digits(v)), p)),
  fuel: {U32.to_nat(U32.sub(hi, U32.min(p, hi))) == Nat.add(U32.to_nat(Tar.digits(v)), 1n+g) : Nat}) ->
  {Tar.dec(Bytes.Cursor{Bytes.Bytes{len, Tar.dec.put(U32.to_nat(Tar.digits(v)), Tree.reify(U32, t), U32.sub(Packed.advance(U32.to_nat(Tar.digits(v)), p), 1), v)}, p, lo, hi}) ==
    (Bytes.Cursor{Bytes.Bytes{len, Tar.dec.put(U32.to_nat(Tar.digits(v)), Tree.reify(U32, t), U32.sub(Packed.advance(U32.to_nat(Tar.digits(v)), p), 1), v)},
      U32.add(Packed.advance(U32.to_nat(Tar.digits(v)), p), 1), lo, hi}, Tar.Dec{v, Tar.digits(v), 32, False{}, True{}}) : Bytes.Cursor & Tar.Dec}:
  +w = U32.to_nat(Tar.digits(v))
  +k = Packed.advance(w, p)
  +end_digit = U32.sub(k, 1)
  dec.output(Nat.add(w, 1n+g), len, put(w, t, end_digit, v), p, lo, hi, U32.add(k, 1), v, Tar.digits(v),
    Tar.dec.put(w, Tree.reify(U32, t), end_digit, v), put.actual(w, t, end_digit, v), fuel,
    scan.after.put(g, d, limit, len, t, p, lo, hi, v, sh, hd, hl, hu, end, room, low, high, space))
