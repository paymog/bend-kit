import Base
import ./regex.bend as R
import ./byte-literal-proof.bend as Literal
import ./utf8-cursor-proof.bend as Read
import ../lemmas/array.bend as T
import ./byte-boundary-reads-proof.bend as Tags
import ../encoding/utf8-arithmetic-proof.bend as A
import ../encoding/utf8-spec.bend as S
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./utf8-input-proof.bend as Input
import ./utf8-aligned-proof.bend as Align
import ./byte-position-proof.bend as Pos
import ../encoding/encoding.bend as E
import ../encoding/utf8-roundtrip-proof.bend as Round
import ../bytes/bytes.bend as Local
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# Four possible places within an encoded scalar. Later bytes are irrelevant.
type Back is Data:
  AtLead{}
  OneBack{}
  TwoBack{}
  ThreeBack{}

def Expect(d: Back, +k: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +lead: U32) -> Type:
  match d:
    case AtLead{}:
      {R.cont(b0) == False{} : Bool} & {k == lead : U32}
    case OneBack{}:
      {R.cont(b0) == True{} : Bool} & {U32.is_eq(k, 0) == False{} : Bool} &
      {R.cont(b1) == False{} : Bool} & {(k - 1 : U32) == lead : U32}
    case TwoBack{}:
      {R.cont(b0) == True{} : Bool} & {U32.is_eq(k, 0) == False{} : Bool} &
      {R.cont(b1) == True{} : Bool} & {U32.is_eq(k, 1) == False{} : Bool} &
      {R.cont(b2) == False{} : Bool} & {(k - 2 : U32) == lead : U32}
    case ThreeBack{}:
      {R.cont(b0) == True{} : Bool} & {U32.is_eq(k, 0) == False{} : Bool} &
      {R.cont(b1) == True{} : Bool} & {U32.is_eq(k, 1) == False{} : Bool} &
      {R.cont(b2) == True{} : Bool} & {U32.is_eq(k, 2) == False{} : Bool} &
      {R.cont(b3) == False{} : Bool} & {(k - 3 : U32) == lead : U32}

def choose(+k: U32, c0: Bool, z: Bool, c1: Bool, o: Bool, c2: Bool, t: Bool, c3: Bool) -> U32:
  Bool.pick(U32, Bool.not(c0), k, Bool.pick(U32, z, 0,
    Bool.pick(U32, Bool.not(c1), (k - 1 : U32), Bool.pick(U32, o, 0,
      Bool.pick(U32, Bool.not(c2), (k - 2 : U32), Bool.pick(U32, t, 0,
        Bool.pick(U32, Bool.not(c3), (k - 3 : U32), k)))))))

def pick(d: Back, +k: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +lead: U32,
    valid: Expect(d, k, b0, b1, b2, b3, lead)) -> {R.bk.pick(k, b0, b1, b2, b3) == lead : U32}:
  match d:
    case AtLead{}:
      (c0, same) = valid
      %Equal.sym(Bool, R.cont(b0), False{}, c0) : {choose(k, _, U32.is_eq(k, 0), R.cont(b1), U32.is_eq(k, 1), R.cont(b2), U32.is_eq(k, 2), R.cont(b3)) == lead : U32}
      same
    case OneBack{}:
      (c0, (z, (c1, same))) = valid
      %Equal.sym(Bool, R.cont(b0), True{}, c0) : {choose(k, _, U32.is_eq(k, 0), R.cont(b1), U32.is_eq(k, 1), R.cont(b2), U32.is_eq(k, 2), R.cont(b3)) == lead : U32}
      %Equal.sym(Bool, U32.is_eq(k, 0), False{}, z) : {choose(k, True{}, _, R.cont(b1), U32.is_eq(k, 1), R.cont(b2), U32.is_eq(k, 2), R.cont(b3)) == lead : U32}
      %Equal.sym(Bool, R.cont(b1), False{}, c1) : {choose(k, True{}, False{}, _, U32.is_eq(k, 1), R.cont(b2), U32.is_eq(k, 2), R.cont(b3)) == lead : U32}
      same
    case TwoBack{}:
      (c0, (z, (c1, (o, (c2, same))))) = valid
      %Equal.sym(Bool, R.cont(b0), True{}, c0) : {choose(k, _, U32.is_eq(k, 0), R.cont(b1), U32.is_eq(k, 1), R.cont(b2), U32.is_eq(k, 2), R.cont(b3)) == lead : U32}
      %Equal.sym(Bool, U32.is_eq(k, 0), False{}, z) : {choose(k, True{}, _, R.cont(b1), U32.is_eq(k, 1), R.cont(b2), U32.is_eq(k, 2), R.cont(b3)) == lead : U32}
      %Equal.sym(Bool, R.cont(b1), True{}, c1) : {choose(k, True{}, False{}, _, U32.is_eq(k, 1), R.cont(b2), U32.is_eq(k, 2), R.cont(b3)) == lead : U32}
      %Equal.sym(Bool, U32.is_eq(k, 1), False{}, o) : {choose(k, True{}, False{}, True{}, _, R.cont(b2), U32.is_eq(k, 2), R.cont(b3)) == lead : U32}
      %Equal.sym(Bool, R.cont(b2), False{}, c2) : {choose(k, True{}, False{}, True{}, False{}, _, U32.is_eq(k, 2), R.cont(b3)) == lead : U32}
      same
    case ThreeBack{}:
      (c0, (z, (c1, (o, (c2, (t, (c3, same))))))) = valid
      %Equal.sym(Bool, R.cont(b0), True{}, c0) : {choose(k, _, U32.is_eq(k, 0), R.cont(b1), U32.is_eq(k, 1), R.cont(b2), U32.is_eq(k, 2), R.cont(b3)) == lead : U32}
      %Equal.sym(Bool, U32.is_eq(k, 0), False{}, z) : {choose(k, True{}, _, R.cont(b1), U32.is_eq(k, 1), R.cont(b2), U32.is_eq(k, 2), R.cont(b3)) == lead : U32}
      %Equal.sym(Bool, R.cont(b1), True{}, c1) : {choose(k, True{}, False{}, _, U32.is_eq(k, 1), R.cont(b2), U32.is_eq(k, 2), R.cont(b3)) == lead : U32}
      %Equal.sym(Bool, U32.is_eq(k, 1), False{}, o) : {choose(k, True{}, False{}, True{}, _, R.cont(b2), U32.is_eq(k, 2), R.cont(b3)) == lead : U32}
      %Equal.sym(Bool, R.cont(b2), True{}, c2) : {choose(k, True{}, False{}, True{}, False{}, _, U32.is_eq(k, 2), R.cont(b3)) == lead : U32}
      %Equal.sym(Bool, U32.is_eq(k, 2), False{}, t) : {choose(k, True{}, False{}, True{}, False{}, True{}, _, R.cont(b3)) == lead : U32}
      %Equal.sym(Bool, R.cont(b3), False{}, c3) : {choose(k, True{}, False{}, True{}, False{}, True{}, False{}, _) == lead : U32}
      same

def read(+d: Back, +t: T.Tree<U32>, +len: U32, +k: U32, +lead: U32,
    h: Expect(d, k, Read.read(t, len, k), Read.read(t, len, (k - 1 : U32)), Read.read(t, len, (k - 2 : U32)), Read.read(t, len, (k - 3 : U32)), lead)) ->
    {Literal.boundary(t, len, k) == lead : U32}:
  pick(d, k, Read.read(t, len, k), Read.read(t, len, (k - 1 : U32)), Read.read(t, len, (k - 2 : U32)), Read.read(t, len, (k - 3 : U32)), lead, h)

def WordAt(+base: U32, +off: U32, +j: U32) -> Data:
  {U32.to_nat(j) == Nat.add(U32.to_nat(off), U32.to_nat(base)) : Nat}

def addr(+base: U32, +off: U32, +len: U32, +size: Nat,
    total: {U32.to_nat(len) == Nat.add(U32.to_nat(base), size) : Nat}, within: N.lt(U32.to_nat(off), size)) ->
    WordAt(base, off, (base + off : U32)):
  +x = U32.to_nat(base)
  +j = U32.to_nat(off)
  +sum = Nat.add(x, j)
  +hi : N.lt(sum, U32.to_nat(len)) = (
    %Equal.sym(Nat, U32.to_nat(len), Nat.add(x, size), total) : N.lt(sum, _)
    N.add_lt_add_left(j, size, x, within))
  +fit = N.lt_trans(sum, U32.to_nat(len), L.pow2(32n), hi, L.u32_to_nat_lt(len))
  Equal.trans(Nat, U32.to_nat((base + off : U32)), sum, Nat.add(j, x),
    L.u32_add_nat(base, off, fit), N.add_comm(x, j))

def before(+base: U32, +off: U32, +k: U32, p: WordAt(base, off, k)) -> N.le(U32.to_nat(off), U32.to_nat(k)):
  %Equal.sym(Nat, U32.to_nat(k), Nat.add(U32.to_nat(off), U32.to_nat(base)), p) : N.le(U32.to_nat(off), _)
  N.le_add_right(U32.to_nat(off), U32.to_nat(base))

def earlier(+base: U32, +off: U32, +k: U32, +n: U32, ps: WordAt(base, off, k),
    ordered: N.lt(U32.to_nat(n), U32.to_nat(off))) -> {U32.is_eq(k, n) == False{} : Bool}:
  A.ne.gt(k, n, A.u32.lt(n, k, N.lt_of_lt_of_le(U32.to_nat(n), U32.to_nat(off), U32.to_nat(k), ordered, before(base, off, k, ps))))

def delta(+k: U32, +j: U32, +v: U32, +sum: {U32.to_nat(k) == Nat.add(U32.to_nat(j), U32.to_nat(v)) : Nat}) ->
    {(k - j : U32) == v : U32}:
  +x = U32.to_nat(k)
  +y = U32.to_nat(j)
  +z = U32.to_nat(v)
  +le : N.le(y, x) = (%Equal.sym(Nat, x, Nat.add(y, z), sum) : N.le(y, _); N.le_add_right(y, z))
  L.u32_to_nat_inj((k - j : U32), v,
    (%Equal.sym(Nat, U32.to_nat((k - j : U32)), Nat.sub(x, y), L.u32_sub_nat(k, j, le)) : {_ == z : Nat}
     %Equal.sym(Nat, x, Nat.add(y, z), sum) : {Nat.sub(_, y) == z : Nat}
     N.add_sub_cancel_left(y, z)))

def back(+base: U32, +off: U32, +keep: U32, +sub: U32, +k: U32, +v: U32,
    p: WordAt(base, off, k), dst: WordAt(base, keep, v),
    d: {U32.to_nat(off) == Nat.add(U32.to_nat(sub), U32.to_nat(keep)) : Nat}) -> {(k - sub : U32) == v : U32}:
  +x = U32.to_nat(base)
  +a = U32.to_nat(off)
  +b = U32.to_nat(keep)
  +c = U32.to_nat(sub)
  delta(k, sub, v,
    (%Equal.sym(Nat, U32.to_nat(k), Nat.add(a, x), p) : {_ == Nat.add(c, U32.to_nat(v)) : Nat}
     %Equal.sym(Nat, U32.to_nat(v), Nat.add(b, x), dst) : {Nat.add(a, x) == Nat.add(c, _) : Nat}
     %Equal.sym(Nat, a, Nat.add(c, b), d) : {Nat.add(_, x) == Nat.add(c, Nat.add(b, x)) : Nat}
     N.add_assoc(c, b, x)))

def origin(+i: U32) -> WordAt(i, 0, i):
  {==}

def transport(+t: T.Tree<U32>, +len: U32, +x: U32, +y: U32, +tag: Bool,
    eq: {x == y : U32}, h: Tags.ByteTag(t, len, y, tag)) -> Tags.ByteTag(t, len, x, tag):
  %Equal.sym(U32, x, y, eq) : Tags.ByteTag(t, len, _, tag)
  h

def here(+t: T.Tree<U32>, +len: U32, +i: U32, head: Tags.ByteTag(t, len, i, False{})) ->
    {Literal.boundary(t, len, i) == i : U32}:
  read(AtLead{}, t, len, i, i, (head, {==}))

def one(+t: T.Tree<U32>, +len: U32, +i: U32, head: Tags.ByteTag(t, len, i, False{}),
    cont: Tags.ByteTag(t, len, (i + 1 : U32), True{}),
    +p: WordAt(i, 1, (i + 1 : U32))) -> {Literal.boundary(t, len, (i + 1 : U32)) == i : U32}:
  +k = (i + 1 : U32)
  +end = back(i, 1, 0, 1, k, i, p, origin(i), {==})
  read(OneBack{}, t, len, k, i, (cont, (earlier(i, 1, k, 0, p, {==}),
    (transport(t, len, (k - 1 : U32), i, False{}, end, head), end))))

def two(+t: T.Tree<U32>, +len: U32, +i: U32, head: Tags.ByteTag(t, len, i, False{}),
    c1: Tags.ByteTag(t, len, (i + 1 : U32), True{}), c2: Tags.ByteTag(t, len, (i + 2 : U32), True{}),
    p1: WordAt(i, 1, (i + 1 : U32)), +p2: WordAt(i, 2, (i + 2 : U32))) ->
    {Literal.boundary(t, len, (i + 2 : U32)) == i : U32}:
  +k = (i + 2 : U32)
  +at1 = (i + 1 : U32)
  +mid = back(i, 2, 1, 1, k, at1, p2, p1, {==})
  +end = back(i, 2, 0, 2, k, i, p2, origin(i), {==})
  read(TwoBack{}, t, len, k, i, (c2, (earlier(i, 2, k, 0, p2, {==}),
    (transport(t, len, (k - 1 : U32), at1, True{}, mid, c1), (earlier(i, 2, k, 1, p2, {==}),
      (transport(t, len, (k - 2 : U32), i, False{}, end, head), end))))))

def three(+t: T.Tree<U32>, +len: U32, +i: U32, head: Tags.ByteTag(t, len, i, False{}),
    c1: Tags.ByteTag(t, len, (i + 1 : U32), True{}), c2: Tags.ByteTag(t, len, (i + 2 : U32), True{}),
    c3: Tags.ByteTag(t, len, (i + 3 : U32), True{}), p1: WordAt(i, 1, (i + 1 : U32)),
    p2: WordAt(i, 2, (i + 2 : U32)), +p3: WordAt(i, 3, (i + 3 : U32))) ->
    {Literal.boundary(t, len, (i + 3 : U32)) == i : U32}:
  +k = (i + 3 : U32)
  +at1 = (i + 1 : U32)
  +at2 = (i + 2 : U32)
  +mid2 = back(i, 3, 2, 1, k, at2, p3, p2, {==})
  +mid1 = back(i, 3, 1, 2, k, at1, p3, p1, {==})
  +end = back(i, 3, 0, 3, k, i, p3, origin(i), {==})
  read(ThreeBack{}, t, len, k, i, (c3, (earlier(i, 3, k, 0, p3, {==}),
    (transport(t, len, (k - 1 : U32), at2, True{}, mid2, c2), (earlier(i, 3, k, 1, p3, {==}),
      (transport(t, len, (k - 2 : U32), at1, True{}, mid1, c1), (earlier(i, 3, k, 2, p3, {==}),
        (transport(t, len, (k - 3 : U32), i, False{}, end, head), end))))))))

def off(d: Back) -> U32:
  match d:
    case AtLead{}:
      0
    case OneBack{}:
      1
    case TwoBack{}:
      2
    case ThreeBack{}:
      3

def raw(d: Back, +i: U32) -> U32:
  match d:
    case AtLead{}:
      i
    case OneBack{}:
      (i + 1 : U32)
    case TwoBack{}:
      (i + 2 : U32)
    case ThreeBack{}:
      (i + 3 : U32)

def required(+p: Bool, +t: T.Tree<U32>, +len: U32, +i: U32, yes: {p == True{} : Bool},
    h: Tags.When(p, t, len, i)) -> Tags.ByteTag(t, len, i, True{}):
  cast : @x:Tags.When(p, t, len, i) -> Tags.ByteTag(t, len, i, True{}) = (
    %Equal.sym(Bool, p, True{}, yes) : @x:Tags.When(_, t, len, i) -> Tags.ByteTag(t, len, i, True{})
    x => x)
  cast(h)

def address(+i: U32, +off: U32, +len: U32, +w: U32, +size: Nat,
    total: {U32.to_nat(len) == Nat.add(U32.to_nat(i), size) : Nat},
    width: N.le(U32.to_nat(w), size), lt: {U32.is_lt(off, w) == True{} : Bool}) ->
    WordAt(i, off, (i + off : U32)):
  addr(i, off, len, size, total, N.lt_of_lt_of_le(U32.to_nat(off), U32.to_nat(w), size, A.lt.nat(off, w, lt), width))

def local(d: Back, +t: T.Tree<U32>, +len: U32, +i: U32, +w: U32, +size: Nat,
    +total: {U32.to_nat(len) == Nat.add(U32.to_nat(i), size) : Nat}, +width: N.le(U32.to_nat(w), size),
    +lt: {U32.is_lt(off(d), w) == True{} : Bool}, tags: Tags.Tags(w, t, len, i)) ->
    {Literal.boundary(t, len, raw(d, i)) == i : U32}:
  match d:
    case AtLead{}:
      (head, _) = tags
      here(t, len, i, head)
    case OneBack{}:
      (head, (c1, _)) = tags
      one(t, len, i, head, required(U32.is_lt(1, w), t, len, (i + 1 : U32), lt, c1), address(i, 1, len, w, size, total, width, lt))
    case TwoBack{}:
      (head, (c1, (c2, _))) = tags
      +l1 = A.le.over(1, 2, w, {==}, A.lt.le(2, w, lt))
      two(t, len, i, head, required(U32.is_lt(1, w), t, len, (i + 1 : U32), l1, c1),
        required(U32.is_lt(2, w), t, len, (i + 2 : U32), lt, c2),
        address(i, 1, len, w, size, total, width, l1), address(i, 2, len, w, size, total, width, lt))
    case ThreeBack{}:
      (head, (c1, (c2, c3))) = tags
      +h = A.lt.le(3, w, lt)
      +l1 = A.le.over(1, 3, w, {==}, h)
      +l2 = A.le.over(2, 3, w, {==}, h)
      three(t, len, i, head, required(U32.is_lt(1, w), t, len, (i + 1 : U32), l1, c1),
        required(U32.is_lt(2, w), t, len, (i + 2 : U32), l2, c2),
        required(U32.is_lt(3, w), t, len, (i + 3 : U32), lt, c3),
        address(i, 1, len, w, size, total, width, l1), address(i, 2, len, w, size, total, width, l2), address(i, 3, len, w, size, total, width, lt))

def room(+c: U32, +rest: String, +i: U32, +len: U32,
    total: {U32.to_nat(len) == Nat.add(U32.to_nat(i), String.length(S.encode(SCon{Chr{c}, rest}))) : Nat}) ->
    N.le(U32.to_nat(R.u8w(c)), String.length(S.encode(SCon{Chr{c}, rest}))):
  +one = String.length(S.encode(SCon{Chr{c}, SNil{}}))
  +n = String.length(S.encode(SCon{Chr{c}, rest}))
  +tail = String.length(S.encode(rest))
  +same = Equal.trans(Nat, n, String.length(S.encode(SCon{Chr{c}, SNil{}}) ++ S.encode(rest)), Nat.add(one, tail),
    Equal.cong(String, Nat, String.length, S.encode(SCon{Chr{c}, rest}), S.encode(SCon{Chr{c}, SNil{}}) ++ S.encode(rest),
      Input.encode.append(SCon{Chr{c}, SNil{}}, rest)),
    Packed.length_append(S.encode(SCon{Chr{c}, SNil{}}), S.encode(rest)))
  +within : N.le(one, n) = (%Equal.sym(Nat, n, Nat.add(one, tail), same) : N.le(one, _); N.le_add_right(one, tail))
  +fits : N.le(n, U32.to_nat(len)) = (
    %Equal.sym(Nat, U32.to_nat(len), Nat.add(U32.to_nat(i), n), total) : N.le(n, _)
    N.le_add_left(n, U32.to_nat(i)))
  +short = N.le_trans(one, n, U32.to_nat(len), within, fits)
  +bound = N.lt_of_le_of_lt(one, U32.to_nat(len), L.pow2(32n), short, L.u32_to_nat_lt(len))
  %Equal.sym(Nat, U32.to_nat(R.u8w(c)), one, Input.width.nat(c, L.pow2(32n), N.le_refl(L.pow2(32n)), bound)) : N.le(_, n)
  within

def scalar(+d: Back, +t: T.Tree<U32>, +len: U32, +i: U32, +c: U32, +rest: String,
    valid: S.scalar(c), +total: {U32.to_nat(len) == Nat.add(U32.to_nat(i), String.length(S.encode(SCon{Chr{c}, rest}))) : Nat},
    got: Packed.Reads(S.encode(SCon{Chr{c}, rest}), t, i), lt: {U32.is_lt(off(d), R.u8w(c)) == True{} : Bool}) ->
    {Literal.boundary(t, len, raw(d, i)) == i : U32}:
  local(d, t, len, i, R.u8w(c), String.length(S.encode(SCon{Chr{c}, rest})), total, room(c, rest, i, len, total), lt,
    Tags.scalar(t, len, i, c, S.encode(rest), valid, total, got))

def round.at(+d: Back, +t: T.Tree<U32>, +len: U32, +i: U32,
    hit: {Literal.boundary(t, len, raw(d, i)) == i : U32}) ->
    {R.need.fromb.k(Some{raw(d, i)}, T.reify(U32, t), len) == (Bytes.Bytes{len, T.reify(U32, t)}, Some{i}) : Bytes.Bytes & Maybe<&2, U32>}:
  +k = raw(d, i)
  -buf : Bytes.Bytes = Bytes.Bytes{len, T.reify(U32, t)}
  %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, R.bk.a0(len, k, R.pk(T.reify(U32, t), len, k)),
    (buf, Some{Literal.boundary(t, len, k)}), Literal.boundary.reads(t, len, k)) :
      {_ == (buf, Some{i}) : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(U32, Literal.boundary(t, len, k), i, hit) : {(buf, Some{_}) == (buf, Some{i}) : Bytes.Bytes & Maybe<&2, U32>}
  {==}

def encoded.reads(+enc: String, +pre: String, +tail: String, +i: U32, +limit: Nat,
    +fit: N.le(limit, L.pow2(32n)), bound: N.lt(Nat.add(String.length(enc), 3n), limit),
    +split: {enc == pre ++ tail : String}, eq: {i == Packed.advance(String.length(pre), 0) : U32},
    clean: {Packed.mask(tail) == tail : String}) -> Packed.Reads(tail, Packed.from_string(enc), i):
  +from = Packed.advance(String.length(pre), 0)
  +fits : N.lt(Nat.add(String.length(pre ++ tail), 3n), limit) = (%split : N.lt(Nat.add(String.length(_), 3n), limit); bound)
  %clean : Packed.Reads(_, Packed.from_string(enc), i)
  Packed.reads_transport(Packed.mask(tail), pre ++ tail, enc, from, i,
    Equal.sym(String, enc, pre ++ tail, split), Equal.sym(U32, i, from, eq), Packed.canonical_reads(tail, pre, limit, fits, fit))

def encoded.count(+enc: String, +pre: String, +tail: String, +len: U32, +i: U32,
    count: {U32.to_nat(len) == String.length(enc) : Nat},
    off: {U32.to_nat(i) == String.length(pre) : Nat},
    split: {enc == pre ++ tail : String}) ->
    {U32.to_nat(len) == Nat.add(U32.to_nat(i), String.length(tail)) : Nat}:
  %Equal.sym(Nat, U32.to_nat(len), String.length(enc), count) : {_ == Nat.add(U32.to_nat(i), String.length(tail)) : Nat}
  %Equal.sym(Nat, U32.to_nat(i), String.length(pre), off) : {String.length(enc) == Nat.add(_, String.length(tail)) : Nat}
  %Equal.sym(String, enc, pre ++ tail, split) : {String.length(_) == Nat.add(String.length(pre), String.length(tail)) : Nat}
  Packed.length_append(pre, tail)

def finish(+i: U32, +k: U32, +len: U32, -a: Array<U32>, -b: Bytes.Bytes,
    h: {R.need.fromb.k(Some{k}, a, len) == (Bytes.Bytes{len, a}, Some{i}) : Bytes.Bytes & Maybe<&2, U32>},
    packed: {b == Bytes.Bytes{len, a} : Bytes.Bytes}) ->
    {R.need.fromb.k(Some{k}, a, len) == (b, Some{i}) : Bytes.Bytes & Maybe<&2, U32>}:
  %Equal.sym(Bytes.Bytes, b, Bytes.Bytes{len, a}, packed) : {R.need.fromb.k(Some{k}, a, len) == (_, Some{i}) : Bytes.Bytes & Maybe<&2, U32>}
  h

# A raw byte offset inside an encoded scalar rounds to that scalar's start.
def encoded(+d: Back, +whole: String, +pre: String, +c: U32, +rest: String, +limit: Nat,
    +fit: N.le(limit, L.pow2(32n)), +bound: N.lt(Nat.add(String.length(S.encode(whole)), 3n), limit),
    +split: {whole == pre ++ SCon{Chr{c}, rest} : String},
    +valid: S.scalar(c), after: S.scalars(rest), lt: {U32.is_lt(off(d), R.u8w(c)) == True{} : Bool}) ->
    {R.need.fromb.k(Some{raw(d, Align.byte.pos(pre))}, T.reify(U32, Packed.from_string(S.encode(whole))), Local.count(S.encode(whole), 0)) ==
      (E.utf8.encode(whole), Some{Align.byte.pos(pre)}) : Bytes.Bytes & Maybe<&2, U32>}:
  +enc = S.encode(whole)
  +prefix = S.encode(pre)
  +tail = S.encode(SCon{Chr{c}, rest})
  +i = Align.byte.pos(pre)
  +t = Packed.from_string(enc)
  +len = Local.count(enc, 0)
  +joined = Align.encode.split(whole, pre, SCon{Chr{c}, rest}, split)
  +place = Align.bound.prefix(whole, pre, SCon{Chr{c}, rest}, limit, split, bound)
  +nat = Pos.position.nat(pre, i, limit, fit, place, {==})
  +walk = Packed.advance(String.length(prefix), 0)
  +at = L.u32_to_nat_inj(i, walk, Equal.trans(Nat, U32.to_nat(i), String.length(prefix), U32.to_nat(walk),
    nat, Equal.sym(Nat, U32.to_nat(walk), String.length(prefix), Input.cursor.nat(String.length(prefix), limit, fit, place))))
  +total = encoded.count(enc, prefix, tail, len, i, Packed.canonical_length(enc, limit, bound, fit), nat, joined)
  got = encoded.reads(enc, prefix, tail, i, limit, fit, bound, joined, at, Round.mask(SCon{Chr{c}, rest}, (valid, after)))
  finish(i, raw(d, i), len, T.reify(U32, t), E.utf8.encode(whole),
    round.at(d, t, len, i, scalar(d, t, len, i, c, rest, valid, total, got, lt)), Align.packed.source(whole, limit, fit, bound))
