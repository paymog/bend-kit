# The block scan in Bytes.find returns the same match as checking every start in order.
import Base
import ./append-proof.bend as Packed
import ./hub-proof.bend as Hub
import ./word-proof.bend as W
import ../bits/field-proof.bend as Field
import ../encoding/utf8-arithmetic-proof.bend as U
import ../lemmas/array.bend as Tree
import ../regex/byte-mask-proof.bend as Mask
import ../regex/lead-bit-proof.bend as Bit
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Found() -> Type:
  Array<U32> & Maybe<&2, U32>

def go(f: Nat, +t: Tree.Tree<U32>, +s: String, +i: U32) -> Maybe<&2, U32>:
  Hub.find_index(f, Hub.find_match(s, t, i), t, s, i, True{})

def checked(+f: Nat, +t: Tree.Tree<U32>, +s: String, +i: U32) ->
    {Bytes.find.go(f, Bytes.find.check(Tree.reify(U32, t), s, i), s, i, True{}) == (Tree.reify(U32, t), go(f, t, s, i)) : Found()}:
  %Equal.sym(Array<U32> & Bool, Bytes.find.check(Tree.reify(U32, t), s, i), Bytes.at(Tree.reify(U32, t), s, i), Hub.find_check_eq(s, t, i)) :
    {Bytes.find.go(f, _, s, i, True{}) == (Tree.reify(U32, t), go(f, t, s, i)) : Found()}
  %Equal.sym(Array<U32> & Bool, Bytes.at(Tree.reify(U32, t), s, i), (Tree.reify(U32, t), Hub.find_match(s, t, i)), Hub.find_match_bridge(s, t, i)) :
    {Bytes.find.go(f, _, s, i, True{}) == (Tree.reify(U32, t), go(f, t, s, i)) : Found()}
  Hub.find_index_go(f, Hub.find_match(s, t, i), t, s, i, True{})

# ---- Splitting an ordered search

def adv(k: Nat, i: U32) -> U32:
  match k:
    case 0n:
      i
    case 1n+p:
      adv(p, U32.add(i, 1))

def or_else(m: Maybe<&2, U32>, r: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match m:
    case Some{i}:
      Some{i}
    case None{}:
      r

def split(k: Nat, hit: Bool, +p: Nat, +t: Tree.Tree<U32>, +s: String, +i: U32) ->
    {Hub.find_index(Nat.add(k, 1n+p), hit, t, s, i, True{}) ==
      or_else(Hub.find_index(k, hit, t, s, i, True{}), go(p, t, s, adv(1n+k, i))) : Maybe<&2, U32>}:
  match k hit:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+q True{}:
      {==}
    case 1n+q False{}:
      +j = U32.add(i, 1)
      split(q, Hub.find_match(s, t, j), p, t, s, j)

# ---- Starts inside one block of sixteen

def add_zero(n: Nat, w: Word(n)) -> {Word.adc(n, w, Word.zero(n), False{}, False{}) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+ +p:
      match w:
        case WCon{False{}, +t}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, add_zero(p, t))
        case WCon{True{}, +t}:
          Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, add_zero(p, t))

def at(a: Bool, b: Bool, c: Bool, d: Bool, w: Word(28n)) -> U32:
  U32{WCon{a, WCon{b, WCon{c, WCon{d, w}}}}}

def base(w: Word(28n)) -> U32:
  at(False{}, False{}, False{}, False{}, w)

def next(w: Word(28n)) -> Word(28n):
  Word.adc(28n, w, Word.zero(28n), False{}, True{})

def zeros(k: Nat, w: Word(28n)) -> Word(28n):
  match k:
    case 0n:
      w
    case 1n+p:
      zeros(p, Word.adc(28n, w, Word.zero(28n), False{}, False{}))

def zeros_id(k: Nat, +w: Word(28n)) -> {zeros(k, w) == w : Word(28n)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Word(28n), Word.adc(28n, w, Word.zero(28n), False{}, False{}), w, add_zero(28n, w)) : {zeros(p, _) == w : Word(28n)}
      zeros_id(p, w)

def adv_block(+w: Word(28n)) -> {adv(16n, base(w)) == base(next(w)) : U32}:
  Equal.cong(Word(28n), U32, x => base(next(x)), zeros(15n, w), w, zeros_id(15n, w))

def block_next(w: Word(28n)) -> {U32.add(base(w), 16) == base(next(w)) : U32}:
  match w:
    case WCon{False{}, t}:
      {==}
    case WCon{True{}, t}:
      {==}

def inc1(+x: Word(31n)) -> {U32.add(U32{WCon{False{}, x}}, 1) == U32{WCon{True{}, x}} : U32}:
  Equal.cong(Word(31n), U32, y => U32{WCon{True{}, y}}, Word.adc(31n, x, Word.zero(31n), False{}, False{}), x, add_zero(31n, x))

def inc2(+x: Word(30n)) -> {U32.add(U32{WCon{True{}, WCon{False{}, x}}}, 1) == U32{WCon{False{}, WCon{True{}, x}}} : U32}:
  Equal.cong(Word(30n), U32, y => U32{WCon{False{}, WCon{True{}, y}}}, Word.adc(30n, x, Word.zero(30n), False{}, False{}), x, add_zero(30n, x))

def inc3(+x: Word(29n)) -> {U32.add(U32{WCon{True{}, WCon{True{}, WCon{False{}, x}}}}, 1) == U32{WCon{False{}, WCon{False{}, WCon{True{}, x}}}} : U32}:
  Equal.cong(Word(29n), U32, y => U32{WCon{False{}, WCon{False{}, WCon{True{}, y}}}}, Word.adc(29n, x, Word.zero(29n), False{}, False{}), x, add_zero(29n, x))

def inc4(+w: Word(28n)) -> {U32.add(at(True{}, True{}, True{}, False{}, w), 1) == at(False{}, False{}, False{}, True{}, w) : U32}:
  Equal.cong(Word(28n), U32, y => at(False{}, False{}, False{}, True{}, y), Word.adc(28n, w, Word.zero(28n), False{}, False{}), w, add_zero(28n, w))

# ---- The four words of a block

def lane(a: Bool, b: Bool) -> Mask.Lane:
  match a b:
    case False{} False{}:
      Mask.Low{}
    case True{} False{}:
      Mask.Second{}
    case False{} True{}:
      Mask.Third{}
    case True{} True{}:
      Mask.High{}

def lane_shift(a: Bool, b: Bool, +x: Word(30n)) -> {Bytes.shift(U32{WCon{a, WCon{b, x}}}) == Mask.lane.shift(lane(a, b)) : Nat}:
  match a b:
    case False{} False{}:
      Equal.cong(U32, Nat, y => U32.to_nat(U32.mul(y, 8)), U32.and(U32{WCon{False{}, WCon{False{}, x}}}, 3), 0, Packed.low2(False{}, False{}, x))
    case True{} False{}:
      Equal.cong(U32, Nat, y => U32.to_nat(U32.mul(y, 8)), U32.and(U32{WCon{True{}, WCon{False{}, x}}}, 3), 1, Packed.low2(True{}, False{}, x))
    case False{} True{}:
      Equal.cong(U32, Nat, y => U32.to_nat(U32.mul(y, 8)), U32.and(U32{WCon{False{}, WCon{True{}, x}}}, 3), 2, Packed.low2(False{}, True{}, x))
    case True{} True{}:
      Equal.cong(U32, Nat, y => U32.to_nat(U32.mul(y, 8)), U32.and(U32{WCon{True{}, WCon{True{}, x}}}, 3), 3, Packed.low2(True{}, True{}, x))

def slot(c: Bool, d: Bool, w: Word(28n)) -> U32:
  U32.shrn(at(False{}, False{}, c, d, w), 2n)

def tail(w: Word(28n)) -> Word(30n):
  Word.shr.pad(29n, Word.shr.pad(28n, w))

def slot1(+w: Word(28n)) -> {U32.add(slot(False{}, False{}, w), 1) == slot(True{}, False{}, w) : U32}:
  Equal.cong(Word(30n), U32, y => U32{WCon{True{}, WCon{False{}, y}}}, Word.adc(30n, tail(w), Word.zero(30n), False{}, False{}), tail(w), add_zero(30n, tail(w)))

def slot2(+w: Word(28n)) -> {U32.add(slot(False{}, False{}, w), 2) == slot(False{}, True{}, w) : U32}:
  Equal.cong(Word(30n), U32, y => U32{WCon{False{}, WCon{True{}, y}}}, Word.adc(30n, tail(w), Word.zero(30n), False{}, False{}), tail(w), add_zero(30n, tail(w)))

def slot3(+w: Word(28n)) -> {U32.add(slot(False{}, False{}, w), 3) == slot(True{}, True{}, w) : U32}:
  Equal.cong(Word(30n), U32, y => U32{WCon{True{}, WCon{True{}, y}}}, Word.adc(30n, tail(w), Word.zero(30n), False{}, False{}), tail(w), add_zero(30n, tail(w)))

def mark(+t: Tree.Tree<U32>, +k: U32, +pat: U32) -> U32:
  Bytes.find.mask(U32.xor(Tree.read(U32, t, k), pat))

def add_mark(+t: Tree.Tree<U32>, +k: U32, +m: U32, +pat: U32) ->
    {Bytes.find.add((Tree.reify(U32, t), m), k, pat) == (Tree.reify(U32, t), U32.or(m, mark(t, k, pat))) : Array<U32> & U32}:
  %Tree.tree_get(U32, t, k) : {Bytes.find.merge(_, m, pat) == (Tree.reify(U32, t), U32.or(m, mark(t, k, pat))) : Array<U32> & U32}
  {==}

def marks(+t: Tree.Tree<U32>, +pat: U32, +k0: U32, +k1: U32, +k2: U32, +k3: U32) -> U32:
  U32.or(U32.or(U32.or(U32.or(0, mark(t, k0, pat)), mark(t, k1, pat)), mark(t, k2, pat)), mark(t, k3, pat))

def add_marks(+t: Tree.Tree<U32>, +pat: U32, +k0: U32, +k1: U32, +k2: U32, +k3: U32) ->
    {Bytes.find.add(Bytes.find.add(Bytes.find.add(Bytes.find.add((Tree.reify(U32, t), 0), k0, pat), k1, pat), k2, pat), k3, pat) ==
      (Tree.reify(U32, t), marks(t, pat, k0, k1, k2, k3)) : Array<U32> & U32}:
  +m0 = U32.or(0, mark(t, k0, pat))
  +m1 = U32.or(m0, mark(t, k1, pat))
  +m2 = U32.or(m1, mark(t, k2, pat))
  -out : Array<U32> & U32 = (Tree.reify(U32, t), marks(t, pat, k0, k1, k2, k3))
  %Equal.sym(Array<U32> & U32, Bytes.find.add((Tree.reify(U32, t), 0), k0, pat), (Tree.reify(U32, t), m0), add_mark(t, k0, 0, pat)) :
    {Bytes.find.add(Bytes.find.add(Bytes.find.add(_, k1, pat), k2, pat), k3, pat) == out : Array<U32> & U32}
  %Equal.sym(Array<U32> & U32, Bytes.find.add((Tree.reify(U32, t), m0), k1, pat), (Tree.reify(U32, t), m1), add_mark(t, k1, m0, pat)) :
    {Bytes.find.add(Bytes.find.add(_, k2, pat), k3, pat) == out : Array<U32> & U32}
  %Equal.sym(Array<U32> & U32, Bytes.find.add((Tree.reify(U32, t), m1), k2, pat), (Tree.reify(U32, t), m2), add_mark(t, k2, m1, pat)) :
    {Bytes.find.add(_, k3, pat) == out : Array<U32> & U32}
  add_mark(t, k3, m2, pat)

# ---- A block with no mark has no first byte

# A matching octet marks its lane even if a lower lane borrowed.
def lane_mark(+l: Mask.Lane, +w: U32, +c: U32, hit: {Bytes.b8(U32.shrn(w, Mask.lane.shift(l))) == c : U32}) ->
    Mask.Marked(l, Bytes.find.mask(U32.xor(w, U32.mul(c, 16843009)))):
  +v = Mask.octet(l, Bit.word(w))
  %hit : Mask.Marked(l, Bytes.find.mask(U32.xor(w, U32.mul(_, 16843009))))
  %Equal.sym(U32, Bytes.b8(U32.shrn(w, Mask.lane.shift(l))), Mask.byte.word(v), Mask.read.lane(l, w)) :
    Mask.Marked(l, Bytes.find.mask(U32.xor(w, U32.mul(_, 16843009))))
  Mask.marked(l, U32.xor(w, U32.mul(Mask.byte.word(v), 16843009)), Mask.equal.lane(l, v, w, {==}))

def block_marks(+t: Tree.Tree<U32>, +c: U32, +w: Word(28n)) -> U32:
  marks(t, U32.mul(c, 16843009), slot(False{}, False{}, w), slot(True{}, False{}, w), slot(False{}, True{}, w), slot(True{}, True{}, w))

def gather_at(c: Bool, d: Bool, +l: Mask.Lane, +x0: U32, +x1: U32, +x2: U32, +x3: U32,
    h: Mask.Marked(l, Bool.pick(U32, d, Bool.pick(U32, c, x3, x2), Bool.pick(U32, c, x1, x0)))) ->
    Mask.Marked(l, U32.or(U32.or(U32.or(U32.or(0, x0), x1), x2), x3)):
  match c d:
    case False{} False{}:
      Mask.or.left(l, U32.or(U32.or(U32.or(0, x0), x1), x2), x3, Mask.or.left(l, U32.or(U32.or(0, x0), x1), x2,
        Mask.or.left(l, U32.or(0, x0), x1, Mask.or.right(l, 0, x0, h))))
    case True{} False{}:
      Mask.or.left(l, U32.or(U32.or(U32.or(0, x0), x1), x2), x3, Mask.or.left(l, U32.or(U32.or(0, x0), x1), x2,
        Mask.or.right(l, U32.or(0, x0), x1, h)))
    case False{} True{}:
      Mask.or.left(l, U32.or(U32.or(U32.or(0, x0), x1), x2), x3, Mask.or.right(l, U32.or(U32.or(0, x0), x1), x2, h))
    case True{} True{}:
      Mask.or.right(l, U32.or(U32.or(U32.or(0, x0), x1), x2), x3, h)

def gather(c: Bool, d: Bool, +l: Mask.Lane, +t: Tree.Tree<U32>, +ch: U32, +w: Word(28n),
    h: Mask.Marked(l, mark(t, slot(c, d, w), U32.mul(ch, 16843009)))) -> Mask.Marked(l, block_marks(t, ch, w)):
  match c d:
    case False{} False{}:
      gather_at(False{}, False{}, l, mark(t, slot(False{}, False{}, w), U32.mul(ch, 16843009)), mark(t, slot(True{}, False{}, w), U32.mul(ch, 16843009)),
        mark(t, slot(False{}, True{}, w), U32.mul(ch, 16843009)), mark(t, slot(True{}, True{}, w), U32.mul(ch, 16843009)), h)
    case True{} False{}:
      gather_at(True{}, False{}, l, mark(t, slot(False{}, False{}, w), U32.mul(ch, 16843009)), mark(t, slot(True{}, False{}, w), U32.mul(ch, 16843009)),
        mark(t, slot(False{}, True{}, w), U32.mul(ch, 16843009)), mark(t, slot(True{}, True{}, w), U32.mul(ch, 16843009)), h)
    case False{} True{}:
      gather_at(False{}, True{}, l, mark(t, slot(False{}, False{}, w), U32.mul(ch, 16843009)), mark(t, slot(True{}, False{}, w), U32.mul(ch, 16843009)),
        mark(t, slot(False{}, True{}, w), U32.mul(ch, 16843009)), mark(t, slot(True{}, True{}, w), U32.mul(ch, 16843009)), h)
    case True{} True{}:
      gather_at(True{}, True{}, l, mark(t, slot(False{}, False{}, w), U32.mul(ch, 16843009)), mark(t, slot(True{}, False{}, w), U32.mul(ch, 16843009)),
        mark(t, slot(False{}, True{}, w), U32.mul(ch, 16843009)), mark(t, slot(True{}, True{}, w), U32.mul(ch, 16843009)), h)

def seen(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +t: Tree.Tree<U32>, +ch: U32, +w: Word(28n),
    e: {Packed.peek(t, at(a, b, c, d, w)) == ch : U32}) -> {U32.is_ne(block_marks(t, ch, w), 0) == True{} : Bool}:
  +l = lane(a, b)
  +v = Tree.read(U32, t, slot(c, d, w))
  +h : {Bytes.b8(U32.shrn(v, Mask.lane.shift(l))) == ch : U32} =
    (%lane_shift(a, b, WCon{c, WCon{d, w}}) : {Bytes.b8(U32.shrn(v, _)) == ch : U32}; e)
  Mask.nonzero(l, block_marks(t, ch, w), gather(c, d, l, t, ch, w, lane_mark(l, v, ch, h)))

def unlike(same: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +t: Tree.Tree<U32>, +ch: U32, +rest: String, +w: Word(28n),
    eq: {U32.is_eq(Packed.peek(t, at(a, b, c, d, w)), ch) == same : Bool}, clear: {U32.is_ne(block_marks(t, ch, w), 0) == False{} : Bool}) ->
    {Bool.and(same, Hub.find_match(rest, t, U32.add(at(a, b, c, d, w), 1))) == False{} : Bool}:
  match same:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({Hub.find_match(rest, t, U32.add(at(a, b, c, d, w), 1)) == False{} : Bool},
        W.false_true((%clear : {_ == True{} : Bool}; seen(a, b, c, d, t, ch, w, U.eq.word(Packed.peek(t, at(a, b, c, d, w)), ch, eq)))))

def quiet(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +t: Tree.Tree<U32>, +ch: U32, +rest: String, +w: Word(28n),
    clear: {U32.is_ne(block_marks(t, ch, w), 0) == False{} : Bool}) ->
    {Hub.find_match(SCon{Chr{ch}, rest}, t, at(a, b, c, d, w)) == False{} : Bool}:
  unlike(U32.is_eq(Packed.peek(t, at(a, b, c, d, w)), ch), a, b, c, d, t, ch, rest, w, {==}, clear)

def skip(+p: Nat, +t: Tree.Tree<U32>, +s: String, +i: U32, +j: U32, step: {U32.add(i, 1) == j : U32}, no: {Hub.find_match(s, t, i) == False{} : Bool}) ->
    {go(1n+p, t, s, i) == go(p, t, s, j) : Maybe<&2, U32>}:
  %Equal.sym(Bool, Hub.find_match(s, t, i), False{}, no) : {Hub.find_index(1n+p, _, t, s, i, True{}) == go(p, t, s, j) : Maybe<&2, U32>}
  %step : {go(p, t, s, U32.add(i, 1)) == go(p, t, s, _) : Maybe<&2, U32>}
  {==}

def word_end(+p: Nat, +c: Bool, +d: Bool, +t: Tree.Tree<U32>, +ch: U32, +rest: String, +w: Word(28n),
    +clear: {U32.is_ne(block_marks(t, ch, w), 0) == False{} : Bool}) ->
    {go(3n+p, t, SCon{Chr{ch}, rest}, at(False{}, False{}, c, d, w)) == go(p, t, SCon{Chr{ch}, rest}, at(True{}, True{}, c, d, w)) : Maybe<&2, U32>}:
  +s : String = SCon{Chr{ch}, rest}
  +i0 = at(False{}, False{}, c, d, w)
  +i1 = at(True{}, False{}, c, d, w)
  +i2 = at(False{}, True{}, c, d, w)
  +i3 = at(True{}, True{}, c, d, w)
  Equal.trans(Maybe<&2, U32>, go(3n+p, t, s, i0), go(2n+p, t, s, i1), go(p, t, s, i3),
    skip(2n+p, t, s, i0, i1, inc1(WCon{False{}, WCon{c, WCon{d, w}}}), quiet(False{}, False{}, c, d, t, ch, rest, w, clear)),
    Equal.trans(Maybe<&2, U32>, go(2n+p, t, s, i1), go(1n+p, t, s, i2), go(p, t, s, i3),
      skip(1n+p, t, s, i1, i2, inc2(WCon{c, WCon{d, w}}), quiet(True{}, False{}, c, d, t, ch, rest, w, clear)),
      skip(p, t, s, i2, i3, inc1(WCon{True{}, WCon{c, WCon{d, w}}}), quiet(False{}, True{}, c, d, t, ch, rest, w, clear))))

def word_skip(+p: Nat, +c: Bool, +d: Bool, +j: U32, +t: Tree.Tree<U32>, +ch: U32, +rest: String, +w: Word(28n),
    step: {U32.add(at(True{}, True{}, c, d, w), 1) == j : U32}, +clear: {U32.is_ne(block_marks(t, ch, w), 0) == False{} : Bool}) ->
    {go(4n+p, t, SCon{Chr{ch}, rest}, at(False{}, False{}, c, d, w)) == go(p, t, SCon{Chr{ch}, rest}, j) : Maybe<&2, U32>}:
  +s : String = SCon{Chr{ch}, rest}
  +i3 = at(True{}, True{}, c, d, w)
  Equal.trans(Maybe<&2, U32>, go(4n+p, t, s, at(False{}, False{}, c, d, w)), go(1n+p, t, s, i3), go(p, t, s, j),
    word_end(1n+p, c, d, t, ch, rest, w, clear), skip(p, t, s, i3, j, step, quiet(True{}, True{}, c, d, t, ch, rest, w, clear)))

def block_none(+t: Tree.Tree<U32>, +ch: U32, +rest: String, +w: Word(28n), +clear: {U32.is_ne(block_marks(t, ch, w), 0) == False{} : Bool}) ->
    {go(15n, t, SCon{Chr{ch}, rest}, base(w)) == None{} : Maybe<&2, U32>}:
  +s : String = SCon{Chr{ch}, rest}
  +g1 = at(False{}, False{}, True{}, False{}, w)
  +g2 = at(False{}, False{}, False{}, True{}, w)
  +g3 = at(False{}, False{}, True{}, True{}, w)
  +end = at(True{}, True{}, True{}, True{}, w)
  Equal.trans(Maybe<&2, U32>, go(15n, t, s, base(w)), go(11n, t, s, g1), None{},
    word_skip(11n, False{}, False{}, g1, t, ch, rest, w, inc3(WCon{False{}, w}), clear),
    Equal.trans(Maybe<&2, U32>, go(11n, t, s, g1), go(7n, t, s, g2), None{},
      word_skip(7n, True{}, False{}, g2, t, ch, rest, w, inc4(w), clear),
      Equal.trans(Maybe<&2, U32>, go(7n, t, s, g2), go(3n, t, s, g3), None{},
        word_skip(3n, False{}, True{}, g3, t, ch, rest, w, inc3(WCon{True{}, w}), clear),
        Equal.trans(Maybe<&2, U32>, go(3n, t, s, g3), go(0n, t, s, end), None{},
          word_end(0n, True{}, True{}, t, ch, rest, w, clear),
          (%Equal.sym(Bool, Hub.find_match(s, t, end), False{}, quiet(True{}, True{}, True{}, True{}, t, ch, rest, w, clear)) :
            {Hub.find_index(0n, _, t, s, end, True{}) == None{} : Maybe<&2, U32>}; {==})))))

def probe_if(hit: Bool, +t: Tree.Tree<U32>, +ch: U32, +rest: String, +w: Word(28n), eq: {U32.is_ne(block_marks(t, ch, w), 0) == hit : Bool}) ->
    {Bytes.find.try(hit, Tree.reify(U32, t), base(w), SCon{Chr{ch}, rest}) == (Tree.reify(U32, t), go(15n, t, SCon{Chr{ch}, rest}, base(w))) : Found()}:
  match hit:
    case True{}:
      checked(15n, t, SCon{Chr{ch}, rest}, base(w))
    case False{}:
      %Equal.sym(Maybe<&2, U32>, go(15n, t, SCon{Chr{ch}, rest}, base(w)), None{}, block_none(t, ch, rest, w, eq)) :
        {(Tree.reify(U32, t), None{}) == (Tree.reify(U32, t), _) : Found()}
      {==}

def probe(+t: Tree.Tree<U32>, +ch: U32, +rest: String, +w: Word(28n), +pat: U32, +epat: {U32.mul(ch, 16843009) == pat : U32}) ->
    {Bytes.find.probe(Bytes.find.add(Bytes.find.add(Bytes.find.add(Bytes.find.add((Tree.reify(U32, t), 0), slot(False{}, False{}, w), pat),
      U32.add(slot(False{}, False{}, w), 1), pat), U32.add(slot(False{}, False{}, w), 2), pat), U32.add(slot(False{}, False{}, w), 3), pat), base(w), SCon{Chr{ch}, rest}) ==
      (Tree.reify(U32, t), go(15n, t, SCon{Chr{ch}, rest}, base(w))) : Found()}:
  +s : String = SCon{Chr{ch}, rest}
  +k0 = slot(False{}, False{}, w)
  +k1 = slot(True{}, False{}, w)
  +k2 = slot(False{}, True{}, w)
  +k3 = slot(True{}, True{}, w)
  +mul = U32.mul(ch, 16843009)
  -a = Tree.reify(U32, t)
  -out : Found() = (Tree.reify(U32, t), go(15n, t, s, base(w)))
  %epat : {Bytes.find.probe(Bytes.find.add(Bytes.find.add(Bytes.find.add(Bytes.find.add((a, 0), k0, _), U32.add(k0, 1), _), U32.add(k0, 2), _), U32.add(k0, 3), _), base(w), s) == out : Found()}
  %Equal.sym(U32, U32.add(k0, 1), k1, slot1(w)) :
    {Bytes.find.probe(Bytes.find.add(Bytes.find.add(Bytes.find.add(Bytes.find.add((a, 0), k0, mul), _, mul), U32.add(k0, 2), mul), U32.add(k0, 3), mul), base(w), s) == out : Found()}
  %Equal.sym(U32, U32.add(k0, 2), k2, slot2(w)) :
    {Bytes.find.probe(Bytes.find.add(Bytes.find.add(Bytes.find.add(Bytes.find.add((a, 0), k0, mul), k1, mul), _, mul), U32.add(k0, 3), mul), base(w), s) == out : Found()}
  %Equal.sym(U32, U32.add(k0, 3), k3, slot3(w)) :
    {Bytes.find.probe(Bytes.find.add(Bytes.find.add(Bytes.find.add(Bytes.find.add((a, 0), k0, mul), k1, mul), k2, mul), _, mul), base(w), s) == out : Found()}
  %Equal.sym(Array<U32> & U32, Bytes.find.add(Bytes.find.add(Bytes.find.add(Bytes.find.add((Tree.reify(U32, t), 0), k0, mul), k1, mul), k2, mul), k3, mul),
      (Tree.reify(U32, t), marks(t, mul, k0, k1, k2, k3)), add_marks(t, mul, k0, k1, k2, k3)) :
    {Bytes.find.probe(_, base(w), s) == out : Found()}
  probe_if(U32.is_ne(block_marks(t, ch, w), 0), t, ch, rest, w, {==})

# ---- The scan over blocks

def blocks(f: Nat) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+p:
      Nat.add(16n, blocks(p))

def Covers(+last: U32, +w: Word(28n), +f: Nat, +r: Nat) -> Data:
  {U32.to_nat(last) == Nat.add(U32.to_nat(base(w)), Nat.add(blocks(f), r)) : Nat}

def left(+last: U32, +w: Word(28n), +f: Nat, +r: Nat, +e: Covers(last, w, f, r)) ->
    {U32.to_nat(U32.sub(last, base(w))) == Nat.add(blocks(f), r) : Nat}:
  +i = U32.to_nat(base(w))
  +n = Nat.add(blocks(f), r)
  +le : N.le(i, U32.to_nat(last)) = (%Equal.sym(Nat, U32.to_nat(last), Nat.add(i, n), e) : N.le(i, _); N.le_add_right(i, n))
  %Equal.sym(Nat, U32.to_nat(U32.sub(last, base(w))), Nat.sub(U32.to_nat(last), i), L.u32_sub_nat(last, base(w), le)) : {_ == n : Nat}
  %Equal.sym(Nat, U32.to_nat(last), Nat.add(i, n), e) : {Nat.sub(_, i) == n : Nat}
  N.add_sub_cancel_left(i, n)

def under(+x: Nat, +n: Nat, +top: Nat, +cap: Nat, sum: {Nat.add(x, n) == top : Nat}, h: N.lt(top, cap)) -> N.lt(x, cap):
  N.lt_of_le_of_lt(x, top, cap, (%sum : N.le(x, _); N.le_add_right(x, n)), h)

def covers_next(+last: U32, +w: Word(28n), +f: Nat, +r: Nat, +e: Covers(last, w, 1n+f, r)) -> Covers(last, next(w), f, r):
  +i = U32.to_nat(base(w))
  +n = Nat.add(blocks(f), r)
  +k = U32.to_nat(16)
  +sum : {Nat.add(Nat.add(i, k), n) == U32.to_nat(last) : Nat} =
    Equal.trans(Nat, Nat.add(Nat.add(i, k), n), Nat.add(i, Nat.add(k, n)), U32.to_nat(last), N.add_assoc(i, k, n),
      Equal.sym(Nat, U32.to_nat(last), Nat.add(i, Nat.add(k, n)), e))
  %block_next(w) : {U32.to_nat(last) == Nat.add(U32.to_nat(_), n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32.add(base(w), 16)), Nat.add(i, k), L.u32_add_nat(base(w), 16, under(Nat.add(i, k), n, U32.to_nat(last), L.pow2(32n), sum, L.u32_to_nat_lt(last)))) :
    {U32.to_nat(last) == Nat.add(_, n) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(i, k), n), U32.to_nat(last), sum)

def scan_some(f: Nat, a: Array<U32>, +j: U32, +i: U32, +last: U32, +s: String, +pat: U32) ->
    {Bytes.find.scan(f, (a, Some{j}), i, last, s, pat) == (a, Some{j}) : Found()}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

def scan_rest(m: Maybe<&2, U32>, +f: Nat, +t: Tree.Tree<U32>, +s: String, +i: U32, +last: U32, +pat: U32, +n: Nat,
    ih: {Bytes.find.scan(f, (Tree.reify(U32, t), None{}), i, last, s, pat) == (Tree.reify(U32, t), go(n, t, s, i)) : Found()}) ->
    {Bytes.find.scan(f, (Tree.reify(U32, t), m), i, last, s, pat) == (Tree.reify(U32, t), or_else(m, go(n, t, s, i))) : Found()}:
  match m:
    case None{}:
      ih
    case Some{+j}:
      scan_some(f, Tree.reify(U32, t), j, i, last, s, pat)

def scan(f: Nat, +t: Tree.Tree<U32>, +ch: U32, +rest: String, +w: Word(28n), +last: U32, +r: Nat, +pat: U32,
    +epat: {U32.mul(ch, 16843009) == pat : U32}, +e: Covers(last, w, f, r)) ->
    {Bytes.find.scan(f, (Tree.reify(U32, t), None{}), base(w), last, SCon{Chr{ch}, rest}, pat) ==
      (Tree.reify(U32, t), go(Nat.add(blocks(f), r), t, SCon{Chr{ch}, rest}, base(w))) : Found()}:
  match f:
    case 0n:
      +s : String = SCon{Chr{ch}, rest}
      %left(last, w, 0n, r, e) : {Bytes.find.scan(0n, (Tree.reify(U32, t), None{}), base(w), last, s, pat) == (Tree.reify(U32, t), go(_, t, s, base(w))) : Found()}
      checked(U32.to_nat(U32.sub(last, base(w))), t, s, base(w))
    case 1n+ +p:
      +s : String = SCon{Chr{ch}, rest}
      +n = Nat.add(blocks(p), r)
      +i = base(next(w))
      +m = go(15n, t, s, base(w))
      -out : Found() = (Tree.reify(U32, t), go(16n+n, t, s, base(w)))
      %Equal.sym(Found(), Bytes.find.probe(Bytes.find.add(Bytes.find.add(Bytes.find.add(Bytes.find.add((Tree.reify(U32, t), 0), slot(False{}, False{}, w), pat),
          U32.add(slot(False{}, False{}, w), 1), pat), U32.add(slot(False{}, False{}, w), 2), pat), U32.add(slot(False{}, False{}, w), 3), pat), base(w), s),
          (Tree.reify(U32, t), m), probe(t, ch, rest, w, pat, epat)) :
        {Bytes.find.scan(p, _, U32.add(base(w), 16), last, s, pat) == out : Found()}
      %Equal.sym(U32, U32.add(base(w), 16), i, block_next(w)) : {Bytes.find.scan(p, (Tree.reify(U32, t), m), _, last, s, pat) == out : Found()}
      %Equal.sym(Maybe<&2, U32>, go(16n+n, t, s, base(w)), or_else(m, go(n, t, s, adv(16n, base(w)))), split(15n, Hub.find_match(s, t, base(w)), n, t, s, base(w))) :
        {Bytes.find.scan(p, (Tree.reify(U32, t), m), i, last, s, pat) == (Tree.reify(U32, t), _) : Found()}
      %Equal.sym(U32, adv(16n, base(w)), i, adv_block(w)) :
        {Bytes.find.scan(p, (Tree.reify(U32, t), m), i, last, s, pat) == (Tree.reify(U32, t), or_else(m, go(n, t, s, _))) : Found()}
      scan_rest(m, p, t, s, i, last, pat, n, scan(p, t, ch, rest, next(w), last, r, pat, epat, covers_next(last, w, p, r, e)))

# ---- Bytes.find

def blocks_mul(f: Nat) -> {Nat.mul(f, 16n) == blocks(f) : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => Nat.add(16n, x), Nat.mul(p, 16n), blocks(p), blocks_mul(p))

def covers_start(+last: U32) -> Covers(last, Word.zero(28n), U32.to_nat(U32.shrn(last, 4n)), Nat.mod(U32.to_nat(last), 16n)):
  +n = U32.to_nat(last)
  +r = Nat.mod(n, 16n)
  %blocks_mul(U32.to_nat(U32.shrn(last, 4n))) : {n == Nat.add(_, r) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32.shrn(last, 4n)), Nat.div(n, 16n), Field.shrn_nat(last, 4n)) : {n == Nat.add(Nat.mul(_, 16n), r) : Nat}
  Equal.sym(Nat, Nat.add(Nat.mul(Nat.div(n, 16n), 16n), r), n, N.div_mod_eq(n, 15n))

def no_negative(+u: U32) -> {U32.is_lt(u, 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(u, 0), Nat.is_lt(U32.to_nat(u), 0n), L.u32_is_lt_nat(u, 0)) : {_ == False{} : Bool}
  N.not_lt_of_le(0n, U32.to_nat(u), N.zero_le(U32.to_nat(u)))

def start(short: Bool, +len: U32, +t: Tree.Tree<U32>, +ch: U32, +rest: String, +last: U32) ->
    {Bytes.find.start(short, len, Tree.reify(U32, t), SCon{Chr{ch}, rest}, last, U32.mul(ch, 16843009)) ==
      (Bytes.Bytes{len, Tree.reify(U32, t)}, Hub.find_tree_at(Bool.or(short, U32.is_lt(last, 0)), len, t, SCon{Chr{ch}, rest}, 0, U32.sub(last, 0), True{})) : Bytes.Bytes & Maybe<&2, U32>}:
  match short:
    case True{}:
      {==}
    case False{}:
      +s : String = SCon{Chr{ch}, rest}
      +pat = U32.mul(ch, 16843009)
      +f = U32.to_nat(U32.shrn(last, 4n))
      +r = Nat.mod(U32.to_nat(last), 16n)
      +e = covers_start(last)
      %Equal.sym(Bool, U32.is_lt(last, 0), False{}, no_negative(last)) :
        {Bytes.find.start(False{}, len, Tree.reify(U32, t), s, last, pat) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Hub.find_tree_at(_, len, t, s, 0, U32.sub(last, 0), True{})) : Bytes.Bytes & Maybe<&2, U32>}
      %Equal.sym(Nat, U32.to_nat(U32.sub(last, 0)), Nat.add(blocks(f), r), left(last, Word.zero(28n), f, r, e)) :
        {Bytes.find.start(False{}, len, Tree.reify(U32, t), s, last, pat) == (Bytes.Bytes{len, Tree.reify(U32, t)}, go(_, t, s, 0)) : Bytes.Bytes & Maybe<&2, U32>}
      Equal.cong(Found(), Bytes.Bytes & Maybe<&2, U32>, x => Bytes.find.fin(len, x),
        Bytes.find.scan(f, (Tree.reify(U32, t), None{}), 0, last, s, pat), (Tree.reify(U32, t), go(Nat.add(blocks(f), r), t, s, 0)),
        scan(f, t, ch, rest, Word.zero(28n), last, r, pat, {==}, e))

def empty_hit(f: Nat, +t: Tree.Tree<U32>) -> {Some{0} == Hub.find_index(f, True{}, t, "", 0, True{}) : Maybe<&2, U32>}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

# Every buffer and needle: the block scan and the ordered check of each start agree.
def find_bridge(+len: U32, +t: Tree.Tree<U32>, needle: String) ->
    {Bytes.find(Bytes.Bytes{len, Tree.reify(U32, t)}, needle) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Hub.find_from_tree(len, t, needle, 0)) : Bytes.Bytes & Maybe<&2, U32>}:
  match needle:
    case SNil{}:
      +last = U32.sub(len, 0)
      -b : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, t)}
      %Equal.sym(Bool, U32.is_lt(len, 0), False{}, no_negative(len)) :
        {(b, Some{0}) == (b, Hub.find_tree_at(Bool.or(_, U32.is_lt(last, 0)), len, t, "", 0, U32.sub(last, 0), True{})) : Bytes.Bytes & Maybe<&2, U32>}
      %Equal.sym(Bool, U32.is_lt(last, 0), False{}, no_negative(last)) :
        {(b, Some{0}) == (b, Hub.find_tree_at(_, len, t, "", 0, U32.sub(last, 0), True{})) : Bytes.Bytes & Maybe<&2, U32>}
      Equal.cong(Maybe<&2, U32>, Bytes.Bytes & Maybe<&2, U32>, x => (Bytes.Bytes{len, Tree.reify(U32, t)}, x), Some{0},
        Hub.find_index(U32.to_nat(U32.sub(last, 0)), True{}, t, "", 0, True{}), empty_hit(U32.to_nat(U32.sub(last, 0)), t))
    case SCon{Chr{+c}, +rest}:
      +m = Bytes.count(rest, 1)
      start(U32.is_lt(len, m), len, t, c, rest, U32.sub(len, m))

def from_zero(+len: U32, +t: Tree.Tree<U32>, +needle: String) ->
    {Bytes.find.from(Bytes.Bytes{len, Tree.reify(U32, t)}, needle, 0) == Bytes.find(Bytes.Bytes{len, Tree.reify(U32, t)}, needle) : Bytes.Bytes & Maybe<&2, U32>}:
  -b : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, t)}
  +m = Hub.find_from_tree(len, t, needle, 0)
  Equal.trans(Bytes.Bytes & Maybe<&2, U32>, Bytes.find.from(b, needle, 0), (b, m), Bytes.find(b, needle), Hub.find_from_bridge(len, t, needle, 0),
    Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find(b, needle), (b, m), find_bridge(len, t, needle)))
