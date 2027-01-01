import Base
import ./regex.bend as R
import ./utf8-proof.bend as U
import ../encoding/utf8-spec.bend as S
import ../encoding/utf8-arithmetic-proof.bend as A
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

# Model the four octets at a cursor without copying the affine byte buffer.
def read(+t: Tree.Tree<U32>, +n: U32, +i: U32) -> U32:
  Bool.pick(U32, U32.is_lt(i, n), Packed.peek(t, i), 0)

def pk.at(hit: Bool, +t: Tree.Tree<U32>, +i: U32) -> {R.pk.if(hit, Tree.reify(U32, t), i) == (Tree.reify(U32, t), Bool.pick(U32, hit, Packed.peek(t, i), 0)) : Array<U32> & U32}:
  match hit:
    case True{}:
      Hub.peek(t, i)
    case False{}:
      {==}

def pk(+t: Tree.Tree<U32>, +n: U32, +i: U32) -> {R.pk(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), read(t, n, i)) : Array<U32> & U32}:
  pk.at(U32.is_lt(i, n), t, i)

def decode.window(ascii: Bool, +t: Tree.Tree<U32>, +n: U32, +i: U32, +b0: U32) -> R.Dc:
  match ascii:
    case True{}:
      R.Dc{b0, 1}
    case False{}:
      R.dec.n(b0, read(t, n, (i + 1 : U32)), read(t, n, (i + 2 : U32)), read(t, n, (i + 3 : U32)))

def lead(ascii: Bool, +t: Tree.Tree<U32>, +n: U32, +i: U32, +b0: U32) -> {R.dec.lead(ascii, n, i, b0, Tree.reify(U32, t)) == (Tree.reify(U32, t), decode.window(ascii, t, n, i, b0)) : Array<U32> & R.Dc}:
  match ascii:
    case True{}:
      {==}
    case False{}:
      +b1 = read(t, n, (i + 1 : U32))
      +b2 = read(t, n, (i + 2 : U32))
      +b3 = read(t, n, (i + 3 : U32))
      %Equal.sym(Array<U32> & U32, R.pk(Tree.reify(U32, t), n, (i + 1 : U32)), (Tree.reify(U32, t), b1), pk(t, n, (i + 1 : U32))) :
        {R.dec.b1(n, i, b0, _) == (Tree.reify(U32, t), R.dec.n(b0, b1, b2, b3)) : Array<U32> & R.Dc}
      %Equal.sym(Array<U32> & U32, R.pk(Tree.reify(U32, t), n, (i + 2 : U32)), (Tree.reify(U32, t), b2), pk(t, n, (i + 2 : U32))) :
        {R.dec.b2(n, i, b0, b1, _) == (Tree.reify(U32, t), R.dec.n(b0, b1, b2, b3)) : Array<U32> & R.Dc}
      %Equal.sym(Array<U32> & U32, R.pk(Tree.reify(U32, t), n, (i + 3 : U32)), (Tree.reify(U32, t), b3), pk(t, n, (i + 3 : U32))) :
        {R.dec.b3(b0, b1, b2, _) == (Tree.reify(U32, t), R.dec.n(b0, b1, b2, b3)) : Array<U32> & R.Dc}
      {==}

def in_bounds(+t: Tree.Tree<U32>, +n: U32, +i: U32, h: {U32.is_lt(i, n) == True{} : Bool}) -> {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), decode.window(U32.is_lt(Packed.peek(t, i), 128), t, n, i, Packed.peek(t, i))) : Array<U32> & R.Dc}:
  +b0 = Packed.peek(t, i)
  +ascii = U32.is_lt(b0, 128)
  %Equal.sym(Bool, U32.is_lt(i, n), True{}, h) :
    {R.dec.if(_, Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), decode.window(ascii, t, n, i, b0)) : Array<U32> & R.Dc}
  %Equal.sym(Array<U32> & U32, R.pk.if(True{}, Tree.reify(U32, t), i), (Tree.reify(U32, t), b0), Hub.peek(t, i)) :
    {R.dec.at(n, i, _) == (Tree.reify(U32, t), decode.window(ascii, t, n, i, b0)) : Array<U32> & R.Dc}
  lead(ascii, t, n, i, b0)

def read.in(+t: Tree.Tree<U32>, +n: U32, +i: U32, h: {U32.is_lt(i, n) == True{} : Bool}) -> {read(t, n, i) == Packed.peek(t, i) : U32}:
  %Equal.sym(Bool, U32.is_lt(i, n), True{}, h) : {Bool.pick(U32, _, Packed.peek(t, i), 0) == Packed.peek(t, i) : U32}
  {==}

def ascii(+t: Tree.Tree<U32>, +n: U32, +i: U32, +c: U32, valid: {U32.is_lt(c, 128) == True{} : Bool},
    at: {U32.is_lt(i, n) == True{} : Bool}, byte: {Packed.peek(t, i) == c : U32}) ->
    {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), R.Dc{c, 1}) : Array<U32> & R.Dc}:
  +b0 = Packed.peek(t, i)
  %Equal.sym(Array<U32> & R.Dc, R.dec(Tree.reify(U32, t), n, i),
    (Tree.reify(U32, t), decode.window(U32.is_lt(b0, 128), t, n, i, b0)), in_bounds(t, n, i, at)) :
    {_ == (Tree.reify(U32, t), R.Dc{c, 1}) : Array<U32> & R.Dc}
  %Equal.sym(U32, Packed.peek(t, i), c, byte) :
    {(Tree.reify(U32, t), decode.window(U32.is_lt(_, 128), t, n, i, _)) == (Tree.reify(U32, t), R.Dc{c, 1}) : Array<U32> & R.Dc}
  %Equal.sym(Bool, U32.is_lt(c, 128), True{}, valid) :
    {(Tree.reify(U32, t), decode.window(_, t, n, i, c)) == (Tree.reify(U32, t), R.Dc{c, 1}) : Array<U32> & R.Dc}
  {==}

def tag.high(+tag: U32, +q: U32, +bound: U32, tag_hi: {U32.is_le(128, tag) == True{} : Bool},
    h: {U32.is_le(q, bound) == True{} : Bool}, cap: N.le(Nat.add(U32.to_nat(tag), U32.to_nat(bound)), 256n)) ->
    {U32.is_lt((tag + q : U32), 128) == False{} : Bool}:
  +b = (tag + q : U32)
  +sum = A.tag.nat(tag, q, bound, h, cap)
  +n = U32.to_nat(tag)
  +lo = A.le.tag(tag, q, 0, tag, A.u32.le(0, q, N.zero_le(U32.to_nat(q))), Equal.sym(Nat, Nat.add(n, 0n), n, N.add_zero(n)), sum)
  A.not.lt(b, 128, A.le.trans(128, tag, b, tag_hi, lo))

def non_ascii(+t: Tree.Tree<U32>, +n: U32, +i: U32, +b0: U32,
    at: {U32.is_lt(i, n) == True{} : Bool}, byte: {Packed.peek(t, i) == b0 : U32}, wide: {U32.is_lt(b0, 128) == False{} : Bool}) ->
    {R.dec(Tree.reify(U32, t), n, i) ==
      (Tree.reify(U32, t), R.dec.n(b0, read(t, n, (i + 1 : U32)), read(t, n, (i + 2 : U32)), read(t, n, (i + 3 : U32)))) : Array<U32> & R.Dc}:
  +rhs = R.dec.n(b0, read(t, n, (i + 1 : U32)), read(t, n, (i + 2 : U32)), read(t, n, (i + 3 : U32)))
  +b = Packed.peek(t, i)
  %Equal.sym(Array<U32> & R.Dc, R.dec(Tree.reify(U32, t), n, i),
    (Tree.reify(U32, t), decode.window(U32.is_lt(b, 128), t, n, i, b)), in_bounds(t, n, i, at)) :
    {_ == (Tree.reify(U32, t), rhs) : Array<U32> & R.Dc}
  %Equal.sym(U32, Packed.peek(t, i), b0, byte) :
    {(Tree.reify(U32, t), decode.window(U32.is_lt(_, 128), t, n, i, _)) == (Tree.reify(U32, t), rhs) : Array<U32> & R.Dc}
  %Equal.sym(Bool, U32.is_lt(b0, 128), False{}, wide) :
    {(Tree.reify(U32, t), decode.window(_, t, n, i, b0)) == (Tree.reify(U32, t), rhs) : Array<U32> & R.Dc}
  {==}

def two(+t: Tree.Tree<U32>, +n: U32, +i: U32, +c: U32,
    lo: {U32.is_le(128, c) == True{} : Bool}, +hi: {U32.is_le(c, 2047) == True{} : Bool},
    at: {U32.is_lt(i, n) == True{} : Bool}, e0: {Packed.peek(t, i) == U.two.lead(c) : U32}, e1: {read(t, n, (i + 1 : U32)) == S.digit(c, 0n) : U32}) ->
    {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), R.Dc{c, 2}) : Array<U32> & R.Dc}:
  +b0 = U.two.lead(c)
  +b2 = read(t, n, (i + 2 : U32))
  +b3 = read(t, n, (i + 3 : U32))
  +actual = R.dec.n(b0, read(t, n, (i + 1 : U32)), b2, b3)
  %Equal.sym(Array<U32> & R.Dc, R.dec(Tree.reify(U32, t), n, i), (Tree.reify(U32, t), actual),
    non_ascii(t, n, i, b0, at, e0, tag.high(192, U32.shrn(c, 6n), 31, {==}, A.shift6.le(c, 2047, hi), {==}))) :
    {_ == (Tree.reify(U32, t), R.Dc{c, 2}) : Array<U32> & R.Dc}
  %Equal.sym(U32, read(t, n, (i + 1 : U32)), S.digit(c, 0n), e1) :
    {(Tree.reify(U32, t), R.dec.n(b0, _, b2, b3)) == (Tree.reify(U32, t), R.Dc{c, 2}) : Array<U32> & R.Dc}
  Equal.cong(R.Dc, Array<U32> & R.Dc, x => (Tree.reify(U32, t), x),
    R.dec.n(b0, S.digit(c, 0n), b2, b3), R.Dc{c, 2}, U.decode.two(c, b2, b3, lo, hi))

def three(+t: Tree.Tree<U32>, +n: U32, +i: U32, +c: U32,
    lo: {U32.is_le(2048, c) == True{} : Bool}, +hi: {U32.is_le(c, 65535) == True{} : Bool},
    sc: {U32.is_le(c, 55295) || U32.is_le(57344, c) == True{} : Bool},
    at: {U32.is_lt(i, n) == True{} : Bool}, e0: {Packed.peek(t, i) == U.three.lead(c) : U32},
    e1: {read(t, n, (i + 1 : U32)) == S.digit(c, 6n) : U32}, e2: {read(t, n, (i + 2 : U32)) == S.digit(c, 0n) : U32}) ->
    {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), R.Dc{c, 3}) : Array<U32> & R.Dc}:
  +b0 = U.three.lead(c)
  +b3 = read(t, n, (i + 3 : U32))
  +actual = R.dec.n(b0, read(t, n, (i + 1 : U32)), read(t, n, (i + 2 : U32)), b3)
  %Equal.sym(Array<U32> & R.Dc, R.dec(Tree.reify(U32, t), n, i), (Tree.reify(U32, t), actual),
    non_ascii(t, n, i, b0, at, e0, tag.high(224, U32.shrn(c, 12n), 15, {==}, A.shift12.le(c, 65535, hi), {==}))) :
    {_ == (Tree.reify(U32, t), R.Dc{c, 3}) : Array<U32> & R.Dc}
  %Equal.sym(U32, read(t, n, (i + 1 : U32)), S.digit(c, 6n), e1) :
    {(Tree.reify(U32, t), R.dec.n(b0, _, read(t, n, (i + 2 : U32)), b3)) == (Tree.reify(U32, t), R.Dc{c, 3}) : Array<U32> & R.Dc}
  %Equal.sym(U32, read(t, n, (i + 2 : U32)), S.digit(c, 0n), e2) :
    {(Tree.reify(U32, t), R.dec.n(b0, S.digit(c, 6n), _, b3)) == (Tree.reify(U32, t), R.Dc{c, 3}) : Array<U32> & R.Dc}
  Equal.cong(R.Dc, Array<U32> & R.Dc, x => (Tree.reify(U32, t), x),
    R.dec.n(b0, S.digit(c, 6n), S.digit(c, 0n), b3), R.Dc{c, 3}, U.decode.three(c, b3, lo, hi, sc))

def four(+t: Tree.Tree<U32>, +n: U32, +i: U32, +c: U32,
    lo: {U32.is_le(65536, c) == True{} : Bool}, +hi: {U32.is_le(c, 1114111) == True{} : Bool},
    at: {U32.is_lt(i, n) == True{} : Bool}, e0: {Packed.peek(t, i) == U.four.lead(c) : U32},
    e1: {read(t, n, (i + 1 : U32)) == S.digit(c, 12n) : U32}, e2: {read(t, n, (i + 2 : U32)) == S.digit(c, 6n) : U32},
    e3: {read(t, n, (i + 3 : U32)) == S.digit(c, 0n) : U32}) ->
    {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), R.Dc{c, 4}) : Array<U32> & R.Dc}:
  +b0 = U.four.lead(c)
  +actual = R.dec.n(b0, read(t, n, (i + 1 : U32)), read(t, n, (i + 2 : U32)), read(t, n, (i + 3 : U32)))
  %Equal.sym(Array<U32> & R.Dc, R.dec(Tree.reify(U32, t), n, i), (Tree.reify(U32, t), actual),
    non_ascii(t, n, i, b0, at, e0, tag.high(240, U32.shrn(c, 18n), 4, {==}, A.shift18.le(c, 1114111, hi), {==}))) :
    {_ == (Tree.reify(U32, t), R.Dc{c, 4}) : Array<U32> & R.Dc}
  %Equal.sym(U32, read(t, n, (i + 1 : U32)), S.digit(c, 12n), e1) :
    {(Tree.reify(U32, t), R.dec.n(b0, _, read(t, n, (i + 2 : U32)), read(t, n, (i + 3 : U32)))) == (Tree.reify(U32, t), R.Dc{c, 4}) : Array<U32> & R.Dc}
  %Equal.sym(U32, read(t, n, (i + 2 : U32)), S.digit(c, 6n), e2) :
    {(Tree.reify(U32, t), R.dec.n(b0, S.digit(c, 12n), _, read(t, n, (i + 3 : U32)))) == (Tree.reify(U32, t), R.Dc{c, 4}) : Array<U32> & R.Dc}
  %Equal.sym(U32, read(t, n, (i + 3 : U32)), S.digit(c, 0n), e3) :
    {(Tree.reify(U32, t), R.dec.n(b0, S.digit(c, 12n), S.digit(c, 6n), _)) == (Tree.reify(U32, t), R.Dc{c, 4}) : Array<U32> & R.Dc}
  Equal.cong(R.Dc, Array<U32> & R.Dc, x => (Tree.reify(U32, t), x),
    R.dec.n(b0, S.digit(c, 12n), S.digit(c, 6n), S.digit(c, 0n)), R.Dc{c, 4}, U.decode.four(c, lo, hi))

def head.in(+n: U32, +i: U32, +r: Nat, len: {U32.to_nat(n) == Nat.add(U32.to_nat(i), r) : Nat}, some: N.lt(0n, r)) ->
    {U32.is_lt(i, n) == True{} : Bool}:
  A.u32.lt(i, n,
    (%Equal.sym(Nat, U32.to_nat(n), Nat.add(U32.to_nat(i), r), len) : N.lt(U32.to_nat(i), _)
     %N.add_zero(U32.to_nat(i)) : N.lt(_, Nat.add(U32.to_nat(i), r))
     N.add_lt_add_left(0n, r, U32.to_nat(i), some)))

def offset.in(+n: U32, +i: U32, +k: U32, +r: Nat, len: {U32.to_nat(n) == Nat.add(U32.to_nat(i), r) : Nat}, k_ok: N.lt(U32.to_nat(k), r)) ->
    {U32.is_lt((i + k : U32), n) == True{} : Bool} & {(i + k : U32) == Packed.advance(U32.to_nat(k), i) : U32}:
  +j = (i + k : U32)
  +base = U32.to_nat(i)
  +pos = Nat.add(base, U32.to_nat(k))
  +end = U32.to_nat(n)
  +bound : N.lt(pos, end) = (%Equal.sym(Nat, end, Nat.add(base, r), len) : N.lt(pos, _); N.add_lt_add_left(U32.to_nat(k), r, base, k_ok))
  +fit = N.lt_trans(pos, end, L.pow2(32n), bound, L.u32_to_nat_lt(n))
  +sum = L.u32_add_nat(i, k, fit)
  +reverse = Nat.add(U32.to_nat(k), base)
  +swap = Equal.sym(Nat, reverse, pos, N.add_comm(U32.to_nat(k), base))
  +rev_fit : N.lt(reverse, L.pow2(32n)) = (%swap : N.lt(_, L.pow2(32n)); fit)
  +step = Packed.advance(U32.to_nat(k), i)
  +walk = Packed.advance_nat(U32.to_nat(k), i, L.pow2(32n), N.le_refl(L.pow2(32n)), rev_fit)
  +eq = Equal.trans(Nat, U32.to_nat(j), pos, U32.to_nat(step), sum,
    Equal.trans(Nat, pos, reverse, U32.to_nat(step), swap, Equal.sym(Nat, U32.to_nat(step), reverse, walk)))
  (A.u32.lt(j, n, (%Equal.sym(Nat, U32.to_nat(j), pos, sum) : N.lt(_, end); bound)), L.u32_to_nat_inj(j, step, eq))

def byte.with(+t: Tree.Tree<U32>, +n: U32, +i: U32, +k: U32, +b: U32,
    bounds: {U32.is_lt((i + k : U32), n) == True{} : Bool} & {(i + k : U32) == Packed.advance(U32.to_nat(k), i) : U32},
    seen: {Packed.peek(t, Packed.advance(U32.to_nat(k), i)) == b : U32}) -> {read(t, n, (i + k : U32)) == b : U32}:
  (in, pos) = bounds
  %Equal.sym(U32, read(t, n, (i + k : U32)), Packed.peek(t, (i + k : U32)), read.in(t, n, (i + k : U32), in)) : {_ == b : U32}
  %Equal.sym(U32, (i + k : U32), Packed.advance(U32.to_nat(k), i), pos) : {Packed.peek(t, _) == b : U32}
  seen

def byte.at(+t: Tree.Tree<U32>, +n: U32, +i: U32, +k: U32, +r: Nat, +b: U32,
    len: {U32.to_nat(n) == Nat.add(U32.to_nat(i), r) : Nat}, k_ok: N.lt(U32.to_nat(k), r),
    seen: {Packed.peek(t, Packed.advance(U32.to_nat(k), i)) == b : U32}) -> {read(t, n, (i + k : U32)) == b : U32}:
  byte.with(t, n, i, k, b, offset.in(n, i, k, r, len, k_ok), seen)

def reads.one(+t: Tree.Tree<U32>, +n: U32, +i: U32, +c: U32, +rest: String,
    valid: {U32.is_lt(c, 128) == True{} : Bool},
    len: {U32.to_nat(n) == Nat.add(U32.to_nat(i), String.length(S.one(c, rest))) : Nat},
    data: Packed.Reads(S.one(c, rest), t, i)) ->
    {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), R.Dc{c, 1}) : Array<U32> & R.Dc}:
  (e0, _) = data
  ascii(t, n, i, c, valid, head.in(n, i, String.length(S.one(c, rest)), len, {==}), e0)

def reads.two(+t: Tree.Tree<U32>, +n: U32, +i: U32, +c: U32, +rest: String,
    lo: {U32.is_le(128, c) == True{} : Bool}, hi: {U32.is_le(c, 2047) == True{} : Bool},
    +len: {U32.to_nat(n) == Nat.add(U32.to_nat(i), String.length(S.two(c, rest))) : Nat},
    data: Packed.Reads(S.two(c, rest), t, i)) ->
    {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), R.Dc{c, 2}) : Array<U32> & R.Dc}:
  (e0, (e1, _)) = data
  +r = String.length(S.two(c, rest))
  two(t, n, i, c, lo, hi, head.in(n, i, r, len, {==}), e0, byte.at(t, n, i, 1, r, S.digit(c, 0n), len, {==}, e1))

def reads.three(+t: Tree.Tree<U32>, +n: U32, +i: U32, +c: U32, +rest: String,
    lo: {U32.is_le(2048, c) == True{} : Bool}, hi: {U32.is_le(c, 65535) == True{} : Bool},
    sc: {U32.is_le(c, 55295) || U32.is_le(57344, c) == True{} : Bool},
    +len: {U32.to_nat(n) == Nat.add(U32.to_nat(i), String.length(S.three(c, rest))) : Nat},
    data: Packed.Reads(S.three(c, rest), t, i)) ->
    {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), R.Dc{c, 3}) : Array<U32> & R.Dc}:
  (e0, (e1, (e2, _))) = data
  +r = String.length(S.three(c, rest))
  three(t, n, i, c, lo, hi, sc, head.in(n, i, r, len, {==}), e0, byte.at(t, n, i, 1, r, S.digit(c, 6n), len, {==}, e1), byte.at(t, n, i, 2, r, S.digit(c, 0n), len, {==}, e2))

def reads.four(+t: Tree.Tree<U32>, +n: U32, +i: U32, +c: U32, +rest: String,
    lo: {U32.is_le(65536, c) == True{} : Bool}, hi: {U32.is_le(c, 1114111) == True{} : Bool},
    +len: {U32.to_nat(n) == Nat.add(U32.to_nat(i), String.length(S.four(c, rest))) : Nat},
    data: Packed.Reads(S.four(c, rest), t, i)) ->
    {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), R.Dc{c, 4}) : Array<U32> & R.Dc}:
  (e0, (e1, (e2, (e3, _)))) = data
  +r = String.length(S.four(c, rest))
  four(t, n, i, c, lo, hi, head.in(n, i, r, len, {==}), e0, byte.at(t, n, i, 1, r, S.digit(c, 12n), len, {==}, e1),
    byte.at(t, n, i, 2, r, S.digit(c, 6n), len, {==}, e2), byte.at(t, n, i, 3, r, S.digit(c, 0n), len, {==}, e3))

def choose.three(small: Bool, +t: Tree.Tree<U32>, +n: U32, +i: U32, +c: U32, +rest: String,
    lo: {U32.is_le(2048, c) == True{} : Bool}, eq: {U32.is_lt(c, 65536) == small : Bool}, valid: S.scalar(c),
    len: {U32.to_nat(n) == Nat.add(U32.to_nat(i), String.length(S.point.three(small, c, rest))) : Nat},
    data: Packed.Reads(S.point.three(small, c, rest), t, i)) ->
    {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), R.Dc{c, Bool.pick(U32, small, 3, 4)}) : Array<U32> & R.Dc}:
  match small:
    case True{}:
      (hi, sc) = valid
      reads.three(t, n, i, c, rest, lo, A.lt.prev(c, 65536, 65535, {==}, {==}, eq), sc, len, data)
    case False{}:
      (hi, sc) = valid
      reads.four(t, n, i, c, rest, A.not.lt.le(c, 65536, eq), hi, len, data)

def choose.two(+small: Bool, +t: Tree.Tree<U32>, +n: U32, +i: U32, +c: U32, +rest: String,
    lo: {U32.is_le(128, c) == True{} : Bool}, eq: {U32.is_lt(c, 2048) == small : Bool}, valid: S.scalar(c),
    len: {U32.to_nat(n) == Nat.add(U32.to_nat(i), String.length(S.point.two(small, c, rest))) : Nat},
    data: Packed.Reads(S.point.two(small, c, rest), t, i)) ->
    {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), R.Dc{c, Bool.pick(U32, small, 2, Bool.pick(U32, U32.is_lt(c, 65536), 3, 4))}) : Array<U32> & R.Dc}:
  match small:
    case True{}:
      reads.two(t, n, i, c, rest, lo, A.lt.prev(c, 2048, 2047, {==}, {==}, eq), len, data)
    case False{}:
      choose.three(U32.is_lt(c, 65536), t, n, i, c, rest, A.not.lt.le(c, 2048, eq), {==}, valid, len, data)

def choose.one(+ascii: Bool, +t: Tree.Tree<U32>, +n: U32, +i: U32, +c: U32, +rest: String,
    eq: {U32.is_lt(c, 128) == ascii : Bool}, valid: S.scalar(c),
    len: {U32.to_nat(n) == Nat.add(U32.to_nat(i), String.length(S.point(ascii, c, rest))) : Nat},
    data: Packed.Reads(S.point(ascii, c, rest), t, i)) ->
    {R.dec(Tree.reify(U32, t), n, i) ==
      (Tree.reify(U32, t), R.Dc{c, Bool.pick(U32, ascii, 1, Bool.pick(U32, U32.is_lt(c, 2048), 2, Bool.pick(U32, U32.is_lt(c, 65536), 3, 4)))}) : Array<U32> & R.Dc}:
  match ascii:
    case True{}:
      reads.one(t, n, i, c, rest, eq, len, data)
    case False{}:
      choose.two(U32.is_lt(c, 2048), t, n, i, c, rest, A.not.lt.le(c, 128, eq), {==}, valid, len, data)

def scalar(+t: Tree.Tree<U32>, +n: U32, +i: U32, +c: U32, +rest: String, valid: S.scalar(c),
    len: {U32.to_nat(n) == Nat.add(U32.to_nat(i), String.length(S.point(U32.is_lt(c, 128), c, rest))) : Nat},
    data: Packed.Reads(S.point(U32.is_lt(c, 128), c, rest), t, i)) ->
    {R.dec(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), R.Dc{c, R.u8w(c)}) : Array<U32> & R.Dc}:
  choose.one(U32.is_lt(c, 128), t, n, i, c, rest, {==}, valid, len, data)

def out_of_bounds(-a: Array<U32>, +n: U32, +i: U32, h: {U32.is_lt(i, n) == False{} : Bool}) ->
    {R.dec(a, n, i) == (a, R.DEnd{}) : Array<U32> & R.Dc}:
  %Equal.sym(Bool, U32.is_lt(i, n), False{}, h) : {R.dec.if(_, a, n, i) == (a, R.DEnd{}) : Array<U32> & R.Dc}
  {==}
