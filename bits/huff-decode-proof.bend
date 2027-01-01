import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-look-proof.bend as Look
import ./writer-proof.bend as W
import ./huff-pack-proof.bend as Pack
import ./huff-assign-proof.bend as Assign

def keep_order(b: Bool, +left: Nat) -> {B.read.left(Some{b}, b, left) == left : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def order(start: Bool, msb: Bool) -> Maybe<&2, Bool>:
  match start:
    case True{}:
      None{}
    case False{}:
      Some{msb}

def aligned(start: Bool, +msb: Bool, +left: Nat) -> {B.read.left(order(start, msb), msb, left) == left : Nat}:
  match start:
    case True{}:
      {==}
    case False{}:
      keep_order(msb, left)

def hit(+msb: Bool, +max: U32, +total: Nat, +left: Nat, +last: Maybe<&2, Bool>, +buf: A.Tree, +t: A.Tree, +sub: A.Tree, +e: U32,
    +len: U32, +sym: U32, hl: {U32.and(e, 31) == len : U32}, hs: {U32.shrn(e, 5n) == sym : U32}, nz: {U32.is_ne(len, 0) == True{} : Bool}, fits: N.le(U32.to_nat(len), left)) ->
    {B.decode.hit(msb, max, total, left, left, last, A.build(buf), A.build(sub), (A.build(t), e)) ==
      (B.Huff{msb, max, A.build(t), A.build(sub)}, B.Reader{A.build(buf), total, Nat.sub(left, U32.to_nat(len)), Some{msb}}, Some{sym}) : B.Huff & B.Reader & Maybe<&2, U32>}:
  %Equal.sym(U32, U32.and(e, 31), len, hl) :
    {(B.Huff{msb, max, A.build(t), A.build(sub)},
      B.Reader{A.build(buf), total, Bool.pick(Nat, Bool.and(U32.is_ne(_, 0), Nat.is_le(U32.to_nat(_), left)), Nat.sub(left, U32.to_nat(_)), left),
        Bool.pick(Maybe<&2, Bool>, Bool.and(U32.is_ne(_, 0), Nat.is_le(U32.to_nat(_), left)), Some{msb}, last)},
      Bool.pick(Maybe<&2, U32>, Bool.and(U32.is_ne(_, 0), Nat.is_le(U32.to_nat(_), left)), Some{U32.shrn(e, 5n)}, None{})) ==
      (B.Huff{msb, max, A.build(t), A.build(sub)}, B.Reader{A.build(buf), total, Nat.sub(left, U32.to_nat(len)), Some{msb}}, Some{sym}) : B.Huff & B.Reader & Maybe<&2, U32>}
  +ok : {Bool.and(U32.is_ne(len, 0), Nat.is_le(U32.to_nat(len), left)) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_ne(len, 0), True{}, nz) : {Bool.and(_, Nat.is_le(U32.to_nat(len), left)) == True{} : Bool}; fits)
  %Equal.sym(Bool, Bool.and(U32.is_ne(len, 0), Nat.is_le(U32.to_nat(len), left)), True{}, ok) :
    {(B.Huff{msb, max, A.build(t), A.build(sub)},
      B.Reader{A.build(buf), total, Bool.pick(Nat, _, Nat.sub(left, U32.to_nat(len)), left), Bool.pick(Maybe<&2, Bool>, _, Some{msb}, last)},
      Bool.pick(Maybe<&2, U32>, _, Some{U32.shrn(e, 5n)}, None{})) ==
      (B.Huff{msb, max, A.build(t), A.build(sub)}, B.Reader{A.build(buf), total, Nat.sub(left, U32.to_nat(len)), Some{msb}}, Some{sym}) : B.Huff & B.Reader & Maybe<&2, U32>}
  Equal.cong(U32, B.Huff & B.Reader & Maybe<&2, U32>, s =>
    (B.Huff{msb, max, A.build(t), A.build(sub)}, B.Reader{A.build(buf), total, Nat.sub(left, U32.to_nat(len)), Some{msb}}, Some{s}), U32.shrn(e, 5n), sym, hs)

def decode(+start: Bool, +msb: Bool, +max: U32, +total: Nat, +left: Nat, +buf: A.Tree, +t: A.Tree, +sub: A.Tree,
    +len: U32, +sym: U32,
    hl: {U32.and(Look.entry(msb, max, W.window(msb, buf, Nat.sub(total, left)), t, sub), 31) == len : U32},
    hs: {U32.shrn(Look.entry(msb, max, W.window(msb, buf, Nat.sub(total, left)), t, sub), 5n) == sym : U32},
    nz: {U32.is_ne(len, 0) == True{} : Bool}, fits: N.le(U32.to_nat(len), left)) ->
    {B.Huff.decode(B.Huff{msb, max, A.build(t), A.build(sub)}, B.Reader{A.build(buf), total, left, order(start, msb)}) ==
      (B.Huff{msb, max, A.build(t), A.build(sub)}, B.Reader{A.build(buf), total, Nat.sub(left, U32.to_nat(len)), Some{msb}}, Some{sym}) : B.Huff & B.Reader & Maybe<&2, U32>}:
  +p = Nat.sub(total, left)
  +w = W.window(msb, buf, p)
  +e = Look.entry(msb, max, w, t, sub)
  +last = order(start, msb)
  %Equal.sym(Nat, B.read.left(last, msb, left), left, aligned(start, msb, left)) :
    {B.decode.look(msb, max, total, _, left, last, A.build(t), A.build(sub), B.win(msb, A.build(buf), Nat.sub(total, _))) ==
      (B.Huff{msb, max, A.build(t), A.build(sub)}, B.Reader{A.build(buf), total, Nat.sub(left, U32.to_nat(len)), Some{msb}}, Some{sym}) : B.Huff & B.Reader & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, B.win(msb, A.build(buf), p), (A.build(buf), w), W.window_bridge(msb, buf, p)) :
    {B.decode.look(msb, max, total, left, left, last, A.build(t), A.build(sub), _) ==
      (B.Huff{msb, max, A.build(t), A.build(sub)}, B.Reader{A.build(buf), total, Nat.sub(left, U32.to_nat(len)), Some{msb}}, Some{sym}) : B.Huff & B.Reader & Maybe<&2, U32>}
  %Equal.sym(B.Huff & B.Reader & Maybe<&2, U32>, B.decode.look(msb, max, total, left, left, last, A.build(t), A.build(sub), (A.build(buf), w)),
    B.decode.hit(msb, max, total, left, left, last, A.build(buf), A.build(sub), (A.build(t), e)), Look.look(msb, max, total, left, left, last, w, A.build(buf), t, sub)) :
    {_ == (B.Huff{msb, max, A.build(t), A.build(sub)}, B.Reader{A.build(buf), total, Nat.sub(left, U32.to_nat(len)), Some{msb}}, Some{sym}) : B.Huff & B.Reader & Maybe<&2, U32>}
  hit(msb, max, total, left, last, buf, t, sub, e, len, sym, hl, hs, nz, fits)

def packed(+start: Bool, +msb: Bool, +max: U32, +total: Nat, +left: Nat, +buf: A.Tree, +t: A.Tree, +sub: A.Tree, +len: U32, +sym: U32,
    +entry: {Look.entry(msb, max, W.window(msb, buf, Nat.sub(total, left)), t, sub) == Assign.pack(sym, len) : U32},
    +width: N.lt(U32.to_nat(len), 32n), symbol_fit: {U32.and(sym, B.mask(27)) == sym : U32}, nz: {U32.is_ne(len, 0) == True{} : Bool}, fits: N.le(U32.to_nat(len), left)) ->
    {B.Huff.decode(B.Huff{msb, max, A.build(t), A.build(sub)}, B.Reader{A.build(buf), total, left, order(start, msb)}) ==
      (B.Huff{msb, max, A.build(t), A.build(sub)}, B.Reader{A.build(buf), total, Nat.sub(left, U32.to_nat(len)), Some{msb}}, Some{sym}) : B.Huff & B.Reader & Maybe<&2, U32>}:
  +e = Look.entry(msb, max, W.window(msb, buf, Nat.sub(total, left)), t, sub)
  decode(start, msb, max, total, left, buf, t, sub, len, sym,
    (%Equal.sym(U32, e, Assign.pack(sym, len), entry) : {U32.and(_, 31) == len : U32}; Pack.length(sym, len, width)),
    (%Equal.sym(U32, e, Assign.pack(sym, len), entry) : {U32.shrn(_, 5n) == sym : U32}; Pack.symbol(sym, len, symbol_fit, width)),
    nz, fits)
