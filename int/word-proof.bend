import Base
import ./word-model.bend as M
import ./word-laws.bend as WL
import ./LAWS.bend as Laws
import ../lemmas/lemmas.bend as Lemmas

# Wrapping sums and products of the bit-list model, and its order.
def wrapped(~op: Nat -> Nat -> Nat,
  +x: Nat, +y: Nat, +z: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat,
  ex: {x == a : Nat}, ey: {y == b : Nat}, ez: {z == c : Nat},
  h: {c == Nat.mod(op(a, b), m) : Nat}) -> {z == Nat.mod(op(x, y), m) : Nat}:
  %Equal.sym(Nat, x, a, ex) : {z == Nat.mod(op(_, y), m) : Nat}
  %Equal.sym(Nat, y, b, ey) : {z == Nat.mod(op(a, _), m) : Nat}
  %Equal.sym(Nat, z, c, ez) : {_ == Nat.mod(op(a, b), m) : Nat}
  h

def WL.u64_add_nat(a, b):
  match a b:
    case M.U64{+x} M.U64{+y}:
      wrapped(~Nat.add, M.U64.to_nat(M.U64{x}), M.U64.to_nat(M.U64{y}),
        M.U64.to_nat(M.U64.add(M.U64{x}, M.U64{y})),
        Word.to_nat(64n, x), Word.to_nat(64n, y), Word.to_nat(64n, Word.add(64n, x, y)),
        Lemmas.pow2(64n), {==}, {==}, {==}, Lemmas.word_add_mod(64n, x, y))

def WL.u64_mul_nat(a, b):
  match a b:
    case M.U64{+x} M.U64{+y}:
      wrapped(~(a => b => Nat.mul(a, b)), M.U64.to_nat(M.U64{x}), M.U64.to_nat(M.U64{y}),
        M.U64.to_nat(M.U64.mul(M.U64{x}, M.U64{y})),
        Word.to_nat(64n, x), Word.to_nat(64n, y), Word.to_nat(64n, Word.mul(64n, x, y)),
        Lemmas.pow2(64n), {==}, {==}, {==}, Lemmas.word_mul_mod(64n, x, y))

def WL.i64_add_residue(a, b):
  match a b:
    case M.I64{+x} M.I64{+y}:
      wrapped(~Nat.add, WL.i64_residue(M.I64{x}), WL.i64_residue(M.I64{y}),
        WL.i64_residue(M.I64.add(M.I64{x}, M.I64{y})),
        Word.to_nat(64n, x), Word.to_nat(64n, y), Word.to_nat(64n, Word.add(64n, x, y)),
        Lemmas.pow2(64n), {==}, {==}, {==}, Lemmas.word_add_mod(64n, x, y))

def WL.i64_mul_residue(a, b):
  match a b:
    case M.I64{+x} M.I64{+y}:
      wrapped(~(a => b => Nat.mul(a, b)), WL.i64_residue(M.I64{x}), WL.i64_residue(M.I64{y}),
        WL.i64_residue(M.I64.mul(M.I64{x}, M.I64{y})),
        Word.to_nat(64n, x), Word.to_nat(64n, y), Word.to_nat(64n, Word.mul(64n, x, y)),
        Lemmas.pow2(64n), {==}, {==}, {==}, Lemmas.word_mul_mod(64n, x, y))

def xor_false(h: Bool) -> {Bool.xor(h, False{}) == h : Bool}:
  match h:
    case False{}:
      {==}
    case True{}:
      {==}

def xor_sign.low(+p: Nat, +h: Bool, +t: Word(1n+p)) ->
  {Word.to_nat(1n+(1n+p), WCon{Bool.xor(h, False{}), t}) ==
    Lemmas.bit(h, Word.to_nat(1n+p, t)) : Nat}:
  %Equal.sym(Bool, Bool.xor(h, False{}), h, xor_false(h)) :
    {Word.to_nat(1n+(1n+p), WCon{_, t}) == Lemmas.bit(h, Word.to_nat(1n+p, t)) : Nat}
  Equal.sym(Nat, Lemmas.bit(h, Word.to_nat(1n+p, t)),
    Word.to_nat(2n+p, WCon{h, t}), Lemmas.to_nat_con(1n+p, h, t))

def xor_sign(+n: Nat, +w: Word(1n+n)) ->
  {Word.to_nat(1n+n, Word.xor(1n+n, w, M.Int.min(1n+n, True{}))) == Laws.signed_rank(n, w) : Nat}:
  match n w:
    case 0n WCon{False{}, WNil{}}:
      {==}
    case 0n WCon{True{}, WNil{}}:
      {==}
    case 1n+ +p WCon{+h, +t}:
      Equal.trans(Nat,
        Word.to_nat(1n+(1n+p), WCon{Bool.xor(h, False{}), Word.xor(1n+p, t, M.Int.min(1n+p, True{}))}),
        Lemmas.bit(h, Word.to_nat(1n+p, Word.xor(1n+p, t, M.Int.min(1n+p, True{})))),
        Lemmas.bit(h, Laws.signed_rank(p, t)),
        xor_sign.low(p, h, Word.xor(1n+p, t, M.Int.min(1n+p, True{}))),
        Equal.cong(Nat, Nat, r => Lemmas.bit(h, r),
          Word.to_nat(1n+p, Word.xor(1n+p, t, M.Int.min(1n+p, True{}))),
          Laws.signed_rank(p, t), xor_sign(p, t)))

def word_cmp_signed(+n: Nat, +x: Word(1n+n), +y: Word(1n+n)) ->
  {M.Int.cmp(1n+n, True{}, x, y) == Nat.cmp(Laws.signed_rank(n, x), Laws.signed_rank(n, y)) : Cmp}:
  %xor_sign(n, x) : {M.Int.cmp(1n+n, True{}, x, y) == Nat.cmp(_, Laws.signed_rank(n, y)) : Cmp}
  %xor_sign(n, y) : {M.Int.cmp(1n+n, True{}, x, y) ==
    Nat.cmp(Word.to_nat(1n+n, Word.xor(1n+n, x, M.Int.min(1n+n, True{}))), _) : Cmp}
  Lemmas.word_cmp_nat(1n+n, Word.xor(1n+n, x, M.Int.min(1n+n, True{})),
    Word.xor(1n+n, y, M.Int.min(1n+n, True{})))

def WL.i64_cmp_int(a, b):
  match a b:
    case M.I64{x} M.I64{y}:
      word_cmp_signed(63n, x, y)

def WL.u64_cmp_nat(a, b):
  match a b:
    case M.U64{x} M.U64{y}:
      Lemmas.word_cmp_nat(64n, x, y)
