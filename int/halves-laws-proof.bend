import Base
import ./int.bend as Int
import ./word-model.bend as M
import ./word-laws.bend as WL
import ./LAWS.bend as Laws
import ./append-proof.bend as A
import ./halves-proof.bend as H
import ./halves-shift-proof.bend as Shift
import ./halves-mul-proof.bend as Mul
import ./halves-ops-proof.bend as O
import ./halves-text-proof.bend as T
import ./sub-proof.bend as Sub
import ./div-proof.bend as Div
import ./divs-proof.bend as DivS
import ./muls-proof.bend as MulS
import ./radixw-proof.bend as RadixW
import ./word-proof.bend as WordProof
import ../lemmas/lemmas.bend as L

# The 64-bit laws, carried from the bit-list model to the two halves.
def low_word(k: Nat, -m: Nat, w: Word(Nat.add(k, m))) -> Word(k):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      match w:
        case WCon{b, t}:
          WCon{b, low_word(p, m, t)}

def high_word(k: Nat, -m: Nat, w: Word(Nat.add(k, m))) -> Word(m):
  match k:
    case 0n:
      w
    case 1n+p:
      match w:
        case WCon{b, t}:
          high_word(p, m, t)

def low_append(k: Nat, +m: Nat, a: Word(k), +b: Word(m)) -> {low_word(k, m, A.append(k, m, a, b)) == a : Word(k)}:
  match k a:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{+x, +t}:
      A.con(p, x, low_word(p, m, A.append(p, m, t, b)), t, low_append(p, m, t, b))

def high_append(k: Nat, +m: Nat, a: Word(k), +b: Word(m)) -> {high_word(k, m, A.append(k, m, a, b)) == b : Word(m)}:
  match k a:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{x, +t}:
      high_append(p, m, t, b)

def halves(+w: Word(64n)) -> Int.W64:
  Int.W64{U32{high_word(32n, 32n, w)}, U32{low_word(32n, 32n, w)}}

def halves_word(w: Int.W64) -> {halves(H.word(w)) == w : Int.W64}:
  match w:
    case Int.W64{U32{+h}, U32{+l}}:
      %Equal.sym(Word(32n), high_word(32n, 32n, A.append(32n, 32n, l, h)), h, high_append(32n, 32n, l, h)) :
        {Int.W64{U32{_}, U32{low_word(32n, 32n, A.append(32n, 32n, l, h))}} == Int.W64{U32{h}, U32{l}} : Int.W64}
      %Equal.sym(Word(32n), low_word(32n, 32n, A.append(32n, 32n, l, h)), l, low_append(32n, 32n, l, h)) :
        {Int.W64{U32{h}, U32{_}} == Int.W64{U32{h}, U32{l}} : Int.W64}
      {==}

# The rank of a value is the rank of its high half, then its low half.
def xor_zero(n: Nat, w: Word(n)) -> {Word.xor(n, w, Word.zero(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{False{}, +t}:
      A.con(p, False{}, Word.xor(p, t, Word.zero(p)), t, xor_zero(p, t))
    case 1n+ +p WCon{True{}, +t}:
      A.con(p, True{}, Word.xor(p, t, Word.zero(p)), t, xor_zero(p, t))

def rank_halves(+h: Word(32n), +l: Word(32n)) ->
  {Int.W64.to_nat(Int.W64.xor(Int.W64{U32{h}, U32{l}}, Int.W64.min(True{}))) == Laws.i64_rank(Int.I64{Int.W64{U32{h}, U32{l}}}) : Nat}:
  %WordProof.xor_sign(31n, h) :
    {Int.W64.to_nat(Int.W64.xor(Int.W64{U32{h}, U32{l}}, Int.W64.min(True{}))) == Nat.add(Word.to_nat(32n, l), Int.W64.scale(32n, _)) : Nat}
  %Equal.sym(Word(32n), Word.xor(32n, l, Word.zero(32n)), l, xor_zero(32n, l)) :
    {Nat.add(Word.to_nat(32n, _), Int.W64.scale(32n, Word.to_nat(32n, Word.xor(32n, h, M.Int.min(32n, True{}))))) ==
      Nat.add(Word.to_nat(32n, l), Int.W64.scale(32n, Word.to_nat(32n, Word.xor(32n, h, M.Int.min(32n, True{}))))) : Nat}
  {==}

def rank(w: Int.W64) -> {WL.i64_rank(M.I64{H.word(w)}) == Laws.i64_rank(Int.I64{w}) : Nat}:
  match w:
    case Int.W64{U32{+h}, U32{+l}}:
      +v = {Int.W64{U32{h}, U32{l}} : Int.W64}
      +m = Int.W64.min(True{})
      Equal.trans(Nat, Laws.signed_rank(63n, H.word(v)), Int.W64.to_nat(Int.W64.xor(v, m)), Laws.i64_rank(Int.I64{v}),
        (%WordProof.xor_sign(63n, H.word(v)) : {_ == Int.W64.to_nat(Int.W64.xor(v, m)) : Nat}
        %H.ref_xor(v, m) : {Word.to_nat(64n, _) == Int.W64.to_nat(Int.W64.xor(v, m)) : Nat}
        Equal.sym(Nat, Int.W64.to_nat(Int.W64.xor(v, m)), Word.to_nat(64n, H.word(Int.W64.xor(v, m))), Shift.ref_to_nat(Int.W64.xor(v, m)))),
        rank_halves(h, l))

def value(+w: Int.W64) -> {Word.to_nat(64n, H.word(w)) == Int.W64.to_nat(w) : Nat}:
  Equal.sym(Nat, Int.W64.to_nat(w), Word.to_nat(64n, H.word(w)), Shift.ref_to_nat(w))

# The value of a result: r computes the model's word o.
def value_of(+r: Int.W64, +o: Word(64n), e: {H.word(r) == o : Word(64n)}) -> {Word.to_nat(64n, o) == Int.W64.to_nat(r) : Nat}:
  %e : {Word.to_nat(64n, _) == Int.W64.to_nat(r) : Nat}
  value(r)

def rank_of(+r: Int.W64, +o: Word(64n), e: {H.word(r) == o : Word(64n)}) -> {WL.i64_rank(M.I64{o}) == Laws.i64_rank(Int.I64{r}) : Nat}:
  %e : {WL.i64_rank(M.I64{_}) == Laws.i64_rank(Int.I64{r}) : Nat}
  rank(r)

# Transports for a law of two operands: x, y and z are the model's values.
def sum(+x: Nat, +y: Nat, +z: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat, ex: {x == a : Nat}, ey: {y == b : Nat}, ez: {z == c : Nat},
  h: {z == Nat.mod(Nat.add(x, y), m) : Nat}) -> {c == Nat.mod(Nat.add(a, b), m) : Nat}:
  %ez : {_ == Nat.mod(Nat.add(a, b), m) : Nat}
  %ex : {z == Nat.mod(Nat.add(_, b), m) : Nat}
  %ey : {z == Nat.mod(Nat.add(x, _), m) : Nat}
  h

def prod(+x: Nat, +y: Nat, +z: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat, ex: {x == a : Nat}, ey: {y == b : Nat}, ez: {z == c : Nat},
  h: {z == Nat.mod(Nat.mul(x, y), m) : Nat}) -> {c == Nat.mod(Nat.mul(a, b), m) : Nat}:
  %ez : {_ == Nat.mod(Nat.mul(a, b), m) : Nat}
  %ex : {z == Nat.mod(Nat.mul(_, b), m) : Nat}
  %ey : {z == Nat.mod(Nat.mul(x, _), m) : Nat}
  h

def diff(+x: Nat, +y: Nat, +z: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat, ex: {x == a : Nat}, ey: {y == b : Nat}, ez: {z == c : Nat},
  h: {z == Laws.wrap_sub(x, y, m) : Nat}) -> {c == Laws.wrap_sub(a, b, m) : Nat}:
  %ez : {_ == Laws.wrap_sub(a, b, m) : Nat}
  %ex : {z == Laws.wrap_sub(_, b, m) : Nat}
  %ey : {z == Laws.wrap_sub(x, _, m) : Nat}
  h

def quot(+x: Nat, +y: Nat, +z: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat, ex: {x == a : Nat}, ey: {y == b : Nat}, ez: {z == c : Nat},
  h: {z == Nat.div(x, y) : Nat}) -> {c == Nat.div(a, b) : Nat}:
  %ez : {_ == Nat.div(a, b) : Nat}
  %ex : {z == Nat.div(_, b) : Nat}
  %ey : {z == Nat.div(x, _) : Nat}
  h

def rest(+x: Nat, +y: Nat, +z: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat, ex: {x == a : Nat}, ey: {y == b : Nat}, ez: {z == c : Nat},
  h: {z == Nat.mod(x, y) : Nat}) -> {c == Nat.mod(a, b) : Nat}:
  %ez : {_ == Nat.mod(a, b) : Nat}
  %ex : {z == Nat.mod(_, b) : Nat}
  %ey : {z == Nat.mod(x, _) : Nat}
  h

def squot(+x: Nat, +y: Nat, +z: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat, ex: {x == a : Nat}, ey: {y == b : Nat}, ez: {z == c : Nat},
  h: {z == Laws.quot_rank(x, y, m) : Nat}) -> {c == Laws.quot_rank(a, b, m) : Nat}:
  %ez : {_ == Laws.quot_rank(a, b, m) : Nat}
  %ex : {z == Laws.quot_rank(_, b, m) : Nat}
  %ey : {z == Laws.quot_rank(x, _, m) : Nat}
  h

def srest(+x: Nat, +y: Nat, +z: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat, ex: {x == a : Nat}, ey: {y == b : Nat}, ez: {z == c : Nat},
  h: {z == Laws.rem_rank(x, y, m) : Nat}) -> {c == Laws.rem_rank(a, b, m) : Nat}:
  %ez : {_ == Laws.rem_rank(a, b, m) : Nat}
  %ex : {z == Laws.rem_rank(_, b, m) : Nat}
  %ey : {z == Laws.rem_rank(x, _, m) : Nat}
  h

def Laws.u64_add_nat(a, b):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      sum(M.U64.to_nat(M.U64{H.word(x)}), M.U64.to_nat(M.U64{H.word(y)}), M.U64.to_nat(M.U64.add(M.U64{H.word(x)}, M.U64{H.word(y)})), Int.U64.to_nat(Int.U64{x}), Int.U64.to_nat(Int.U64{y}), Int.U64.to_nat(Int.U64.add(Int.U64{x}, Int.U64{y})),
        L.pow2(64n), value(x), value(y), value_of(Int.W64.add(x, y), Word.add(64n, H.word(x), H.word(y)), H.ref_add(x, y)), WL.u64_add_nat(M.U64{H.word(x)}, M.U64{H.word(y)}))

def Laws.u64_mul_nat(a, b):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      prod(M.U64.to_nat(M.U64{H.word(x)}), M.U64.to_nat(M.U64{H.word(y)}), M.U64.to_nat(M.U64.mul(M.U64{H.word(x)}, M.U64{H.word(y)})), Int.U64.to_nat(Int.U64{x}), Int.U64.to_nat(Int.U64{y}), Int.U64.to_nat(Int.U64.mul(Int.U64{x}, Int.U64{y})),
        L.pow2(64n), value(x), value(y), value_of(Int.W64.mul(x, y), Word.mul(64n, H.word(x), H.word(y)), Mul.ref_mul(x, y)), WL.u64_mul_nat(M.U64{H.word(x)}, M.U64{H.word(y)}))

def Laws.u64_sub_residue(a, b):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      diff(M.U64.to_nat(M.U64{H.word(x)}), M.U64.to_nat(M.U64{H.word(y)}), M.U64.to_nat(M.U64.sub(M.U64{H.word(x)}, M.U64{H.word(y)})), Int.U64.to_nat(Int.U64{x}), Int.U64.to_nat(Int.U64{y}), Int.U64.to_nat(Int.U64.sub(Int.U64{x}, Int.U64{y})),
        L.pow2(64n), value(x), value(y), value_of(Int.W64.sub(x, y), Word.sub(64n, H.word(x), H.word(y)), H.ref_sub(x, y)), WL.u64_sub_residue(M.U64{H.word(x)}, M.U64{H.word(y)}))

def Laws.i64_add_residue(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      sum(WL.i64_residue(M.I64{H.word(x)}), WL.i64_residue(M.I64{H.word(y)}), WL.i64_residue(M.I64.add(M.I64{H.word(x)}, M.I64{H.word(y)})), Laws.i64_residue(Int.I64{x}), Laws.i64_residue(Int.I64{y}), Laws.i64_residue(Int.I64.add(Int.I64{x}, Int.I64{y})),
        L.pow2(64n), value(x), value(y), value_of(Int.W64.add(x, y), Word.add(64n, H.word(x), H.word(y)), H.ref_add(x, y)), WL.i64_add_residue(M.I64{H.word(x)}, M.I64{H.word(y)}))

def Laws.i64_mul_residue(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      prod(WL.i64_residue(M.I64{H.word(x)}), WL.i64_residue(M.I64{H.word(y)}), WL.i64_residue(M.I64.mul(M.I64{H.word(x)}, M.I64{H.word(y)})), Laws.i64_residue(Int.I64{x}), Laws.i64_residue(Int.I64{y}), Laws.i64_residue(Int.I64.mul(Int.I64{x}, Int.I64{y})),
        L.pow2(64n), value(x), value(y), value_of(Int.W64.mul(x, y), Word.mul(64n, H.word(x), H.word(y)), Mul.ref_mul(x, y)), WL.i64_mul_residue(M.I64{H.word(x)}, M.I64{H.word(y)}))

def Laws.i64_sub_residue(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      diff(WL.i64_residue(M.I64{H.word(x)}), WL.i64_residue(M.I64{H.word(y)}), WL.i64_residue(M.I64.sub(M.I64{H.word(x)}, M.I64{H.word(y)})), Laws.i64_residue(Int.I64{x}), Laws.i64_residue(Int.I64{y}), Laws.i64_residue(Int.I64.sub(Int.I64{x}, Int.I64{y})),
        L.pow2(64n), value(x), value(y), value_of(Int.W64.sub(x, y), Word.sub(64n, H.word(x), H.word(y)), H.ref_sub(x, y)), WL.i64_sub_residue(M.I64{H.word(x)}, M.I64{H.word(y)}))

def u64_divmod_nat_go(+x: Int.W64, +y: Int.W64, +m: Nat, h: {Word.to_nat(64n, M.Int.div(64n, False{}, H.word(x), H.word(y))) == Nat.div(Word.to_nat(64n, H.word(x)), Word.to_nat(64n, H.word(y))) : Nat} &
  {Word.to_nat(64n, M.Int.mod(64n, False{}, H.word(x), H.word(y))) == Nat.mod(Word.to_nat(64n, H.word(x)), Word.to_nat(64n, H.word(y))) : Nat}) ->
  {Int.W64.to_nat(Int.W64.div(False{}, x, y)) == Nat.div(Int.W64.to_nat(x), Int.W64.to_nat(y)) : Nat} &
  {Int.W64.to_nat(Int.W64.mod(False{}, x, y)) == Nat.mod(Int.W64.to_nat(x), Int.W64.to_nat(y)) : Nat}:
  (hd, hm) = h
  (quot(Word.to_nat(64n, H.word(x)), Word.to_nat(64n, H.word(y)), Word.to_nat(64n, M.Int.div(64n, False{}, H.word(x), H.word(y))), Int.W64.to_nat(x), Int.W64.to_nat(y), Int.W64.to_nat(Int.W64.div(False{}, x, y)), m,
        value(x), value(y), value_of(Int.W64.div(False{}, x, y), M.Int.div(64n, False{}, H.word(x), H.word(y)), O.ref_div(False{}, x, y)), hd),
   rest(Word.to_nat(64n, H.word(x)), Word.to_nat(64n, H.word(y)), Word.to_nat(64n, M.Int.mod(64n, False{}, H.word(x), H.word(y))), Int.W64.to_nat(x), Int.W64.to_nat(y), Int.W64.to_nat(Int.W64.mod(False{}, x, y)), m,
        value(x), value(y), value_of(Int.W64.mod(False{}, x, y), M.Int.mod(64n, False{}, H.word(x), H.word(y)), O.ref_mod(False{}, x, y)), hm))

def Laws.u64_divmod_nat(a, b):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      u64_divmod_nat_go(x, y, 0n, WL.u64_divmod_nat(M.U64{H.word(x)}, M.U64{H.word(y)}))

def i64_divmod_int_go(+x: Int.W64, +y: Int.W64, +m: Nat, h: {WL.i64_rank(M.I64.div(M.I64{H.word(x)}, M.I64{H.word(y)})) == Laws.quot_rank(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)}), m) : Nat} &
  {WL.i64_rank(M.I64.mod(M.I64{H.word(x)}, M.I64{H.word(y)})) == Laws.rem_rank(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)}), m) : Nat}) ->
  {Laws.i64_rank(Int.I64.div(Int.I64{x}, Int.I64{y})) == Laws.quot_rank(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y}), m) : Nat} &
  {Laws.i64_rank(Int.I64.mod(Int.I64{x}, Int.I64{y})) == Laws.rem_rank(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y}), m) : Nat}:
  (hd, hm) = h
  (squot(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)}), WL.i64_rank(M.I64.div(M.I64{H.word(x)}, M.I64{H.word(y)})), Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y}), Laws.i64_rank(Int.I64.div(Int.I64{x}, Int.I64{y})), m,
        rank(x), rank(y), rank_of(Int.W64.div(True{}, x, y), M.Int.div(64n, True{}, H.word(x), H.word(y)), O.ref_div(True{}, x, y)), hd),
   srest(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)}), WL.i64_rank(M.I64.mod(M.I64{H.word(x)}, M.I64{H.word(y)})), Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y}), Laws.i64_rank(Int.I64.mod(Int.I64{x}, Int.I64{y})), m,
        rank(x), rank(y), rank_of(Int.W64.mod(True{}, x, y), M.Int.mod(64n, True{}, H.word(x), H.word(y)), O.ref_mod(True{}, x, y)), hm))

def Laws.i64_divmod_int(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      i64_divmod_int_go(x, y, L.pow2(63n), WL.i64_divmod_int(M.I64{H.word(x)}, M.I64{H.word(y)}))

def Laws.u64_cmp_nat(a, b):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      %value(x) : {Int.W64.cmp(False{}, x, y) == Nat.cmp(_, Int.W64.to_nat(y)) : Cmp}
      %value(y) : {Int.W64.cmp(False{}, x, y) == Nat.cmp(Word.to_nat(64n, H.word(x)), _) : Cmp}
      Equal.trans(Cmp, Int.W64.cmp(False{}, x, y), M.Int.cmp(64n, False{}, H.word(x), H.word(y)), Nat.cmp(Word.to_nat(64n, H.word(x)), Word.to_nat(64n, H.word(y))),
        O.ref_cmp(False{}, x, y), WL.u64_cmp_nat(M.U64{H.word(x)}, M.U64{H.word(y)}))

def Laws.i64_cmp_int(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      %rank(x) : {Int.W64.cmp(True{}, x, y) == Nat.cmp(_, Laws.i64_rank(Int.I64{y})) : Cmp}
      %rank(y) : {Int.W64.cmp(True{}, x, y) == Nat.cmp(WL.i64_rank(M.I64{H.word(x)}), _) : Cmp}
      Equal.trans(Cmp, Int.W64.cmp(True{}, x, y), M.Int.cmp(64n, True{}, H.word(x), H.word(y)), Nat.cmp(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)})),
        O.ref_cmp(True{}, x, y), WL.i64_cmp_int(M.I64{H.word(x)}, M.I64{H.word(y)}))

# Checked and saturating results
# ------------------------------

def to_U64(m: M.U64) -> Int.U64:
  match m:
    case M.U64{+w}:
      Int.U64{halves(w)}

def back_U64(+w: Int.W64) -> {to_U64(M.U64{H.word(w)}) == Int.U64{w} : Int.U64}:
  Equal.cong(Int.W64, Int.U64, v => Int.U64{v}, halves(H.word(w)), w, halves_word(w))

def some_U64(m: Maybe<&2, M.U64>) -> Maybe<&2, Int.U64>:
  match m:
    case None{}:
      None{}
    case Some{v}:
      Some{to_U64(v)}

def back_some_U64(m: Maybe<&2, Int.W64>) -> {some_U64(M.U64.some(O.bits_maybe(m))) == Int.U64.some(m) : Maybe<&2, Int.U64>}:
  match m:
    case None{}:
      {==}
    case Some{+w}:
      Equal.cong(Int.U64, Maybe<&2, Int.U64>, v => Some{v}, to_U64(M.U64{H.word(w)}), Int.U64{w}, back_U64(w))

def back_checked_U64(c: Bool, +w: Int.W64) ->
  {some_U64(Laws.checked_value(M.U64, c, M.U64{H.word(w)})) == Laws.checked_value(Int.U64, c, Int.U64{w}) : Maybe<&2, Int.U64>}:
  match c:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Int.U64, Maybe<&2, Int.U64>, v => Some{v}, to_U64(M.U64{H.word(w)}), Int.U64{w}, back_U64(w))

# nc and nw compute the model's oc and ow.
def checked_U64(+c: Bool, +nc: Maybe<&2, Int.W64>, +nw: Int.W64, +oc: Maybe<&2, Word(64n)>, +ow: Word(64n),
  ec: {O.bits_maybe(nc) == oc : Maybe<&2, Word(64n)>}, ew: {H.word(nw) == ow : Word(64n)},
  h: {M.U64.some(oc) == Laws.checked_value(M.U64, c, M.U64{ow}) : Maybe<&2, M.U64>}) ->
  {Int.U64.some(nc) == Laws.checked_value(Int.U64, c, Int.U64{nw}) : Maybe<&2, Int.U64>}:
  %back_some_U64(nc) : {_ == Laws.checked_value(Int.U64, c, Int.U64{nw}) : Maybe<&2, Int.U64>}
  %back_checked_U64(c, nw) : {some_U64(M.U64.some(O.bits_maybe(nc))) == _ : Maybe<&2, Int.U64>}
  Equal.cong(Maybe<&2, M.U64>, Maybe<&2, Int.U64>, some_U64, M.U64.some(O.bits_maybe(nc)), Laws.checked_value(M.U64, c, M.U64{H.word(nw)}),
    (%Equal.sym(Maybe<&2, Word(64n)>, O.bits_maybe(nc), oc, ec) :
      {M.U64.some(_) == Laws.checked_value(M.U64, c, M.U64{H.word(nw)}) : Maybe<&2, M.U64>}
    %Equal.sym(Word(64n), H.word(nw), ow, ew) : {M.U64.some(oc) == Laws.checked_value(M.U64, c, M.U64{_}) : Maybe<&2, M.U64>}
    h))

def to_I64(m: M.I64) -> Int.I64:
  match m:
    case M.I64{+w}:
      Int.I64{halves(w)}

def back_I64(+w: Int.W64) -> {to_I64(M.I64{H.word(w)}) == Int.I64{w} : Int.I64}:
  Equal.cong(Int.W64, Int.I64, v => Int.I64{v}, halves(H.word(w)), w, halves_word(w))

def some_I64(m: Maybe<&2, M.I64>) -> Maybe<&2, Int.I64>:
  match m:
    case None{}:
      None{}
    case Some{v}:
      Some{to_I64(v)}

def back_some_I64(m: Maybe<&2, Int.W64>) -> {some_I64(M.I64.some(O.bits_maybe(m))) == Int.I64.some(m) : Maybe<&2, Int.I64>}:
  match m:
    case None{}:
      {==}
    case Some{+w}:
      Equal.cong(Int.I64, Maybe<&2, Int.I64>, v => Some{v}, to_I64(M.I64{H.word(w)}), Int.I64{w}, back_I64(w))

def back_checked_I64(c: Bool, +w: Int.W64) ->
  {some_I64(Laws.checked_value(M.I64, c, M.I64{H.word(w)})) == Laws.checked_value(Int.I64, c, Int.I64{w}) : Maybe<&2, Int.I64>}:
  match c:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Int.I64, Maybe<&2, Int.I64>, v => Some{v}, to_I64(M.I64{H.word(w)}), Int.I64{w}, back_I64(w))

# nc and nw compute the model's oc and ow.
def checked_I64(+c: Bool, +nc: Maybe<&2, Int.W64>, +nw: Int.W64, +oc: Maybe<&2, Word(64n)>, +ow: Word(64n),
  ec: {O.bits_maybe(nc) == oc : Maybe<&2, Word(64n)>}, ew: {H.word(nw) == ow : Word(64n)},
  h: {M.I64.some(oc) == Laws.checked_value(M.I64, c, M.I64{ow}) : Maybe<&2, M.I64>}) ->
  {Int.I64.some(nc) == Laws.checked_value(Int.I64, c, Int.I64{nw}) : Maybe<&2, Int.I64>}:
  %back_some_I64(nc) : {_ == Laws.checked_value(Int.I64, c, Int.I64{nw}) : Maybe<&2, Int.I64>}
  %back_checked_I64(c, nw) : {some_I64(M.I64.some(O.bits_maybe(nc))) == _ : Maybe<&2, Int.I64>}
  Equal.cong(Maybe<&2, M.I64>, Maybe<&2, Int.I64>, some_I64, M.I64.some(O.bits_maybe(nc)), Laws.checked_value(M.I64, c, M.I64{H.word(nw)}),
    (%Equal.sym(Maybe<&2, Word(64n)>, O.bits_maybe(nc), oc, ec) :
      {M.I64.some(_) == Laws.checked_value(M.I64, c, M.I64{H.word(nw)}) : Maybe<&2, M.I64>}
    %Equal.sym(Word(64n), H.word(nw), ow, ew) : {M.I64.some(oc) == Laws.checked_value(M.I64, c, M.I64{_}) : Maybe<&2, M.I64>}
    h))

def back_pick(c: Bool, +w: Int.W64) ->
  {to_U64(Bool.pick(M.U64, c, M.U64.MAX(), M.U64{H.word(w)})) == Bool.pick(Int.U64, c, Int.U64.MAX(), Int.U64{w}) : Int.U64}:
  match c:
    case True{}:
      back_U64(Int.W64.max(False{}))
    case False{}:
      back_U64(w)

def back_saturated(c: Bool, below: Bool, +w: Int.W64) ->
  {to_I64(Laws.saturated(M.I64, c, below, M.I64.MIN(), M.I64.MAX(), M.I64{H.word(w)})) ==
    Laws.saturated(Int.I64, c, below, Int.I64.MIN(), Int.I64.MAX(), Int.I64{w}) : Int.I64}:
  match c below:
    case True{} True{}:
      back_I64(Int.W64.min(True{}))
    case True{} False{}:
      back_I64(Int.W64.max(True{}))
    case False{} _:
      back_I64(w)

def picked(+c: Bool, +ns: Int.W64, +nw: Int.W64, +os: Word(64n), +ow: Word(64n), es: {H.word(ns) == os : Word(64n)}, ew: {H.word(nw) == ow : Word(64n)},
  h: {M.U64{os} == Bool.pick(M.U64, c, M.U64.MAX(), M.U64{ow}) : M.U64}) ->
  {Int.U64{ns} == Bool.pick(Int.U64, c, Int.U64.MAX(), Int.U64{nw}) : Int.U64}:
  %back_U64(ns) : {_ == Bool.pick(Int.U64, c, Int.U64.MAX(), Int.U64{nw}) : Int.U64}
  %back_pick(c, nw) : {to_U64(M.U64{H.word(ns)}) == _ : Int.U64}
  Equal.cong(M.U64, Int.U64, to_U64, M.U64{H.word(ns)}, Bool.pick(M.U64, c, M.U64.MAX(), M.U64{H.word(nw)}),
    (%Equal.sym(Word(64n), H.word(ns), os, es) : {M.U64{_} == Bool.pick(M.U64, c, M.U64.MAX(), M.U64{H.word(nw)}) : M.U64}
    %Equal.sym(Word(64n), H.word(nw), ow, ew) : {M.U64{os} == Bool.pick(M.U64, c, M.U64.MAX(), M.U64{_}) : M.U64}
    h))

def clamped(+c: Bool, +below: Bool, +ns: Int.W64, +nw: Int.W64, +os: Word(64n), +ow: Word(64n), es: {H.word(ns) == os : Word(64n)},
  ew: {H.word(nw) == ow : Word(64n)},
  h: {M.I64{os} == Laws.saturated(M.I64, c, below, M.I64.MIN(), M.I64.MAX(), M.I64{ow}) : M.I64}) ->
  {Int.I64{ns} == Laws.saturated(Int.I64, c, below, Int.I64.MIN(), Int.I64.MAX(), Int.I64{nw}) : Int.I64}:
  %back_I64(ns) : {_ == Laws.saturated(Int.I64, c, below, Int.I64.MIN(), Int.I64.MAX(), Int.I64{nw}) : Int.I64}
  %back_saturated(c, below, nw) : {to_I64(M.I64{H.word(ns)}) == _ : Int.I64}
  Equal.cong(M.I64, Int.I64, to_I64, M.I64{H.word(ns)}, Laws.saturated(M.I64, c, below, M.I64.MIN(), M.I64.MAX(), M.I64{H.word(nw)}),
    (%Equal.sym(Word(64n), H.word(ns), os, es) :
      {M.I64{_} == Laws.saturated(M.I64, c, below, M.I64.MIN(), M.I64.MAX(), M.I64{H.word(nw)}) : M.I64}
    %Equal.sym(Word(64n), H.word(nw), ow, ew) :
      {M.I64{os} == Laws.saturated(M.I64, c, below, M.I64.MIN(), M.I64.MAX(), M.I64{_}) : M.I64}
    h))

def u64_add_overflow_nat_go(+x: Int.W64, +y: Int.W64, +h: Nat, spec: {M.U64.checked_add(M.U64{H.word(x)}, M.U64{H.word(y)}) == Laws.checked_value(M.U64, Bool.not(Nat.is_lt(Nat.add(M.U64.to_nat(M.U64{H.word(x)}), M.U64.to_nat(M.U64{H.word(y)})), h)), M.U64.add(M.U64{H.word(x)}, M.U64{H.word(y)})) : Maybe<&2, M.U64>} &
  {M.U64.saturating_add(M.U64{H.word(x)}, M.U64{H.word(y)}) == Bool.pick(M.U64, Bool.not(Nat.is_lt(Nat.add(M.U64.to_nat(M.U64{H.word(x)}), M.U64.to_nat(M.U64{H.word(y)})), h)), M.U64.MAX(), M.U64.add(M.U64{H.word(x)}, M.U64{H.word(y)})) : M.U64}) ->
  {Int.U64.checked_add(Int.U64{x}, Int.U64{y}) == Laws.checked_value(Int.U64, Bool.not(Nat.is_lt(Nat.add(Int.U64.to_nat(Int.U64{x}), Int.U64.to_nat(Int.U64{y})), h)), Int.U64.add(Int.U64{x}, Int.U64{y})) : Maybe<&2, Int.U64>} &
  {Int.U64.saturating_add(Int.U64{x}, Int.U64{y}) == Bool.pick(Int.U64, Bool.not(Nat.is_lt(Nat.add(Int.U64.to_nat(Int.U64{x}), Int.U64.to_nat(Int.U64{y})), h)), Int.U64.MAX(), Int.U64.add(Int.U64{x}, Int.U64{y})) : Int.U64}:
  (hc, hs) = spec
  %value(x) : {Int.U64.checked_add(Int.U64{x}, Int.U64{y}) == Laws.checked_value(Int.U64, Bool.not(Nat.is_lt(Nat.add(_, Int.U64.to_nat(Int.U64{y})), h)), Int.U64.add(Int.U64{x}, Int.U64{y})) : Maybe<&2, Int.U64>} &
    {Int.U64.saturating_add(Int.U64{x}, Int.U64{y}) == Bool.pick(Int.U64, Bool.not(Nat.is_lt(Nat.add(_, Int.U64.to_nat(Int.U64{y})), h)), Int.U64.MAX(), Int.U64.add(Int.U64{x}, Int.U64{y})) : Int.U64}
  %value(y) : {Int.U64.checked_add(Int.U64{x}, Int.U64{y}) == Laws.checked_value(Int.U64, Bool.not(Nat.is_lt(Nat.add(M.U64.to_nat(M.U64{H.word(x)}), _), h)), Int.U64.add(Int.U64{x}, Int.U64{y})) : Maybe<&2, Int.U64>} &
    {Int.U64.saturating_add(Int.U64{x}, Int.U64{y}) == Bool.pick(Int.U64, Bool.not(Nat.is_lt(Nat.add(M.U64.to_nat(M.U64{H.word(x)}), _), h)), Int.U64.MAX(), Int.U64.add(Int.U64{x}, Int.U64{y})) : Int.U64}
  (checked_U64(Bool.not(Nat.is_lt(Nat.add(M.U64.to_nat(M.U64{H.word(x)}), M.U64.to_nat(M.U64{H.word(y)})), h)), Int.W64.checked(Int.W64.add_ov(False{}, x, y)), Int.W64.add(x, y), M.Int.checked(64n, M.Int.add_ov(64n, False{}, H.word(x), H.word(y))), Word.add(64n, H.word(x), H.word(y)),
    O.ref_checked_add(False{}, x, y), H.ref_add(x, y), hc),
   picked(Bool.not(Nat.is_lt(Nat.add(M.U64.to_nat(M.U64{H.word(x)}), M.U64.to_nat(M.U64{H.word(y)})), h)), Int.W64.saturating_add(False{}, x, y), Int.W64.add(x, y), M.Int.saturating_add(64n, False{}, H.word(x), H.word(y)), Word.add(64n, H.word(x), H.word(y)),
    O.ref_saturating_add(False{}, x, y), H.ref_add(x, y), hs))

def Laws.u64_add_overflow_nat(a, b):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      u64_add_overflow_nat_go(x, y, L.pow2(64n), WL.u64_add_overflow_nat(M.U64{H.word(x)}, M.U64{H.word(y)}))

def u64_mul_overflow_nat_go(+x: Int.W64, +y: Int.W64, +h: Nat, spec: {M.U64.checked_mul(M.U64{H.word(x)}, M.U64{H.word(y)}) == Laws.checked_value(M.U64, Bool.not(Nat.is_lt(Nat.mul(M.U64.to_nat(M.U64{H.word(x)}), M.U64.to_nat(M.U64{H.word(y)})), h)), M.U64.mul(M.U64{H.word(x)}, M.U64{H.word(y)})) : Maybe<&2, M.U64>} &
  {M.U64.saturating_mul(M.U64{H.word(x)}, M.U64{H.word(y)}) == Bool.pick(M.U64, Bool.not(Nat.is_lt(Nat.mul(M.U64.to_nat(M.U64{H.word(x)}), M.U64.to_nat(M.U64{H.word(y)})), h)), M.U64.MAX(), M.U64.mul(M.U64{H.word(x)}, M.U64{H.word(y)})) : M.U64}) ->
  {Int.U64.checked_mul(Int.U64{x}, Int.U64{y}) == Laws.checked_value(Int.U64, Bool.not(Nat.is_lt(Nat.mul(Int.U64.to_nat(Int.U64{x}), Int.U64.to_nat(Int.U64{y})), h)), Int.U64.mul(Int.U64{x}, Int.U64{y})) : Maybe<&2, Int.U64>} &
  {Int.U64.saturating_mul(Int.U64{x}, Int.U64{y}) == Bool.pick(Int.U64, Bool.not(Nat.is_lt(Nat.mul(Int.U64.to_nat(Int.U64{x}), Int.U64.to_nat(Int.U64{y})), h)), Int.U64.MAX(), Int.U64.mul(Int.U64{x}, Int.U64{y})) : Int.U64}:
  (hc, hs) = spec
  %value(x) : {Int.U64.checked_mul(Int.U64{x}, Int.U64{y}) == Laws.checked_value(Int.U64, Bool.not(Nat.is_lt(Nat.mul(_, Int.U64.to_nat(Int.U64{y})), h)), Int.U64.mul(Int.U64{x}, Int.U64{y})) : Maybe<&2, Int.U64>} &
    {Int.U64.saturating_mul(Int.U64{x}, Int.U64{y}) == Bool.pick(Int.U64, Bool.not(Nat.is_lt(Nat.mul(_, Int.U64.to_nat(Int.U64{y})), h)), Int.U64.MAX(), Int.U64.mul(Int.U64{x}, Int.U64{y})) : Int.U64}
  %value(y) : {Int.U64.checked_mul(Int.U64{x}, Int.U64{y}) == Laws.checked_value(Int.U64, Bool.not(Nat.is_lt(Nat.mul(M.U64.to_nat(M.U64{H.word(x)}), _), h)), Int.U64.mul(Int.U64{x}, Int.U64{y})) : Maybe<&2, Int.U64>} &
    {Int.U64.saturating_mul(Int.U64{x}, Int.U64{y}) == Bool.pick(Int.U64, Bool.not(Nat.is_lt(Nat.mul(M.U64.to_nat(M.U64{H.word(x)}), _), h)), Int.U64.MAX(), Int.U64.mul(Int.U64{x}, Int.U64{y})) : Int.U64}
  (checked_U64(Bool.not(Nat.is_lt(Nat.mul(M.U64.to_nat(M.U64{H.word(x)}), M.U64.to_nat(M.U64{H.word(y)})), h)), Int.W64.checked(Int.W64.mul_ov(False{}, x, y)), Int.W64.mul(x, y), M.Int.checked(64n, M.Int.mul_ov(64n, False{}, H.word(x), H.word(y))), Word.mul(64n, H.word(x), H.word(y)),
    O.ref_checked_mul(False{}, x, y), Mul.ref_mul(x, y), hc),
   picked(Bool.not(Nat.is_lt(Nat.mul(M.U64.to_nat(M.U64{H.word(x)}), M.U64.to_nat(M.U64{H.word(y)})), h)), Int.W64.saturating_mul(False{}, x, y), Int.W64.mul(x, y), M.Int.saturating_mul(64n, False{}, H.word(x), H.word(y)), Word.mul(64n, H.word(x), H.word(y)),
    O.ref_saturating_mul(False{}, x, y), Mul.ref_mul(x, y), hs))

def Laws.u64_mul_overflow_nat(a, b):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      u64_mul_overflow_nat_go(x, y, L.pow2(64n), WL.u64_mul_overflow_nat(M.U64{H.word(x)}, M.U64{H.word(y)}))

def i64_add_overflow_int_go(+x: Int.W64, +y: Int.W64, +h: Nat, spec: {M.I64.checked_add(M.I64{H.word(x)}, M.I64{H.word(y)}) == Laws.checked_value(M.I64, Laws.signed_out(Nat.add(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)})), h, h), M.I64.add(M.I64{H.word(x)}, M.I64{H.word(y)})) : Maybe<&2, M.I64>} &
  {M.I64.saturating_add(M.I64{H.word(x)}, M.I64{H.word(y)}) == Laws.saturated(M.I64, Laws.signed_out(Nat.add(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)})), h, h), Nat.is_lt(Nat.add(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)})), h), M.I64.MIN(), M.I64.MAX(), M.I64.add(M.I64{H.word(x)}, M.I64{H.word(y)})) : M.I64}) ->
  {Int.I64.checked_add(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.signed_out(Nat.add(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y})), h, h), Int.I64.add(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>} &
  {Int.I64.saturating_add(Int.I64{x}, Int.I64{y}) == Laws.saturated(Int.I64, Laws.signed_out(Nat.add(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y})), h, h), Nat.is_lt(Nat.add(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y})), h), Int.I64.MIN(), Int.I64.MAX(), Int.I64.add(Int.I64{x}, Int.I64{y})) : Int.I64}:
  (hc, hs) = spec
  %rank(x) : {Int.I64.checked_add(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.signed_out(Nat.add(_, Laws.i64_rank(Int.I64{y})), h, h), Int.I64.add(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>} &
    {Int.I64.saturating_add(Int.I64{x}, Int.I64{y}) == Laws.saturated(Int.I64, Laws.signed_out(Nat.add(_, Laws.i64_rank(Int.I64{y})), h, h), Nat.is_lt(Nat.add(_, Laws.i64_rank(Int.I64{y})), h), Int.I64.MIN(), Int.I64.MAX(), Int.I64.add(Int.I64{x}, Int.I64{y})) : Int.I64}
  %rank(y) : {Int.I64.checked_add(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.signed_out(Nat.add(WL.i64_rank(M.I64{H.word(x)}), _), h, h), Int.I64.add(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>} &
    {Int.I64.saturating_add(Int.I64{x}, Int.I64{y}) == Laws.saturated(Int.I64, Laws.signed_out(Nat.add(WL.i64_rank(M.I64{H.word(x)}), _), h, h), Nat.is_lt(Nat.add(WL.i64_rank(M.I64{H.word(x)}), _), h), Int.I64.MIN(), Int.I64.MAX(), Int.I64.add(Int.I64{x}, Int.I64{y})) : Int.I64}
  (checked_I64(Laws.signed_out(Nat.add(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)})), h, h), Int.W64.checked(Int.W64.add_ov(True{}, x, y)), Int.W64.add(x, y), M.Int.checked(64n, M.Int.add_ov(64n, True{}, H.word(x), H.word(y))), Word.add(64n, H.word(x), H.word(y)),
    O.ref_checked_add(True{}, x, y), H.ref_add(x, y), hc),
   clamped(Laws.signed_out(Nat.add(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)})), h, h), Nat.is_lt(Nat.add(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)})), h), Int.W64.saturating_add(True{}, x, y), Int.W64.add(x, y), M.Int.saturating_add(64n, True{}, H.word(x), H.word(y)), Word.add(64n, H.word(x), H.word(y)),
    O.ref_saturating_add(True{}, x, y), H.ref_add(x, y), hs))

def Laws.i64_add_overflow_int(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      i64_add_overflow_int_go(x, y, L.pow2(63n), WL.i64_add_overflow_int(M.I64{H.word(x)}, M.I64{H.word(y)}))

def i64_sub_overflow_int_go(+x: Int.W64, +y: Int.W64, +h: Nat, spec: {M.I64.checked_sub(M.I64{H.word(x)}, M.I64{H.word(y)}) == Laws.checked_value(M.I64, Laws.signed_out(Nat.add(WL.i64_rank(M.I64{H.word(x)}), h), WL.i64_rank(M.I64{H.word(y)}), h), M.I64.sub(M.I64{H.word(x)}, M.I64{H.word(y)})) : Maybe<&2, M.I64>} &
  {M.I64.saturating_sub(M.I64{H.word(x)}, M.I64{H.word(y)}) == Laws.saturated(M.I64, Laws.signed_out(Nat.add(WL.i64_rank(M.I64{H.word(x)}), h), WL.i64_rank(M.I64{H.word(y)}), h), Nat.is_lt(Nat.add(WL.i64_rank(M.I64{H.word(x)}), h), WL.i64_rank(M.I64{H.word(y)})), M.I64.MIN(), M.I64.MAX(), M.I64.sub(M.I64{H.word(x)}, M.I64{H.word(y)})) : M.I64}) ->
  {Int.I64.checked_sub(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.signed_out(Nat.add(Laws.i64_rank(Int.I64{x}), h), Laws.i64_rank(Int.I64{y}), h), Int.I64.sub(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>} &
  {Int.I64.saturating_sub(Int.I64{x}, Int.I64{y}) == Laws.saturated(Int.I64, Laws.signed_out(Nat.add(Laws.i64_rank(Int.I64{x}), h), Laws.i64_rank(Int.I64{y}), h), Nat.is_lt(Nat.add(Laws.i64_rank(Int.I64{x}), h), Laws.i64_rank(Int.I64{y})), Int.I64.MIN(), Int.I64.MAX(), Int.I64.sub(Int.I64{x}, Int.I64{y})) : Int.I64}:
  (hc, hs) = spec
  %rank(x) : {Int.I64.checked_sub(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.signed_out(Nat.add(_, h), Laws.i64_rank(Int.I64{y}), h), Int.I64.sub(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>} &
    {Int.I64.saturating_sub(Int.I64{x}, Int.I64{y}) == Laws.saturated(Int.I64, Laws.signed_out(Nat.add(_, h), Laws.i64_rank(Int.I64{y}), h), Nat.is_lt(Nat.add(_, h), Laws.i64_rank(Int.I64{y})), Int.I64.MIN(), Int.I64.MAX(), Int.I64.sub(Int.I64{x}, Int.I64{y})) : Int.I64}
  %rank(y) : {Int.I64.checked_sub(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.signed_out(Nat.add(WL.i64_rank(M.I64{H.word(x)}), h), _, h), Int.I64.sub(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>} &
    {Int.I64.saturating_sub(Int.I64{x}, Int.I64{y}) == Laws.saturated(Int.I64, Laws.signed_out(Nat.add(WL.i64_rank(M.I64{H.word(x)}), h), _, h), Nat.is_lt(Nat.add(WL.i64_rank(M.I64{H.word(x)}), h), _), Int.I64.MIN(), Int.I64.MAX(), Int.I64.sub(Int.I64{x}, Int.I64{y})) : Int.I64}
  (checked_I64(Laws.signed_out(Nat.add(WL.i64_rank(M.I64{H.word(x)}), h), WL.i64_rank(M.I64{H.word(y)}), h), Int.W64.checked(Int.W64.sub_ov(True{}, x, y)), Int.W64.sub(x, y), M.Int.checked(64n, M.Int.sub_ov(64n, True{}, H.word(x), H.word(y))), Word.sub(64n, H.word(x), H.word(y)),
    O.ref_checked_sub(True{}, x, y), H.ref_sub(x, y), hc),
   clamped(Laws.signed_out(Nat.add(WL.i64_rank(M.I64{H.word(x)}), h), WL.i64_rank(M.I64{H.word(y)}), h), Nat.is_lt(Nat.add(WL.i64_rank(M.I64{H.word(x)}), h), WL.i64_rank(M.I64{H.word(y)})), Int.W64.saturating_sub(True{}, x, y), Int.W64.sub(x, y), M.Int.saturating_sub(64n, True{}, H.word(x), H.word(y)), Word.sub(64n, H.word(x), H.word(y)),
    O.ref_saturating_sub(True{}, x, y), H.ref_sub(x, y), hs))

def Laws.i64_sub_overflow_int(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      i64_sub_overflow_int_go(x, y, L.pow2(63n), WL.i64_sub_overflow_int(M.I64{H.word(x)}, M.I64{H.word(y)}))

def i64_mul_overflow_int_go(+x: Int.W64, +y: Int.W64, +h: Nat, spec: {M.I64.checked_mul(M.I64{H.word(x)}, M.I64{H.word(y)}) == Laws.checked_value(M.I64, Laws.mul_out(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)}), h), M.I64.mul(M.I64{H.word(x)}, M.I64{H.word(y)})) : Maybe<&2, M.I64>} &
  {M.I64.saturating_mul(M.I64{H.word(x)}, M.I64{H.word(y)}) == Laws.saturated(M.I64, Laws.mul_out(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)}), h), Bool.xor(Nat.is_lt(WL.i64_rank(M.I64{H.word(x)}), h), Nat.is_lt(WL.i64_rank(M.I64{H.word(y)}), h)), M.I64.MIN(), M.I64.MAX(), M.I64.mul(M.I64{H.word(x)}, M.I64{H.word(y)})) : M.I64}) ->
  {Int.I64.checked_mul(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.mul_out(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y}), h), Int.I64.mul(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>} &
  {Int.I64.saturating_mul(Int.I64{x}, Int.I64{y}) == Laws.saturated(Int.I64, Laws.mul_out(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y}), h), Bool.xor(Nat.is_lt(Laws.i64_rank(Int.I64{x}), h), Nat.is_lt(Laws.i64_rank(Int.I64{y}), h)), Int.I64.MIN(), Int.I64.MAX(), Int.I64.mul(Int.I64{x}, Int.I64{y})) : Int.I64}:
  (hc, hs) = spec
  %rank(x) : {Int.I64.checked_mul(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.mul_out(_, Laws.i64_rank(Int.I64{y}), h), Int.I64.mul(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>} &
    {Int.I64.saturating_mul(Int.I64{x}, Int.I64{y}) == Laws.saturated(Int.I64, Laws.mul_out(_, Laws.i64_rank(Int.I64{y}), h), Bool.xor(Nat.is_lt(_, h), Nat.is_lt(Laws.i64_rank(Int.I64{y}), h)), Int.I64.MIN(), Int.I64.MAX(), Int.I64.mul(Int.I64{x}, Int.I64{y})) : Int.I64}
  %rank(y) : {Int.I64.checked_mul(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.mul_out(WL.i64_rank(M.I64{H.word(x)}), _, h), Int.I64.mul(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>} &
    {Int.I64.saturating_mul(Int.I64{x}, Int.I64{y}) == Laws.saturated(Int.I64, Laws.mul_out(WL.i64_rank(M.I64{H.word(x)}), _, h), Bool.xor(Nat.is_lt(WL.i64_rank(M.I64{H.word(x)}), h), Nat.is_lt(_, h)), Int.I64.MIN(), Int.I64.MAX(), Int.I64.mul(Int.I64{x}, Int.I64{y})) : Int.I64}
  (checked_I64(Laws.mul_out(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)}), h), Int.W64.checked(Int.W64.mul_ov(True{}, x, y)), Int.W64.mul(x, y), M.Int.checked(64n, M.Int.mul_ov(64n, True{}, H.word(x), H.word(y))), Word.mul(64n, H.word(x), H.word(y)),
    O.ref_checked_mul(True{}, x, y), Mul.ref_mul(x, y), hc),
   clamped(Laws.mul_out(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)}), h), Bool.xor(Nat.is_lt(WL.i64_rank(M.I64{H.word(x)}), h), Nat.is_lt(WL.i64_rank(M.I64{H.word(y)}), h)), Int.W64.saturating_mul(True{}, x, y), Int.W64.mul(x, y), M.Int.saturating_mul(64n, True{}, H.word(x), H.word(y)), Word.mul(64n, H.word(x), H.word(y)),
    O.ref_saturating_mul(True{}, x, y), Mul.ref_mul(x, y), hs))

def Laws.i64_mul_overflow_int(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      i64_mul_overflow_int_go(x, y, L.pow2(63n), WL.i64_mul_overflow_int(M.I64{H.word(x)}, M.I64{H.word(y)}))

def u64_checked_divmod_nat_go(+x: Int.W64, +y: Int.W64, +h: Nat, spec: {M.U64.checked_div(M.U64{H.word(x)}, M.U64{H.word(y)}) == Laws.checked_value(M.U64, Nat.is_eq(M.U64.to_nat(M.U64{H.word(y)}), 0n), M.U64.div(M.U64{H.word(x)}, M.U64{H.word(y)})) : Maybe<&2, M.U64>} &
  {M.U64.checked_mod(M.U64{H.word(x)}, M.U64{H.word(y)}) == Laws.checked_value(M.U64, Nat.is_eq(M.U64.to_nat(M.U64{H.word(y)}), 0n), M.U64.mod(M.U64{H.word(x)}, M.U64{H.word(y)})) : Maybe<&2, M.U64>}) ->
  {Int.U64.checked_div(Int.U64{x}, Int.U64{y}) == Laws.checked_value(Int.U64, Nat.is_eq(Int.W64.to_nat(y), 0n), Int.U64.div(Int.U64{x}, Int.U64{y})) : Maybe<&2, Int.U64>} &
  {Int.U64.checked_mod(Int.U64{x}, Int.U64{y}) == Laws.checked_value(Int.U64, Nat.is_eq(Int.W64.to_nat(y), 0n), Int.U64.mod(Int.U64{x}, Int.U64{y})) : Maybe<&2, Int.U64>}:
  (hd, hm) = spec
  %value(y) : {Int.U64.checked_div(Int.U64{x}, Int.U64{y}) == Laws.checked_value(Int.U64, Nat.is_eq(_, 0n), Int.U64.div(Int.U64{x}, Int.U64{y})) : Maybe<&2, Int.U64>} &
  {Int.U64.checked_mod(Int.U64{x}, Int.U64{y}) == Laws.checked_value(Int.U64, Nat.is_eq(_, 0n), Int.U64.mod(Int.U64{x}, Int.U64{y})) : Maybe<&2, Int.U64>}
  (checked_U64(Nat.is_eq(M.U64.to_nat(M.U64{H.word(y)}), 0n), Int.W64.checked_div(False{}, x, y), Int.W64.div(False{}, x, y), M.Int.checked_div(64n, False{}, H.word(x), H.word(y)), M.Int.div(64n, False{}, H.word(x), H.word(y)),
    O.ref_checked_div(False{}, x, y), O.ref_div(False{}, x, y), hd),
   checked_U64(Nat.is_eq(M.U64.to_nat(M.U64{H.word(y)}), 0n), Int.W64.checked_mod(False{}, x, y), Int.W64.mod(False{}, x, y), M.Int.checked_mod(64n, False{}, H.word(x), H.word(y)), M.Int.mod(64n, False{}, H.word(x), H.word(y)),
    O.ref_checked_mod(False{}, x, y), O.ref_mod(False{}, x, y), hm))

def Laws.u64_checked_divmod_nat(a, b):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      u64_checked_divmod_nat_go(x, y, 0n, WL.u64_checked_divmod_nat(M.U64{H.word(x)}, M.U64{H.word(y)}))

def i64_checked_divmod_int_go(+x: Int.W64, +y: Int.W64, +h: Nat, spec: {M.I64.checked_div(M.I64{H.word(x)}, M.I64{H.word(y)}) == Laws.checked_value(M.I64, Laws.div_out(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)}), h), M.I64.div(M.I64{H.word(x)}, M.I64{H.word(y)})) : Maybe<&2, M.I64>} &
  {M.I64.checked_mod(M.I64{H.word(x)}, M.I64{H.word(y)}) == Laws.checked_value(M.I64, Laws.div_out(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)}), h), M.I64.mod(M.I64{H.word(x)}, M.I64{H.word(y)})) : Maybe<&2, M.I64>}) ->
  {Int.I64.checked_div(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.div_out(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y}), h), Int.I64.div(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>} &
  {Int.I64.checked_mod(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.div_out(Laws.i64_rank(Int.I64{x}), Laws.i64_rank(Int.I64{y}), h), Int.I64.mod(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>}:
  (hd, hm) = spec
  %rank(x) : {Int.I64.checked_div(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.div_out(_, Laws.i64_rank(Int.I64{y}), h), Int.I64.div(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>} &
  {Int.I64.checked_mod(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.div_out(_, Laws.i64_rank(Int.I64{y}), h), Int.I64.mod(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>}
  %rank(y) : {Int.I64.checked_div(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.div_out(WL.i64_rank(M.I64{H.word(x)}), _, h), Int.I64.div(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>} &
  {Int.I64.checked_mod(Int.I64{x}, Int.I64{y}) == Laws.checked_value(Int.I64, Laws.div_out(WL.i64_rank(M.I64{H.word(x)}), _, h), Int.I64.mod(Int.I64{x}, Int.I64{y})) : Maybe<&2, Int.I64>}
  (checked_I64(Laws.div_out(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)}), h), Int.W64.checked_div(True{}, x, y), Int.W64.div(True{}, x, y), M.Int.checked_div(64n, True{}, H.word(x), H.word(y)), M.Int.div(64n, True{}, H.word(x), H.word(y)),
    O.ref_checked_div(True{}, x, y), O.ref_div(True{}, x, y), hd),
   checked_I64(Laws.div_out(WL.i64_rank(M.I64{H.word(x)}), WL.i64_rank(M.I64{H.word(y)}), h), Int.W64.checked_mod(True{}, x, y), Int.W64.mod(True{}, x, y), M.Int.checked_mod(64n, True{}, H.word(x), H.word(y)), M.Int.mod(64n, True{}, H.word(x), H.word(y)),
    O.ref_checked_mod(True{}, x, y), O.ref_mod(True{}, x, y), hm))

def Laws.i64_checked_divmod_int(a, b):
  match a b:
    case Int.I64{+x} Int.I64{+y}:
      i64_checked_divmod_int_go(x, y, L.pow2(63n), WL.i64_checked_divmod_int(M.I64{H.word(x)}, M.I64{H.word(y)}))

def counted(m: Maybe<&2, Int.W64>) ->
  {Laws.checked_nat(M.U64, M.U64.to_nat, M.U64.some(O.bits_maybe(m))) == Laws.checked_nat(Int.U64, Int.U64.to_nat, Int.U64.some(m)) : Maybe<&2, Nat>}:
  match m:
    case None{}:
      {==}
    case Some{+w}:
      Equal.cong(Nat, Maybe<&2, Nat>, n => Some{n}, Word.to_nat(64n, H.word(w)), Int.W64.to_nat(w), value(w))

def sub_nat_go(+x: Int.W64, +y: Int.W64, h: {Laws.checked_nat(M.U64, M.U64.to_nat, M.U64.some(M.Int.checked(64n, M.Int.sub_ov(64n, False{}, H.word(x), H.word(y))))) == Laws.checked_result(Nat.is_lt(Word.to_nat(64n, H.word(x)), Word.to_nat(64n, H.word(y))), Nat.sub(Word.to_nat(64n, H.word(x)), Word.to_nat(64n, H.word(y)))) : Maybe<&2, Nat>} & {Word.to_nat(64n, M.Int.saturating_sub(64n, False{}, H.word(x), H.word(y))) == Nat.sub(Word.to_nat(64n, H.word(x)), Word.to_nat(64n, H.word(y))) : Nat}) ->
  {Laws.checked_nat(Int.U64, Int.U64.to_nat, Int.U64.some(Int.W64.checked(Int.W64.sub_ov(False{}, x, y)))) == Laws.checked_result(Nat.is_lt(Int.W64.to_nat(x), Int.W64.to_nat(y)), Nat.sub(Int.W64.to_nat(x), Int.W64.to_nat(y))) : Maybe<&2, Nat>} & {Int.W64.to_nat(Int.W64.saturating_sub(False{}, x, y)) == Nat.sub(Int.W64.to_nat(x), Int.W64.to_nat(y)) : Nat}:
  %counted(Int.W64.checked(Int.W64.sub_ov(False{}, x, y))) : {_ == Laws.checked_result(Nat.is_lt(Int.W64.to_nat(x), Int.W64.to_nat(y)), Nat.sub(Int.W64.to_nat(x), Int.W64.to_nat(y))) : Maybe<&2, Nat>} & {Int.W64.to_nat(Int.W64.saturating_sub(False{}, x, y)) == Nat.sub(Int.W64.to_nat(x), Int.W64.to_nat(y)) : Nat}
  %Equal.sym(Maybe<&2, Word(64n)>, O.bits_maybe(Int.W64.checked(Int.W64.sub_ov(False{}, x, y))), M.Int.checked(64n, M.Int.sub_ov(64n, False{}, H.word(x), H.word(y))),
    O.ref_checked_sub(False{}, x, y)) :
    {Laws.checked_nat(M.U64, M.U64.to_nat, M.U64.some(_)) == Laws.checked_result(Nat.is_lt(Int.W64.to_nat(x), Int.W64.to_nat(y)), Nat.sub(Int.W64.to_nat(x), Int.W64.to_nat(y))) : Maybe<&2, Nat>} & {Int.W64.to_nat(Int.W64.saturating_sub(False{}, x, y)) == Nat.sub(Int.W64.to_nat(x), Int.W64.to_nat(y)) : Nat}
  %value_of(Int.W64.saturating_sub(False{}, x, y), M.Int.saturating_sub(64n, False{}, H.word(x), H.word(y)), O.ref_saturating_sub(False{}, x, y)) :
    {Laws.checked_nat(M.U64, M.U64.to_nat, M.U64.some(M.Int.checked(64n, M.Int.sub_ov(64n, False{}, H.word(x), H.word(y))))) == Laws.checked_result(Nat.is_lt(Int.W64.to_nat(x), Int.W64.to_nat(y)), Nat.sub(Int.W64.to_nat(x), Int.W64.to_nat(y))) : Maybe<&2, Nat>} & {_ == Nat.sub(Int.W64.to_nat(x), Int.W64.to_nat(y)) : Nat}
  %value(x) : {Laws.checked_nat(M.U64, M.U64.to_nat, M.U64.some(M.Int.checked(64n, M.Int.sub_ov(64n, False{}, H.word(x), H.word(y))))) == Laws.checked_result(Nat.is_lt(_, Int.W64.to_nat(y)), Nat.sub(_, Int.W64.to_nat(y))) : Maybe<&2, Nat>} & {Word.to_nat(64n, M.Int.saturating_sub(64n, False{}, H.word(x), H.word(y))) == Nat.sub(_, Int.W64.to_nat(y)) : Nat}
  %value(y) : {Laws.checked_nat(M.U64, M.U64.to_nat, M.U64.some(M.Int.checked(64n, M.Int.sub_ov(64n, False{}, H.word(x), H.word(y))))) == Laws.checked_result(Nat.is_lt(Word.to_nat(64n, H.word(x)), _), Nat.sub(Word.to_nat(64n, H.word(x)), _)) : Maybe<&2, Nat>} & {Word.to_nat(64n, M.Int.saturating_sub(64n, False{}, H.word(x), H.word(y))) == Nat.sub(Word.to_nat(64n, H.word(x)), _) : Nat}
  h

def Laws.u64_sub_nat(a, b):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      sub_nat_go(x, y, WL.u64_sub_nat(M.U64{H.word(x)}, M.U64{H.word(y)}))

def Laws.u64_radix_inverse(r, a, lo, hi):
  match a:
    case Int.U64{+x}:
      %Equal.sym(String, Int.W64.show(False{}, r, x), M.Int.show(64n, False{}, r, H.word(x)), T.ref_show(False{}, r, x)) :
        {Int.U64.some(Int.W64.read(False{}, r, _)) == Some{Int.U64{x}} : Maybe<&2, Int.U64>}
      +s = M.Int.show(64n, False{}, r, H.word(x))
      checked_U64(False{}, Int.W64.read(False{}, r, s), x, M.Int.read(64n, False{}, r, s), H.word(x), T.ref_read(False{}, r, s), {==},
        WL.u64_radix_inverse(r, M.U64{H.word(x)}, lo, hi))

def Laws.i64_radix_inverse(r, a, lo, hi):
  match a:
    case Int.I64{+x}:
      %Equal.sym(String, Int.W64.show(True{}, r, x), M.Int.show(64n, True{}, r, H.word(x)), T.ref_show(True{}, r, x)) :
        {Int.I64.some(Int.W64.read(True{}, r, _)) == Some{Int.I64{x}} : Maybe<&2, Int.I64>}
      +s = M.Int.show(64n, True{}, r, H.word(x))
      checked_I64(False{}, Int.W64.read(True{}, r, s), x, M.Int.read(64n, True{}, r, s), H.word(x), T.ref_read(True{}, r, s), {==},
        WL.i64_radix_inverse(r, M.I64{H.word(x)}, lo, hi))
