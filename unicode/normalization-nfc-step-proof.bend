import Base
import ./unicode.bend as U
import ./tables.bend as T
import ./normalization-fixed-proof.bend as F
import ./normalization-replay-proof.bend as R
import ./normalization-composition-replay-proof.bend as D
import ./normalization-pending-proof.bend as P

def miss(start: Bool, +has: Bool, +s: U32, +last: U32, +pend: String, +out: String, +c: U32, +k: U32,
    fixed: {U.decomp(c) == F.one(c) : String}) ->
    {D.encode(U.nfc.miss(start, has, s, last, pend, out, c, k)) == R.put(c, D.encode(U.Nfc{has, s, last, pend, out})) : String}:
  match start:
    case False{}: D.fixed_step(c, D.pending(has, s, out, pend, ""), fixed)
    case True{}:
      +from = D.load(U.nfc.flush(has, s, pend, out), "")
      +to = D.pending(has, s, out, pend, "")
      Equal.trans(String, D.step(c, from), D.step(c, to), R.put(c, to),
        Equal.cong(String, String, a => D.step(c, a), from, to, D.flush(has, s, out, pend, "")), D.fixed_step(c, to, fixed))

def cross(pend: String, +c: U32, +acc: String, +cm: P.mark(c), fixed: F.fixed(pend), all: P.Lower(pend, T.ccc(c))) ->
    {D.load(pend, R.put(c, acc)) == R.put(c, D.load(pend, acc)) : String}:
  match pend:
    case SNil{}: {==}
    case SCon{Chr{+m}, +t}:
      (+decomp, more) = fixed
      (mark, rest) = all
      (lt, tail) = rest
      +a = D.load(t, acc)
      +b = D.load(t, R.put(c, acc))
      %Equal.sym(String, b, R.put(c, a), cross(t, c, acc, cm, more, tail)) : {D.step(m, _) == R.put(c, D.step(m, a)) : String}
      %Equal.sym(String, D.step(m, R.put(c, a)), R.put(m, R.put(c, a)), D.fixed_step(m, R.put(c, a), decomp)) : {_ == R.put(c, D.step(m, a)) : String}
      %Equal.sym(String, D.step(m, a), R.put(m, a), D.fixed_step(m, a, decomp)) : {R.put(m, R.put(c, a)) == R.put(c, _) : String}
      P.swap_put(a, m, c, mark, cm, lt)

def merge_starters(+s: U32, +c: U32, +x: U32, +acc: String,
    pair: {U.decomp(x) == String.append(U.decomp(s), U.decomp(c)) : String}, fixed: {U.decomp(c) == F.one(c) : String}) ->
    {D.step(x, acc) == R.put(c, D.step(s, acc)) : String}:
  +a = U.decomp(s)
  +b = U.decomp(c)
  +before = D.step(s, acc)
  %Equal.sym(String, U.decomp(x), String.append(a, b), pair) : {U.nfd.push(_, acc) == R.put(c, before) : String}
  %Equal.sym(String, U.nfd.push(String.append(a, b), acc), U.nfd.push(b, before), D.push_append(a, b, acc)) : {_ == R.put(c, before) : String}
  D.fixed_step(c, before, fixed)

def hit(+s: U32, +c: U32, +x: U32, +last: U32, +pend: String, +out: String,
    pair: {U.decomp(x) == String.append(U.decomp(s), U.decomp(c)) : String}, fixed: {U.decomp(c) == F.one(c) : String},
    shift: {D.load(pend, R.put(c, D.step(s, D.load(out, "")))) == R.put(c, D.load(pend, D.step(s, D.load(out, "")))) : String}) ->
    {D.encode(U.Nfc{True{}, x, last, pend, out}) == R.put(c, D.encode(U.Nfc{True{}, s, last, pend, out})) : String}:
  +a = D.load(out, "")
  %Equal.sym(String, D.step(x, a), R.put(c, D.step(s, a)), merge_starters(s, c, x, a, pair, fixed)) :
    {D.load(pend, _) == R.put(c, D.load(pend, D.step(s, a))) : String}
  shift
