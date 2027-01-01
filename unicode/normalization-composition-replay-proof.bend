import Base
import ./unicode.bend as U
import ./normalization-fixed-proof.bend as F
import ./normalization-replay-proof.bend as R

def step(+c: U32, acc: String) -> String:
  U.nfd.push(U.decomp(c), acc)

def load(s: String, acc: String) -> String:
  match s:
    case SNil{}: acc
    case SCon{Chr{+c}, t}: step(c, load(t, acc))

def append(s: String, +tail: String, +acc: String) -> {load(String.append(s, tail), acc) == load(s, load(tail, acc)) : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}:
      Equal.cong(String, String, x => step(c, x), load(String.append(t, tail), acc), load(t, load(tail, acc)), append(t, tail, acc))

def reverse(s: String, +tail: String, +acc: String) -> {U.nfd.go(String.reverse.go(s, tail), acc) == U.nfd.go(tail, load(s, acc)) : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}: reverse(t, SCon{Chr{c}, tail}, acc)

def push_append(s: String, +t: String, +acc: String) -> {U.nfd.push(String.append(s, t), acc) == U.nfd.push(t, U.nfd.push(s, acc)) : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, s0}: push_append(s0, t, R.put(c, acc))

def fixed_step(+c: U32, +acc: String, eq: {U.decomp(c) == F.one(c) : String}) -> {step(c, acc) == R.put(c, acc) : String}:
  Equal.cong(String, String, x => U.nfd.push(x, acc), U.decomp(c), F.one(c), eq)

def pending(+has: Bool, +s: U32, +out: String, +pend: String, +acc: String) -> String:
  load(pend, load(U.nfc.flush(has, s, "", out), acc))

def flush(+has: Bool, +s: U32, +out: String, +pend: String, +acc: String) ->
    {load(U.nfc.flush(has, s, pend, out), acc) == pending(has, s, out, pend, acc) : String}:
  match has:
    case True{}: append(pend, SCon{Chr{s}, out}, acc)
    case False{}: append(pend, out, acc)

def text(z: U.Nfc) -> String:
  U.Nfc{has, st, last, pend, out} = z
  String.reverse(U.nfc.flush(has, st, pend, out))

def encode(z: U.Nfc) -> String:
  U.Nfc{has, st, last, pend, out} = z
  pending(has, st, out, pend, "")

def decoded(z: U.Nfc) -> {U.nfd(text(z)) == String.reverse(encode(z)) : String}:
  match z:
    case U.Nfc{+has, +st, last, +pend, +out}:
      +v = U.nfc.flush(has, st, pend, out)
      +n = load(v, "")
      +w = pending(has, st, out, pend, "")
      Equal.trans(String, U.nfd(String.reverse(v)), String.reverse(n), String.reverse(w), reverse(v, "", ""),
        Equal.cong(String, String, String.reverse, n, w, flush(has, st, out, pend, "")))
