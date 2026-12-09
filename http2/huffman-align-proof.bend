import Base
import ./huffman-size-proof.bend as Size
import ./huffman-stream-proof.bend as Stream
import ./huffman.bend as Huff
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Bits in a whole number of output octets.
def whole(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: 8n+whole(p)

def whole_mul(n: Nat) -> {whole(n) == Nat.mul(n, 8n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, x => 8n+x, whole(p), Nat.mul(p, 8n), whole_mul(p))

def advance(+used: Nat, +left: Nat, +p: Nat, +bytes: Nat,
    e: {Nat.add(used, Nat.add(1n+left, p)) == whole(bytes) : Nat}) ->
    {Nat.add(1n+used, Nat.add(left, p)) == whole(bytes) : Nat}:
  %MNat.add_succ(used, Nat.add(left, p)) :
    {_ == whole(bytes) : Nat}
  e

def head_empty(+left: Nat) -> {8n+left == 0n : Nat} -> Empty:
  e => MNat.lt_zero(0n)((%e : MNat.lt(0n, _); {==}))

def eight_cancel(+a: Nat, +b: Nat, e: {8n+a == 8n+b : Nat}) -> {a == b : Nat}:
  %MNat.sub_zero(a) : {_ == b : Nat}
  %MNat.sub_zero(b) : {Nat.sub(a, 0n) == _ : Nat}
  Equal.cong(Nat, Nat, x => Nat.sub(x, 8n), 8n+a, 8n+b, e)

def emit_len(n: Nat, +code: U32, +tail: List<&2, U32>) ->
    {List.length(&2, U32, Stream.emit(n, code, tail)) == Nat.add(n, List.length(&2, U32, tail)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, U32, Stream.emit(p, code, tail)), Nat.add(p, List.length(&2, U32, tail)), emit_len(p, code, tail))

def code_len(code: Huff.Code, +tail: List<&2, U32>) ->
    {List.length(&2, U32, Stream.emit_code(code, tail)) == Nat.add(U32.to_nat(Huff.width.of(code)), List.length(&2, U32, tail)) : Nat}:
  match code:
    case Huff.Code{v, n}:
      emit_len(U32.to_nat(n), v, tail)

def codes_len(s: String, +tail: List<&2, U32>) ->
    {List.length(&2, U32, Stream.codes(s, tail)) == Nat.add(Size.count(s), List.length(&2, U32, tail)) : Nat}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}:
      +m = List.length(&2, U32, tail)
      +w = U32.to_nat(Huff.width(c))
      +k = Size.count(t)
      %Equal.sym(Nat, List.length(&2, U32, Stream.emit_code(Huff.code(c), Stream.codes(t, tail))),
          Nat.add(w, List.length(&2, U32, Stream.codes(t, tail))), code_len(Huff.code(c), Stream.codes(t, tail))) :
        {_ == Nat.add(Nat.add(w, k), m) : Nat}
      %Equal.sym(Nat, List.length(&2, U32, Stream.codes(t, tail)), Nat.add(k, m), codes_len(t, tail)) :
        {Nat.add(w, _) == Nat.add(Nat.add(w, k), m) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(w, k), m), Nat.add(w, Nat.add(k, m)), MNat.add_assoc(w, k, m))
