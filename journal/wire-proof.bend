import Base
import ./pure.bend as J
import ./wire-model.bend as W
import ../bytes/lane-proof.bend as Lane
import ../runner/codec-proof.bend as WordCodec
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/list.bend as MList
import bend-mathlib@0.8.0.0/nat.bend as N

def codes(s: String) -> List<&2, U32>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{Chr{c}, rest}:
      Con{c, codes(rest)}

def octets(+w: U32) -> List<&2, U32>:
  codes(Lane.lanes(4n, w))

def wire_header(+len: U32, +inv: U32, +sum: U32, rest: List<&2, U32>) -> List<&2, U32>:
  W.cat(octets(len), W.cat(octets(inv), W.cat(octets(sum), rest)))

def symbolic_header(+len: U32, +inv: U32, +sum: U32) -> List<&2, U32>:
  [len, 0, 0, 0, inv, 0, 0, 0, sum, 0, 0, 0]

def field_octets(+w: U32, +rest: List<&2, U32>) -> {W.field(W.cat(octets(w), rest)) == w : U32}:
  WordCodec.get.word.exact(w)

def header_octets(+len: U32, +inv: U32, +sum: U32, +rest: List<&2, U32>) ->
    {W.header(wire_header(len, inv, sum, rest)) == symbolic_header(len, inv, sum) : List<&2, U32>}:
  +a = W.cat(octets(inv), W.cat(octets(sum), rest))
  +b = W.cat(octets(sum), rest)
  %Equal.sym(U32, W.field(W.cat(octets(len), a)), len, field_octets(len, a)) :
    {W.take(symbolic_header(_, W.field(a), W.field(b)), W.len(wire_header(len, inv, sum, rest))) == symbolic_header(len, inv, sum) : List<&2, U32>}
  %Equal.sym(U32, W.field(a), inv, field_octets(inv, b)) :
    {W.take(symbolic_header(len, _, W.field(b)), W.len(wire_header(len, inv, sum, rest))) == symbolic_header(len, inv, sum) : List<&2, U32>}
  %Equal.sym(U32, W.field(b), sum, field_octets(sum, rest)) :
    {W.take(symbolic_header(len, inv, _), W.len(wire_header(len, inv, sum, rest))) == symbolic_header(len, inv, sum) : List<&2, U32>}
  {==}

def lift_frame_of(n: Nat, +len: U32, +inv: U32, +sum: U32, +payload: List<&2, U32>, +rest: List<&2, U32>, same: {U32.to_nat(len) == W.len(payload) : Nat}) ->
    {W.lift(1n+n, wire_header(len, inv, sum, W.cat(payload, rest))) == W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, rest))) : List<&2, U32>}:
  +body = W.cat(payload, rest)
  +xs = wire_header(len, inv, sum, body)
  %MList.drop_zero_sym(&2, U32, body) :
    {W.cat(W.header(xs), W.cat(W.take(_, U32.to_nat(W.field(xs))), W.lift(n, W.drop(_, U32.to_nat(W.field(xs)))))) == W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, rest))) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, W.header(xs), symbolic_header(len, inv, sum), header_octets(len, inv, sum, body)) :
    {W.cat(_, W.cat(W.take(body, U32.to_nat(W.field(xs))), W.lift(n, W.drop(body, U32.to_nat(W.field(xs)))))) == W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, rest))) : List<&2, U32>}
  %Equal.sym(U32, W.field(xs), len, field_octets(len, W.cat(octets(inv), W.cat(octets(sum), body)))) :
    {W.cat(symbolic_header(len, inv, sum), W.cat(W.take(body, U32.to_nat(_)), W.lift(n, W.drop(body, U32.to_nat(_))))) == W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, rest))) : List<&2, U32>}
  %Equal.sym(Nat, U32.to_nat(len), W.len(payload), same) :
    {W.cat(symbolic_header(len, inv, sum), W.cat(W.take(body, _), W.lift(n, W.drop(body, _)))) == W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, rest))) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, W.take(body, W.len(payload)), payload, MList.take_left(&2, U32, payload, rest)) :
    {W.cat(symbolic_header(len, inv, sum), W.cat(_, W.lift(n, W.drop(body, W.len(payload))))) == W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, rest))) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, W.drop(body, W.len(payload)), rest, MList.drop_left(&2, U32, payload, rest)) :
    {W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, _))) == W.cat(symbolic_header(len, inv, sum), W.cat(payload, W.lift(n, rest))) : List<&2, U32>}
  {==}
