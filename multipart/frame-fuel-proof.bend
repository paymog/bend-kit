import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/append-proof.bend as Packed
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./body-frame-proof.bend as Body
import ./encode-frame-proof.bend as Enc
import ./decode-run-proof.bend as Run
import ./wire-frame-proof.bend as Wire

def right(+k: Nat, +a: String, +b: String, h: N.le(k, String.length(b))) -> N.le(k, String.length(a ++ b)):
  +p = String.length(a)
  +q = String.length(b)
  %Equal.sym(Nat, String.length(a ++ b), Nat.add(p, q), Packed.length_append(a, b)) : N.le(k, _)
  N.le_trans(k, q, Nat.add(p, q), h, Packed.le_add_left(q, p))

def need(+ps: List<&2, Enc.Part>, +b: String) -> N.le(Run.need(ps), String.length(Wire.following(ps, b))):
  match ps:
    case Nil{}: {==}
    case Con{Enc.Part{+n, +f, +ct, +body}, +rest}:
      +raw = Run.header(Enc.Part{n, f, ct, body})
      +prev = Run.need(rest)
      +whole = "\r\n" ++ Wire.text(rest, b)
      +payload = Bytes.observe(body) ++ whole
      +succ = right(prev, Wire.delimiter(b), Wire.following(rest, b), need(rest, b))
      +tail : N.le(prev, String.length(whole)) = (
        %Equal.sym(String, whole, Wire.delimiter(b) ++ Wire.following(rest, b), Wire.prefixed(rest, b)) : N.le(prev, String.length(_))
        succ)
      +low = right(prev, Bytes.observe(body), whole, tail)
      +enough : N.le(3n+prev, 4n+String.length(payload)) = N.le_trans(3n+prev, 4n+prev, 4n+String.length(payload),
        N.le_of_lt(3n+prev, 4n+prev, N.lt_succ_self(3n+prev)), N.add_le_add_left(prev, String.length(payload), 4n, low))
      right(3n+prev, "\r\n", raw ++ ("\r\n\r\n" ++ payload), right(3n+prev, raw, "\r\n\r\n" ++ payload, enough))

def fuel_word(+v: Bytes.View) -> Nat:
  U32.to_nat(U32.add(Slice.width_of(v), 8))

def exact_with(+v: Bytes.View, +eight: U32, +bound: Nat, word: {8 == eight : U32}, +val: {U32.to_nat(eight) == 8n : Nat},
    room: N.lt(Nat.add(Bytes.count(v), 8n), bound), wide: N.le(bound, L.pow2(32n))) ->
    {fuel_word(v) == Nat.add(Bytes.count(v), 8n) : Nat}:
  Bytes.View{+n, t} = v
  %Equal.sym(U32, 8, eight, word) : {U32.to_nat(U32.add(n, _)) == Nat.add(U32.to_nat(n), 8n) : Nat}
  %val : {U32.to_nat(U32.add(n, eight)) == Nat.add(U32.to_nat(n), _) : Nat}
  L.u32_add_nat(n, eight, N.lt_of_lt_of_le(Nat.add(U32.to_nat(n), U32.to_nat(eight)), bound, L.pow2(32n),
    (%Equal.sym(Nat, U32.to_nat(eight), 8n, val) : N.lt(Nat.add(U32.to_nat(n), _), bound); room), wide))

def exact(+v: Bytes.View, +bound: Nat, room: N.lt(Nat.add(Bytes.count(v), 8n), bound), wide: N.le(bound, L.pow2(32n))) ->
    {fuel_word(v) == Nat.add(Bytes.count(v), 8n) : Nat}:
  exact_with(v, 8, bound, {==}, {==}, room, wide)

def enough(+v: Bytes.View, +ps: List<&2, Enc.Part>, +b: String, +bound: Nat,
    text: {Bytes.observe(v) == Wire.delimiter(b) ++ Wire.following(ps, b) : String},
    size: {String.length(Bytes.observe(v)) == Bytes.count(v) : Nat}, room: N.lt(Nat.add(Bytes.count(v), 8n), bound),
    wide: N.le(bound, L.pow2(32n))) -> N.le(1n+Run.need(ps), fuel_word(v)):
  +n = Bytes.count(v)
  +k = Run.need(ps)
  +h : N.le(k, n) = (
    %size : N.le(k, _)
    %Equal.sym(String, Bytes.observe(v), Wire.delimiter(b) ++ Wire.following(ps, b), text) : N.le(k, String.length(_))
    right(k, Wire.delimiter(b), Wire.following(ps, b), need(ps, b)))
  %Equal.sym(Nat, fuel_word(v), Nat.add(n, 8n), exact(v, bound, room, wide)) : N.le(1n+k, _)
  %Equal.sym(Nat, Nat.add(n, 8n), Nat.add(8n, n), N.add_comm(n, 8n)) : N.le(1n+k, _)
  N.le_trans(1n+k, 1n+n, 8n+n, h, N.add_le_add_right(1n, 8n, n, {==}))

def surplus(+v: Bytes.View, +ps: List<&2, Enc.Part>) -> Nat:
  Nat.sub(fuel_word(v), 1n+Run.need(ps))

def split(+v: Bytes.View, +ps: List<&2, Enc.Part>, fit: N.le(1n+Run.need(ps), fuel_word(v))) ->
    {fuel_word(v) == 1n+Nat.add(Run.need(ps), surplus(v, ps)) : Nat}:
  Equal.sym(Nat, Nat.add(1n+Run.need(ps), surplus(v, ps)), fuel_word(v), N.add_sub_of_le(1n+Run.need(ps), fuel_word(v), fit))
