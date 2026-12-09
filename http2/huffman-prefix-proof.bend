import Base
import ./huffman-decode-proof.bend as Decode
import ./huffman-stream-proof.bend as Stream
import ../bytes/ops-proof.bend as Ops
import ../bytes/canonical-model.bend as Model
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Writing at the prefix boundary extends the observed prefix by exactly one byte.
def extend(s: String, i: Nat, +c: Char, h: MNat.lt(i, String.length(s))) ->
    {Model.take_s(1n+i, Ops.upd_s(s, i, c)) == Model.take_s(i, s) ++ SCon{c, SNil{}} : String}:
  match s i:
    case SNil{} k:
      Empty.absurd({Model.take_s(1n+k, Ops.upd_s(SNil{}, k, c)) == Model.take_s(k, SNil{}) ++ SCon{c, SNil{}} : String}, MNat.lt_zero(k)(h))
    case SCon{_, _} 0n:
      {==}
    case SCon{+a, +t} 1n+ +k:
      Equal.cong(String, String, x => SCon{a, x}, Model.take_s(1n+k, Ops.upd_s(t, k, c)),
        Model.take_s(k, t) ++ SCon{c, SNil{}}, extend(t, k, c, h))

def take_full(s: String) -> {Model.take_s(String.length(s), s) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      Equal.cong(String, String, x => SCon{c, x}, Model.take_s(String.length(t), t), t, take_full(t))

def emit_append(n: Nat, +c: U32, +a: List<&2, U32>, +b: List<&2, U32>) ->
    {Stream.emit(n, c, List.append(&2, U32, a, b)) == List.append(&2, U32, Stream.emit(n, c, a), b) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.cong(List<&2, U32>, List<&2, U32>, x => Con{Stream.bit(c, p), x},
        Stream.emit(p, c, List.append(&2, U32, a, b)), List.append(&2, U32, Stream.emit(p, c, a), b), emit_append(p, c, a, b))

def extend_bits(s: String, +c: U32, +bs: List<&2, U32>) ->
    {List.append(&2, U32, Decode.unpack(s ++ SCon{Chr{c}, SNil{}}), bs) == List.append(&2, U32, Decode.unpack(s), Stream.emit(8n, c, bs)) : List<&2, U32>}:
  match s:
    case SNil{}:
      Equal.sym(List<&2, U32>, Stream.emit(8n, c, List.append(&2, U32, Nil{}, bs)), List.append(&2, U32, Stream.emit(8n, c, Nil{}), bs),
        emit_append(8n, c, Nil{}, bs))
    case SCon{Chr{+a}, +t}:
      +t1 = Decode.unpack(t ++ SCon{Chr{c}, SNil{}})
      +t2 = Decode.unpack(t)
      +cs = Stream.emit(8n, c, bs)
      %emit_append(8n, a, t1, bs) :
        {_ == List.append(&2, U32, Stream.emit(8n, a, t2), cs) : List<&2, U32>}
      %emit_append(8n, a, t2, cs) :
        {Stream.emit(8n, a, List.append(&2, U32, t1, bs)) == _ : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, x => Stream.emit(8n, a, x), List.append(&2, U32, t1, bs),
        List.append(&2, U32, t2, cs), extend_bits(t, c, bs))
