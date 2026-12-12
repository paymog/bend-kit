import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./parser-step-proof.bend as Step
import ./keep-proof.bend as Keep
import ./delimiter-extend-proof.bend as Delim

def flush(+a: Bytes.View, +b: Bytes.View, -out: List<&1, Mp.Item>) ->
    {Mp.text.flush((Bytes.wire(a), Bytes.wire(b)), out) == Mp.Pause{Mp.Content{}, Bytes.wire(b), Mp.emit(U32.is_eq(Slice.width_of(a), 0), Bytes.wire(a), out)} : Mp.Step}:
  Bytes.View{+n, t} = a
  {==}

def parts(before: Bool, +head: Bytes.View, out: List<&1, Mp.Item>) -> List<&1, Mp.Item>:
  match before:
    case True{}: out
    case False{}: Mp.emit(U32.is_eq(Slice.width_of(head), 0), Bytes.wire(head), out)

def absent(before: Bool, +v: Bytes.View, +dlen: U32, -out: List<&1, Mp.Item>) ->
    {Delim.classify(before, (Bytes.wire(v), None{}), dlen, out) ==
      Mp.Pause{Delim.prefix_case(before), Bytes.wire(Slice.drop(v, Keep.cut(v, U32.sub(dlen, 1)))),
        parts(before, Slice.slice(v, 0, Keep.cut(v, U32.sub(dlen, 1))), out)} : Mp.Step}:
  match before:
    case True{}:
      +k = U32.sub(dlen, 1)
      +j = Keep.cut(v, k)
      +p = Slice.slice(v, 0, j)
      +r = Slice.drop(v, j)
      %Equal.sym(B.Bytes & B.Bytes, Mp.keep(Bytes.wire(v), k), (Bytes.wire(p), Bytes.wire(r)), Keep.retained(v, k)) :
        {Mp.Pause{Mp.Pre{}, B.snd(_), out} == Mp.Pause{Mp.Pre{}, Bytes.wire(r), out} : Mp.Step}
      {==}
    case False{}:
      +k = U32.sub(dlen, 1)
      +j = Keep.cut(v, k)
      +a = Slice.slice(v, 0, j)
      +b = Slice.drop(v, j)
      %Equal.sym(B.Bytes & B.Bytes, Mp.keep(Bytes.wire(v), k), (Bytes.wire(a), Bytes.wire(b)), Keep.retained(v, k)) :
        {Mp.text.flush(_, out) == Mp.Pause{Mp.Content{}, Bytes.wire(b), parts(False{}, a, out)} : Mp.Step}
      flush(a, b, out)

def absent_step(+before: Bool, +v: Bytes.View, +d: String, +dlen: U32, -out: List<&1, Mp.Item>,
    none: {B.find(Bytes.wire(v), d) == (Bytes.wire(v), None{}) : B.Bytes & Maybe<&2, U32>}) ->
    {Mp.step(Delim.prefix_case(before), d, dlen, Bytes.wire(v), out) ==
      Mp.Pause{Delim.prefix_case(before), Bytes.wire(Slice.drop(v, Keep.cut(v, U32.sub(dlen, 1)))),
        parts(before, Slice.slice(v, 0, Keep.cut(v, U32.sub(dlen, 1))), out)} : Mp.Step}:
  +j = Keep.cut(v, U32.sub(dlen, 1))
  -pause : Mp.Step = Mp.Pause{Delim.prefix_case(before), Bytes.wire(Slice.drop(v, j)), parts(before, Slice.slice(v, 0, j), out)}
  %Equal.sym(Mp.Step, Mp.step(Delim.prefix_case(before), d, dlen, Bytes.wire(v), out), Delim.classify(before, B.find(Bytes.wire(v), d), dlen, out),
    Delim.step_link(before, v, d, dlen, out)) : {_ == pause : Mp.Step}
  %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(v), d), (Bytes.wire(v), None{}), none) : {Delim.classify(before, _, dlen, out) == pause : Mp.Step}
  absent(before, v, dlen, out)

def prefix_count(v: Bytes.View, +i: U32, h: N.le(U32.to_nat(i), Bytes.count(v))) ->
    {Slice.width_of(Slice.slice(v, 0, i)) == i : U32}:
  Bytes.View{+n, t} = v
  +k = U32.to_nat(n)
  +start = U32.min(0, n)
  +zero = Keep.min_fit(0, n, N.zero_le(k))
  %Equal.sym(U32, start, 0, zero) : {U32.min(i, U32.sub(n, _)) == i : U32}
  +word : {U32.sub(n, 0) == n : U32} = L.u32_to_nat_inj(U32.sub(n, 0), n,
    Equal.trans(Nat, U32.to_nat(U32.sub(n, 0)), Nat.sub(k, 0n), k, L.u32_sub_nat(n, 0, N.zero_le(k)), N.sub_zero(k)))
  %Equal.sym(U32, U32.sub(n, 0), n, word) : {U32.min(i, _) == i : U32}
  Keep.min_fit(i, n, h)

def held(before: Bool, +v: Bytes.View, +i: U32, +dlen: U32, -out: List<&1, Mp.Item>, h: N.le(U32.to_nat(i), Bytes.count(v))) ->
    {Delim.kind_case(before, (Bytes.wire(v), 2), i, dlen, out) ==
      Mp.Pause{Delim.prefix_case(before), Bytes.wire(Slice.drop(v, i)), parts(before, Slice.slice(v, 0, i), out)} : Mp.Step}:
  match before:
    case True{}:
      %Equal.sym(B.Bytes, Mp.drop(Bytes.wire(v), i), Bytes.wire(Slice.drop(v, i)), Step.dropped(v, i)) :
        {Mp.Pause{Mp.Pre{}, _, out} == Mp.Pause{Mp.Pre{}, Bytes.wire(Slice.drop(v, i)), out} : Mp.Step}
      {==}
    case False{}:
      +a = Slice.slice(v, 0, i)
      +r = Slice.drop(v, i)
      %Equal.sym(B.Bytes & B.Bytes, B.slice(Bytes.wire(v), 0, i), (Bytes.wire(v), Bytes.wire(a)), Slice.bridge(v, 0, i)) :
        {Mp.text.hold(i, _, out) == Mp.Pause{Mp.Content{}, Bytes.wire(r), parts(False{}, a, out)} : Mp.Step}
      %Equal.sym(B.Bytes, Mp.drop(Bytes.wire(v), i), Bytes.wire(r), Step.dropped(v, i)) :
        {Mp.Pause{Mp.Content{}, _, Mp.emit(U32.is_eq(i, 0), Bytes.wire(a), out)} == Mp.Pause{Mp.Content{}, Bytes.wire(r), parts(False{}, a, out)} : Mp.Step}
      %Equal.sym(U32, Slice.width_of(a), i, prefix_count(v, i, h)) :
        {Mp.Pause{Mp.Content{}, Bytes.wire(r), Mp.emit(U32.is_eq(i, 0), Bytes.wire(a), out)} ==
          Mp.Pause{Mp.Content{}, Bytes.wire(r), Mp.emit(U32.is_eq(_, 0), Bytes.wire(a), out)} : Mp.Step}
      {==}
