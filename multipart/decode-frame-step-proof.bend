import Base
import bend-kit-bytes@0.4.6.0/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./scan-proof.bend as Scan
import ./packed-append-proof.bend as Bytes
import ./packed-slice-proof.bend as Slice
import ./parser-step-proof.bend as Step

def pre_open(+v: Bytes.View, +delim: String, +dlen: U32, +i: U32, -out: List<&1, Mp.Item>,
    found: {B.find(Bytes.wire(v), delim) == (Bytes.wire(v), Some{i}) : B.Bytes & Maybe<&2, U32>},
    ok: {Mp.suffix.at(Bytes.wire(v), i, dlen) == (Bytes.wire(v), 0) : B.Bytes & U32}) ->
    {Mp.step(Mp.Pre{}, delim, dlen, Bytes.wire(v), out) ==
      Mp.More{Mp.After{}, Bytes.wire(Slice.slice(v, U32.add(i, dlen), 4294967295)), out} : Mp.Step}:
  +j = U32.add(i, dlen)
  %Equal.sym(B.Bytes & Maybe<&2, U32>, Mp.search(delim, Bytes.wire(v)), (Bytes.wire(v), Some{i}),
      Equal.trans(B.Bytes & Maybe<&2, U32>, Mp.search(delim, Bytes.wire(v)), B.find(Bytes.wire(v), delim), (Bytes.wire(v), Some{i}), Scan.find(delim, Bytes.wire(v)), found)) :
    {Mp.pre.hit(dlen, _, out) == Mp.More{Mp.After{}, Bytes.wire(Slice.slice(v, j, 4294967295)), out} : Mp.Step}
  %Equal.sym(B.Bytes & U32, Mp.suffix.at(Bytes.wire(v), i, dlen), (Bytes.wire(v), 0), ok) :
    {Mp.pre.kind(_, i, dlen, out) == Mp.More{Mp.After{}, Bytes.wire(Slice.slice(v, j, 4294967295)), out} : Mp.Step}
  %Equal.sym(B.Bytes, Mp.drop(Bytes.wire(v), j), Bytes.wire(Slice.slice(v, j, 4294967295)), Step.dropped(v, j)) :
    {Mp.More{Mp.After{}, _, out} == Mp.More{Mp.After{}, Bytes.wire(Slice.slice(v, j, 4294967295)), out} : Mp.Step}
  {==}

def after_close(+v: Bytes.View, +delim: String, +dlen: U32, -out: List<&1, Mp.Item>,
    dash: {B.starts_with(Bytes.wire(v), "--") == (Bytes.wire(v), True{}) : B.Bytes & Bool}) ->
    {Mp.step(Mp.After{}, delim, dlen, Bytes.wire(v), out) == Mp.More{Mp.End{}, B.new(0), out} : Mp.Step}:
  %Equal.sym(B.Bytes & Bool, B.starts_with(Bytes.wire(v), "--"), (Bytes.wire(v), True{}), dash) :
    {Mp.after.dash(_, out) == Mp.More{Mp.End{}, B.new(0), out} : Mp.Step}
  {==}

def after_open(+v: Bytes.View, +delim: String, +dlen: U32, +i: U32, -out: List<&1, Mp.Item>,
    dash: {B.starts_with(Bytes.wire(v), "--") == (Bytes.wire(v), False{}) : B.Bytes & Bool},
    line: {B.find(Bytes.wire(v), "\r\n") == (Bytes.wire(v), Some{i}) : B.Bytes & Maybe<&2, U32>}) ->
    {Mp.step(Mp.After{}, delim, dlen, Bytes.wire(v), out) == Mp.More{Mp.Heads{}, Bytes.wire(Slice.slice(v, i, 4294967295)), out} : Mp.Step}:
  %Equal.sym(B.Bytes & Bool, B.starts_with(Bytes.wire(v), "--"), (Bytes.wire(v), False{}), dash) :
    {Mp.after.dash(_, out) == Mp.More{Mp.Heads{}, Bytes.wire(Slice.slice(v, i, 4294967295)), out} : Mp.Step}
  %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(v), "\r\n"), (Bytes.wire(v), Some{i}), line) :
    {Mp.after.line(_, out) == Mp.More{Mp.Heads{}, Bytes.wire(Slice.slice(v, i, 4294967295)), out} : Mp.Step}
  %Equal.sym(B.Bytes, Mp.drop(Bytes.wire(v), i), Bytes.wire(Slice.slice(v, i, 4294967295)), Step.dropped(v, i)) :
    {Mp.More{Mp.Heads{}, _, out} == Mp.More{Mp.Heads{}, Bytes.wire(Slice.slice(v, i, 4294967295)), out} : Mp.Step}
  {==}

def head(+v: Bytes.View, +delim: String, +dlen: U32, +j: U32, -out: List<&1, Mp.Item>, +bound: Nat, -item: Mp.Item,
    canonical: Bytes.Canonical(v), room: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    found: {B.find(Bytes.wire(v), "\r\n\r\n") == (Bytes.wire(v), Some{j}) : B.Bytes & Maybe<&2, U32>},
    sized: {U32.is_lt(Mp.MAX_HEAD(), j) == False{} : Bool},
    parsed: {Mp.head.parse(Step.text_of(v, 2, U32.sub(U32.max(j, 2), 2))) == Done{item} : Result<&1, &1, String, Mp.Item>}) ->
    {Mp.step(Mp.Heads{}, delim, dlen, Bytes.wire(v), out) ==
      Mp.More{Mp.Content{}, Bytes.wire(Slice.slice(v, U32.add(j, 4), 4294967295)), Con{item, out}} : Mp.Step}:
  +k = U32.add(j, 4)
  %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(Bytes.wire(v), "\r\n\r\n"), (Bytes.wire(v), Some{j}), found) :
    {Mp.heads.found(_, out) == Mp.More{Mp.Content{}, Bytes.wire(Slice.slice(v, k, 4294967295)), Con{item, out}} : Mp.Step}
  %Equal.sym(Bool, U32.is_lt(Mp.MAX_HEAD(), j), False{}, sized) :
    {Mp.heads.checked(_, Bytes.wire(v), j, out) == Mp.More{Mp.Content{}, Bytes.wire(Slice.slice(v, k, 4294967295)), Con{item, out}} : Mp.Step}
  %Equal.sym(Mp.Step, Mp.heads.checked(False{}, Bytes.wire(v), j, out), Step.heads_model(False{}, v, j, out), Step.heads(False{}, v, j, out, bound, canonical, room, wide)) :
    {_ == Mp.More{Mp.Content{}, Bytes.wire(Slice.slice(v, k, 4294967295)), Con{item, out}} : Mp.Step}
  %Equal.sym(Result<&1, &1, String, Mp.Item>, Mp.head.parse(Step.text_of(v, 2, U32.sub(U32.max(j, 2), 2))), Done{item}, parsed) :
    {Mp.heads.item(_, Bytes.wire(Slice.slice(v, k, 4294967295)), out) == Mp.More{Mp.Content{}, Bytes.wire(Slice.slice(v, k, 4294967295)), Con{item, out}} : Mp.Step}
  {==}

def body(+v: Bytes.View, +delim: String, +dlen: U32, +i: U32, -out: List<&1, Mp.Item>,
    found: {B.find(Bytes.wire(v), delim) == (Bytes.wire(v), Some{i}) : B.Bytes & Maybe<&2, U32>},
    ok: {Mp.suffix.at(Bytes.wire(v), i, dlen) == (Bytes.wire(v), 0) : B.Bytes & U32}) ->
    {Mp.step(Mp.Content{}, delim, dlen, Bytes.wire(v), out) ==
      Mp.More{Mp.After{}, Bytes.wire(Slice.slice(v, U32.add(i, dlen), 4294967295)),
        Con{Mp.Tail{}, Mp.emit(U32.is_eq(i, 0), Bytes.wire(Slice.slice(v, 0, i)), out)}} : Mp.Step}:
  +j = U32.add(i, dlen)
  -next : List<&1, Mp.Item> = Con{Mp.Tail{}, Mp.emit(U32.is_eq(i, 0), Bytes.wire(Slice.slice(v, 0, i)), out)}
  %Equal.sym(B.Bytes & Maybe<&2, U32>, Mp.search(delim, Bytes.wire(v)), (Bytes.wire(v), Some{i}),
      Equal.trans(B.Bytes & Maybe<&2, U32>, Mp.search(delim, Bytes.wire(v)), B.find(Bytes.wire(v), delim), (Bytes.wire(v), Some{i}), Scan.find(delim, Bytes.wire(v)), found)) :
    {Mp.text.hit(dlen, _, out) == Mp.More{Mp.After{}, Bytes.wire(Slice.slice(v, j, 4294967295)), next} : Mp.Step}
  %Equal.sym(B.Bytes & U32, Mp.suffix.at(Bytes.wire(v), i, dlen), (Bytes.wire(v), 0), ok) :
    {Mp.text.kind(_, i, dlen, out) == Mp.More{Mp.After{}, Bytes.wire(Slice.slice(v, j, 4294967295)), next} : Mp.Step}
  %Equal.sym(B.Bytes & B.Bytes, B.slice(Bytes.wire(v), 0, i), (Bytes.wire(v), Bytes.wire(Slice.slice(v, 0, i))), Slice.bridge(v, 0, i)) :
    {Mp.text.cut(i, dlen, _, out) == Mp.More{Mp.After{}, Bytes.wire(Slice.slice(v, j, 4294967295)), next} : Mp.Step}
  %Equal.sym(B.Bytes, Mp.drop(Bytes.wire(v), j), Bytes.wire(Slice.slice(v, j, 4294967295)), Step.dropped(v, j)) :
    {Mp.More{Mp.After{}, _, next} == Mp.More{Mp.After{}, Bytes.wire(Slice.slice(v, j, 4294967295)), next} : Mp.Step}
  {==}
