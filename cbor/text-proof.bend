import Base
import ./cbor.bend as Cbor
import ./model.bend as Model
import ./value-model.bend as V
import ./writer-proof.bend as Writer
import ./utf8-proof.bend as U8
import ../bytes/bytes.bend as LocalBytes
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# text.check of a packed payload hands the payload back with its verdict.
def text.pair(+xs: List<&2, U32>) -> {Cbor.text.check(Model.pack(xs)) == (Model.pack(xs), V.snd(Cbor.text.check(Model.pack(xs)))) : Bytes.Bytes & Bool}:
  +s = Model.byte.text(xs)
  +T = Packed.from_string(s)
  +cnt = LocalBytes.count(s, 0)
  -B = {Bytes.Bytes{cnt, Tree.reify(U32, T)} : Bytes.Bytes}
  %Writer.canonical(s) : {Cbor.text.check(_) == (_, V.snd(Cbor.text.check(_))) : Bytes.Bytes & Bool}
  %Equal.sym(Bytes.Bytes & Bool, Cbor.text.check(B), (B, U8.res(Cbor.utf8.check(Tree.reify(U32, T), 0, cnt))), U8.check.arr(cnt, T)) : {_ == (B, V.snd(_)) : Bytes.Bytes & Bool}
  {==}

def text.ok(+xs: List<&2, U32>, okt: {V.snd(Cbor.text.check(Model.pack(xs))) == True{} : Bool}) -> {Cbor.text.check(Model.pack(xs)) == (Model.pack(xs), True{}) : Bytes.Bytes & Bool}:
  -tc = Cbor.text.check(Model.pack(xs))
  %okt : {Cbor.text.check(Model.pack(xs)) == (Model.pack(xs), _) : Bytes.Bytes & Bool}
  text.pair(xs)

def text.plan(+xs: List<&2, U32>, okt: {V.snd(Cbor.text.check(Model.pack(xs))) == True{} : Bool}) -> {Some{Cbor.PString{3, Model.pack(xs)}} == Cbor.plan.text(Cbor.text.check(Model.pack(xs))) : Maybe<&1, Cbor.Plan>}:
  %Equal.sym(Bytes.Bytes & Bool, Cbor.text.check(Model.pack(xs)), (Model.pack(xs), True{}), text.ok(xs, okt)) : {Some{Cbor.PString{3, Model.pack(xs)}} == Cbor.plan.text(_) : Maybe<&1, Cbor.Plan>}
  {==}
