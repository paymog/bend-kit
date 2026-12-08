import Base
import ./json.bend as Json
import ./list-proof.bend as Wire
import ./structure-proof.bend as Tree
import ./value-model.bend as Model
import ./writer-proof.bend as Writer
import ./string-proof.bend as Text
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def ArrayRep(-v: Json.Val) -> Type:
  &xs: List<&1, Json.Val> -> {Json.Arr{xs} == v : Json.Val}

def ObjectRep(-v: Json.Val) -> Type:
  &xs: List<&1, Bytes.Bytes & Json.Val> -> {Json.Obj{xs} == v : Json.Val}

def array.prepend(h: Json.Val, -tail: Json.Val, r: ArrayRep(tail)) -> ArrayRep(Model.array.cons(h, tail)):
  match r:
    case Tuple{xs, eq}:
      (h <> xs, (%eq : {Json.Arr{h <> xs} == Model.array.cons(h, _) : Json.Val}; {==}))

def object.prepend(k: Bytes.Bytes, h: Json.Val, -tail: Json.Val, r: ObjectRep(tail)) -> ObjectRep(Model.object.cons(k, h, tail)):
  match r:
    case Tuple{xs, eq}:
      ((k, h) <> xs, (%eq : {Json.Obj{(k, h) <> xs} == Model.object.cons(k, h, _) : Json.Val}; {==}))

def array.rep(xs: List<&2, Tree.Value>) -> ArrayRep(Model.reify(Tree.ArrayOf{xs})):
  match xs:
    case Nil{}:
      (Nil{}, {==})
    case h <> +t:
      array.prepend(Model.reify(h), Model.reify(Tree.ArrayOf{t}), array.rep(t))

def object.rep(xs: List<&2, Tree.Field>) -> ObjectRep(Model.reify(Tree.ObjectOf{xs})):
  match xs:
    case Nil{}:
      (Nil{}, {==})
    case Tree.Field{k, h} <> +t:
      object.prepend(Model.pack(k), Model.reify(h), Model.reify(Tree.ObjectOf{t}), object.rep(t))

def array.step(-h: Json.Val, -t: Json.Val, +first: Bool, -w: Json.W, r: ArrayRep(t)) -> {Json.encb.go(t, False{}, Json.encb.go(h, True{}, Json.w.lead(first, 91, w))) == Json.encb.go(Model.array.cons(h, t), first, w) : Json.W}:
  match r:
    case Tuple{xs, eq}:
      %eq : {Json.encb.go(_, False{}, Json.encb.go(h, True{}, Json.w.lead(first, 91, w))) == Json.encb.go(Model.array.cons(h, _), first, w) : Json.W}
      {==}

def object.step(-k: Bytes.Bytes, -h: Json.Val, -t: Json.Val, +first: Bool, -w: Json.W, r: ObjectRep(t)) -> {Json.encb.go(t, False{}, Json.encb.go(h, True{}, Json.w.put(Json.w.str(k, Json.w.lead(first, 123, w)), 58))) == Json.encb.go(Model.object.cons(k, h, t), first, w) : Json.W}:
  match r:
    case Tuple{xs, eq}:
      %eq : {Json.encb.go(_, False{}, Json.encb.go(h, True{}, Json.w.put(Json.w.str(k, Json.w.lead(first, 123, w)), 58))) == Json.encb.go(Model.object.cons(k, h, _), first, w) : Json.W}
      {==}

def array.lead(first: Bool, +ts: List<&2, Tree.Token>, -w: Json.W) -> {Writer.feed(Wire.render(ts), Json.w.lead(first, 91, w)) == Writer.feed(Wire.render(Tree.punct(first, Tree.BeginArray{}) <> ts), w) : Json.W}:
  match first:
    case True{}:
      {==}
    case False{}:
      {==}

def object.lead(first: Bool, +ts: List<&2, Tree.Token>, -w: Json.W) -> {Writer.feed(Wire.render(ts), Json.w.lead(first, 123, w)) == Writer.feed(Wire.render(Tree.punct(first, Tree.BeginObject{}) <> ts), w) : Json.W}:
  match first:
    case True{}:
      {==}
    case False{}:
      {==}

def empty.array(first: Bool, +ts: List<&2, Tree.Token>, -w: Json.W) -> {Writer.feed(Wire.render(Tree.close(first, Tree.BeginArray{}, Tree.EndArray{}, ts)), w) == Writer.feed(Wire.render(ts), Json.w.close(first, 91, 93, w)) : Json.W}:
  match first:
    case True{}:
      {==}
    case False{}:
      {==}

def empty.object(first: Bool, +ts: List<&2, Tree.Token>, -w: Json.W) -> {Writer.feed(Wire.render(Tree.close(first, Tree.BeginObject{}, Tree.EndObject{}, ts)), w) == Writer.feed(Wire.render(ts), Json.w.close(first, 123, 125, w)) : Json.W}:
  match first:
    case True{}:
      {==}
    case False{}:
      {==}

def fits(s: List<&2, U32>, lim: Nat) -> Data:
  MNat.lt(Nat.add(String.length(Model.byte.text(s)), 3n), lim)

def inputs(v: Tree.Value, +lim: Nat) -> Type:
  match v:
    case Tree.Leaf{Tree.SNumber{+s}}:
      Model.octets(s) & fits(s, lim)
    case Tree.Leaf{Tree.SText{+s}}:
      Model.octets(s) & fits(s, lim)
    case Tree.Leaf{l}:
      Unit
    case Tree.ArrayOf{Nil{}}:
      Unit
    case Tree.ArrayOf{h <> t}:
      inputs(h, lim) & inputs(Tree.ArrayOf{t}, lim)
    case Tree.ObjectOf{Nil{}}:
      Unit
    case Tree.ObjectOf{Tree.Field{+k, h} <> t}:
      Model.octets(k) & fits(k, lim) & inputs(h, lim) & inputs(Tree.ObjectOf{t}, lim)

def Output(-v: Tree.Value, -first: Bool, -tail: List<&2, Tree.Token>, -w: Json.W) -> Type:
  {Writer.feed(Wire.render(Tree.emit(v, first, tail)), w) == Writer.feed(Wire.render(tail), Json.encb.go(Model.reify(v), first, w)) : Json.W}

def array.output(+item: Tree.Value, +t: List<&2, Tree.Value>, +first: Bool, +tail: List<&2, Tree.Token>, -w: Json.W,
  head: Output(item, True{}, Tree.emit(Tree.ArrayOf{t}, False{}, tail), Json.w.lead(first, 91, w)),
  rest: Output(Tree.ArrayOf{t}, False{}, tail, Json.encb.go(Model.reify(item), True{}, Json.w.lead(first, 91, w)))) ->
  Output(Tree.ArrayOf{item <> t}, first, tail, w):
  +suffix = Tree.emit(Tree.ArrayOf{t}, False{}, tail)
  -next = Json.w.lead(first, 91, w)
  -mid = Json.encb.go(Model.reify(item), True{}, next)
  %array.lead(first, Tree.emit(item, True{}, suffix), w) : {_ == Writer.feed(Wire.render(tail), Json.encb.go(Model.array.cons(Model.reify(item), Model.reify(Tree.ArrayOf{t})), first, w)) : Json.W}
  %array.step(Model.reify(item), Model.reify(Tree.ArrayOf{t}), first, w, array.rep(t)) : {Writer.feed(Wire.render(Tree.emit(item, True{}, suffix)), next) == Writer.feed(Wire.render(tail), _) : Json.W}
  %Equal.sym(Json.W, Writer.feed(Wire.render(Tree.emit(item, True{}, suffix)), next), Writer.feed(Wire.render(suffix), mid), head) : {_ == Writer.feed(Wire.render(tail), Json.encb.go(Model.reify(Tree.ArrayOf{t}), False{}, mid)) : Json.W}
  rest

def object.value.writer(+k: List<&2, U32>, +first: Bool, w: Json.W) -> Json.W:
  Json.w.put(Json.w.str(Model.pack(k), Json.w.lead(first, 123, w)), 58)

def join5(-a: Json.W, -b: Json.W, -c: Json.W, -d: Json.W, -e: Json.W, -f: Json.W, ab: {b == a : Json.W}, bc: {b == c : Json.W}, cd: {c == d : Json.W}, de: {d == e : Json.W}, ef: {e == f : Json.W}) -> {a == f : Json.W}:
  %ab : {_ == f : Json.W}
  %ef : {b == _ : Json.W}
  %de : {b == _ : Json.W}
  %cd : {b == _ : Json.W}
  bc

def object.key.output(+k: List<&2, U32>, +tail: List<&2, Tree.Token>, +first: Bool, -w: Json.W, +lim: Nat, upper: MNat.le(lim, Lemmas.pow2(32n)), octets: Model.octets(k), cap: fits(k, lim)) -> {Writer.feed(Wire.render(Tree.ScalarOf{Tree.SText{k}} <> Tree.Colon{} <> tail), Json.w.lead(first, 123, w)) == Writer.feed(Wire.render(tail), object.value.writer(k, first, w)) : Json.W}:
  Writer.string.output(k, 58 <> Wire.render(tail), Json.w.lead(first, 123, w), lim, upper, octets, cap)

def object.finish(+k: List<&2, U32>, -head: Json.Val, -rest: Json.Val, +first: Bool, -w: Json.W, +xs: List<&2, U32>, r: ObjectRep(rest)) -> {Writer.feed(xs, Json.encb.go(rest, False{}, Json.encb.go(head, True{}, object.value.writer(k, first, w)))) == Writer.feed(xs, Json.encb.go(Model.object.cons(Model.pack(k), head, rest), first, w)) : Json.W}:
  %object.step(Model.pack(k), head, rest, first, w, r) : {Writer.feed(xs, Json.encb.go(rest, False{}, Json.encb.go(head, True{}, object.value.writer(k, first, w)))) == Writer.feed(xs, _) : Json.W}
  {==}

def object.assemble(+k: List<&2, U32>, +value: List<&2, Tree.Token>, +suffix: List<&2, Tree.Token>, +tail: List<&2, Tree.Token>, -v: Json.Val, -t: Json.Val, +first: Bool, -w: Json.W,
  +lim: Nat, upper: MNat.le(lim, Lemmas.pow2(32n)), octets: Model.octets(k), cap: fits(k, lim), rep: ObjectRep(t),
  head: {Writer.feed(Wire.render(value), object.value.writer(k, first, w)) == Writer.feed(Wire.render(suffix), Json.encb.go(v, True{}, object.value.writer(k, first, w))) : Json.W},
  rest: {Writer.feed(Wire.render(suffix), Json.encb.go(v, True{}, object.value.writer(k, first, w))) == Writer.feed(Wire.render(tail), Json.encb.go(t, False{}, Json.encb.go(v, True{}, object.value.writer(k, first, w)))) : Json.W}) ->
  {Writer.feed(Wire.render(Tree.punct(first, Tree.BeginObject{}) <> Tree.ScalarOf{Tree.SText{k}} <> Tree.Colon{} <> value), w) == Writer.feed(Wire.render(tail), Json.encb.go(Model.object.cons(Model.pack(k), v, t), first, w)) : Json.W}:
  -lead = Json.w.lead(first, 123, w)
  -next = object.value.writer(k, first, w)
  -mid = Json.encb.go(v, True{}, next)
  -end = Json.encb.go(t, False{}, mid)
  -whole = Json.encb.go(Model.object.cons(Model.pack(k), v, t), first, w)
  # Annotated: an unannotated cons let overflows the checker stack (bendlang/bend#1071).
  +field = {Tree.ScalarOf{Tree.SText{k}} <> Tree.Colon{} <> value : List<&2, Tree.Token>}
  +dest = Wire.render(tail)
  join5(Writer.feed(Wire.render(Tree.punct(first, Tree.BeginObject{}) <> field), w),
    Writer.feed(Wire.render(field), lead), Writer.feed(Wire.render(value), next),
    Writer.feed(Wire.render(suffix), mid), Writer.feed(dest, end), Writer.feed(dest, whole),
    object.lead(first, field, w), object.key.output(k, value, first, w, lim, upper, octets, cap), head, rest,
    object.finish(k, v, t, first, w, dest, rep))

def object.output(+k: List<&2, U32>, +item: Tree.Value, +t: List<&2, Tree.Field>, +first: Bool, +tail: List<&2, Tree.Token>, -w: Json.W,
  +lim: Nat, upper: MNat.le(lim, Lemmas.pow2(32n)), octets: Model.octets(k), cap: fits(k, lim),
  head: Output(item, True{}, Tree.emit(Tree.ObjectOf{t}, False{}, tail), object.value.writer(k, first, w)),
  rest: Output(Tree.ObjectOf{t}, False{}, tail, Json.encb.go(Model.reify(item), True{}, object.value.writer(k, first, w)))) ->
  Output(Tree.ObjectOf{Tree.Field{k, item} <> t}, first, tail, w):
  +suffix = Tree.emit(Tree.ObjectOf{t}, False{}, tail)
  object.assemble(k, Tree.emit(item, True{}, suffix), suffix, tail, Model.reify(item), Model.reify(Tree.ObjectOf{t}), first, w,
    lim, upper, octets, cap, object.rep(t), head, rest)

def output.go(+v: Tree.Value, +first: Bool, +tail: List<&2, Tree.Token>, -w: Json.W, +lim: Nat, +upper: MNat.le(lim, Lemmas.pow2(32n)), h: inputs(v, lim)) -> Output(v, first, tail, w):
  match v:
    case Tree.Leaf{Tree.SNull{}}:
      {==}
    case Tree.Leaf{Tree.SFlag{True{}}}:
      {==}
    case Tree.Leaf{Tree.SFlag{False{}}}:
      {==}
    case Tree.Leaf{Tree.SNumber{+s}}:
      match h:
        case Tuple{octets, cap}:
          Writer.number.output(s, Wire.render(tail), w, lim, upper, octets, cap)
    case Tree.Leaf{Tree.SText{+s}}:
      match h:
        case Tuple{octets, cap}:
          Writer.string.output(s, Wire.render(tail), w, lim, upper, octets, cap)
    case Tree.ArrayOf{Nil{}}:
      empty.array(first, tail, w)
    case Tree.ArrayOf{+item <> +t}:
      match h:
        case Tuple{head, rest}:
          +suffix = Tree.emit(Tree.ArrayOf{t}, False{}, tail)
          -next = Json.w.lead(first, 91, w)
          array.output(item, t, first, tail, w, output.go(item, True{}, suffix, next, lim, upper, head),
            output.go(Tree.ArrayOf{t}, False{}, tail, Json.encb.go(Model.reify(item), True{}, next), lim, upper, rest))
    case Tree.ObjectOf{Nil{}}:
      empty.object(first, tail, w)
    case Tree.ObjectOf{Tree.Field{+k, +item} <> +t}:
      match h:
        case Tuple{octets, Tuple{cap, Tuple{head, rest}}}:
          +suffix = Tree.emit(Tree.ObjectOf{t}, False{}, tail)
          -next = object.value.writer(k, first, w)
          object.output(k, item, t, first, tail, w, lim, upper, octets, cap, output.go(item, True{}, suffix, next, lim, upper, head),
            output.go(Tree.ObjectOf{t}, False{}, tail, Json.encb.go(Model.reify(item), True{}, next), lim, upper, rest))

def output(+v: Tree.Value, +lim: Nat, upper: MNat.le(lim, Lemmas.pow2(32n)), h: inputs(v, lim)) -> {Json.w.done(Writer.feed(Wire.encode(v), Json.w.new())) == Json.encode.bytes(Model.reify(v)) : Bytes.Bytes}:
  %output.go(v, True{}, Nil{}, Json.w.new(), lim, upper, h) : {Json.w.done(Writer.feed(Wire.encode(v), Json.w.new())) == Json.w.done(_) : Bytes.Bytes}
  {==}
