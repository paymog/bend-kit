import Base
import ./hpack.bend as Hp
import ./hpack-field-plan.bend as Plan
import ./hpack-concat-layout.bend as Layout
import ./hpack-concat-model.bend as Model
import ../bytes/LAWS.bend as ByteLaws
import ./frame-header-proof.bend as Head
import ./frame-bytes-proof.bend as Wire
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-proof.bend as Buffer
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def reverse(a, -T: Kind(a), xs: List<a, T>, -acc: List<a, T>, -out: List<a, T>) ->
    {List.reverse.go(a, T, List.reverse.go(a, T, xs, acc), out) == List.reverse.go(a, T, acc, List.append(a, T, xs, out)) : List<a, T>}:
  match xs:
    case Nil{}: {==}
    case Con{h, tail}: reverse(a, T, tail, Con{h, acc}, out)

def append.nil(a, -T: Kind(a), xs: List<a, T>) -> {List.append(a, T, xs, Nil{}) == xs : List<a, T>}:
  match xs:
    case Nil{}: {==}
    case Con{h, tail}:
      %append.nil(a, T, tail) : {Con{h, List.append(a, T, tail, Nil{})} == Con{h, _} : List<a, T>}
      {==}

def unreverse(-T: Data, +xs: List<&2, T>) -> {List.reverse(&2, T, List.reverse(&2, T, xs)) == xs : List<&2, T>}:
  Equal.trans(List<&2, T>, List.reverse(&2, T, List.reverse(&2, T, xs)), List.append(&2, T, xs, Nil{}), xs,
    reverse(&2, T, xs, Nil{}, Nil{}), append.nil(&2, T, xs))

def join(pre: Layout.Pieces(), fields: Layout.Pieces()) -> Layout.Pieces():
  match pre:
    case Nil{}: fields
    case Con{head, tail}: Con{head, join(tail, fields)}

def buffers(+pre: Layout.Pieces(), +fields: Layout.Pieces()) ->
    {List.append(&1, Bytes.Bytes, Layout.buffers(pre), Layout.buffers(fields)) == Layout.buffers(join(pre, fields)) : List<&1, Bytes.Bytes>}:
  match pre:
    case Nil{}: {==}
    case Con{Tuple{+n, +t}, +tail}:
      %buffers(tail, fields) : {Con{Head.buf(n, t), List.append(&1, Bytes.Bytes, Layout.buffers(tail), Layout.buffers(fields))} == Con{Head.buf(n, t), _} : List<&1, Bytes.Bytes>}
      {==}

def text(+pre: Layout.Pieces(), +fields: Layout.Pieces()) -> {Model.text(join(pre, fields)) == Model.text(pre) ++ Model.text(fields) : String}:
  match pre:
    case Nil{}: {==}
    case Con{Tuple{+n, +t}, +tail}:
      +a = Wire.text(n, t)
      %Equal.sym(String, (a ++ Model.text(tail)) ++ Model.text(fields), a ++ (Model.text(tail) ++ Model.text(fields)), Packed.append_assoc(a, Model.text(tail), Model.text(fields))) :
        {a ++ Model.text(join(tail, fields)) == _ : String}
      %text(tail, fields) : {a ++ Model.text(join(tail, fields)) == a ++ _ : String}
      {==}

def canon(+pre: Layout.Pieces(), +fields: Layout.Pieces(), a: ByteLaws.all_canonical(Buffer.rl(pre)), b: ByteLaws.all_canonical(Buffer.rl(fields))) ->
    ByteLaws.all_canonical(Buffer.rl(join(pre, fields))):
  match pre:
    case Nil{}: b
    case Con{Tuple{n, t}, +tail}:
      (first, rest) = a
      (first, canon(tail, fields, rest, b))

def order(+pre: Layout.Pieces(), +fields: Layout.Pieces()) ->
    {List.reverse(&1, Bytes.Bytes, List.reverse.go(&1, Bytes.Bytes, Layout.buffers(fields), List.reverse(&1, Bytes.Bytes, Layout.buffers(pre)))) == Layout.buffers(join(pre, fields)) : List<&1, Bytes.Bytes>}:
  -a = Layout.buffers(pre)
  -b = Layout.buffers(fields)
  %Equal.sym(List<&1, Bytes.Bytes>, List.reverse(&1, Bytes.Bytes, List.reverse.go(&1, Bytes.Bytes, b, List.reverse(&1, Bytes.Bytes, a))),
    List.reverse.go(&1, Bytes.Bytes, List.reverse(&1, Bytes.Bytes, a), List.append(&1, Bytes.Bytes, b, Nil{})),
    reverse(&1, Bytes.Bytes, Layout.buffers(fields), List.reverse(&1, Bytes.Bytes, a), Nil{})) : {_ == Layout.buffers(join(pre, fields)) : List<&1, Bytes.Bytes>}
  %Equal.sym(List<&1, Bytes.Bytes>, List.append(&1, Bytes.Bytes, b, Nil{}), b, append.nil(&1, Bytes.Bytes, Layout.buffers(fields))) :
    {List.reverse.go(&1, Bytes.Bytes, List.reverse(&1, Bytes.Bytes, a), _) == Layout.buffers(join(pre, fields)) : List<&1, Bytes.Bytes>}
  %Equal.sym(List<&1, Bytes.Bytes>, List.reverse.go(&1, Bytes.Bytes, List.reverse(&1, Bytes.Bytes, a), b), List.append(&1, Bytes.Bytes, a, b),
    reverse(&1, Bytes.Bytes, Layout.buffers(pre), Nil{}, b)) : {_ == Layout.buffers(join(pre, fields)) : List<&1, Bytes.Bytes>}
  buffers(pre, fields)

def from(+xs: List<&2, Hp.Field>, +huff: Bool, +st: Hp.State, +en: Hp.State, -updates: List<&1, Bytes.Bytes>,
    -backward: List<&1, Bytes.Bytes>, -forward: List<&1, Bytes.Bytes>, -block: Bytes.Bytes,
    emitted: {Hp.encode.go(xs, huff, st, List.reverse(&1, Bytes.Bytes, updates)) == Some{(en, backward)} : Maybe<&1, Hp.State & List<&1, Bytes.Bytes>>},
    order: {List.reverse(&1, Bytes.Bytes, backward) == forward : List<&1, Bytes.Bytes>},
    packed: {Bytes.concat(forward) == block : Bytes.Bytes}) ->
    {Hp.encode.from((st, updates), xs, huff) == Some{(en, block)} : Maybe<&1, Hp.State & Bytes.Bytes>}:
  %Equal.sym(Maybe<&1, Hp.State & List<&1, Bytes.Bytes>>, Hp.encode.go(xs, huff, st, List.reverse(&1, Bytes.Bytes, updates)), Some{(en, backward)}, emitted) :
    {Maybe.map(&1, Hp.State & List<&1, Bytes.Bytes>, Hp.State & Bytes.Bytes, Hp.encode.finish, _) == Some{(en, block)} : Maybe<&1, Hp.State & Bytes.Bytes>}
  %Equal.sym(List<&1, Bytes.Bytes>, List.reverse(&1, Bytes.Bytes, backward), forward, order) :
    {Some{(en, Bytes.concat(_))} == Some{(en, block)} : Maybe<&1, Hp.State & Bytes.Bytes>}
  %packed : {Some{(en, Bytes.concat(forward))} == Some{(en, _)} : Maybe<&1, Hp.State & Bytes.Bytes>}
  {==}

def encoded(+xs: List<&2, Hp.Field>, +huff: Bool, +st: Hp.State, +es: Hp.State, +en: Hp.State,
    +pre: Layout.Pieces(), +fields: Layout.Pieces(), -block: Bytes.Bytes,
    prepared: {Hp.encode.prepare(st) == (es, Layout.buffers(pre)) : Hp.State & List<&1, Bytes.Bytes>},
    emitted: Plan.Emit(xs, huff, es, en, fields), ordered: {List.reverse(&1, Bytes.Bytes,
      List.reverse.go(&1, Bytes.Bytes, Layout.buffers(fields), List.reverse(&1, Bytes.Bytes, Layout.buffers(pre)))) == Layout.buffers(join(pre, fields)) : List<&1, Bytes.Bytes>},
    packed: {Bytes.concat(Layout.buffers(join(pre, fields))) == block : Bytes.Bytes}) ->
    {Hp.encode(xs, huff, st) == Some{(en, block)} : Maybe<&1, Hp.State & Bytes.Bytes>}:
  -head = Layout.buffers(pre)
  -tail = Layout.buffers(fields)
  %Equal.sym(Hp.State & List<&1, Bytes.Bytes>, Hp.encode.prepare(st), (es, head), prepared) :
    {Hp.encode.from(_, xs, huff) == Some{(en, block)} : Maybe<&1, Hp.State & Bytes.Bytes>}
  from(xs, huff, es, en, head, List.reverse.go(&1, Bytes.Bytes, tail, List.reverse(&1, Bytes.Bytes, head)), Layout.buffers(join(pre, fields)),
    block, emitted(List.reverse(&1, Bytes.Bytes, head)), ordered, packed)
