import Base
import ./packed-append-proof.bend as Bytes
import bend-mathlib@0.8.0.0/list.bend as ListProof
import ./multipart.bend as Mp
import ./step-items-proof.bend as Items

def join(s: Mp.Step, -out: List<&1, Mp.Item>, -prior: List<&1, Mp.Item>) ->
    {Items.append(Items.append(s, out), prior) == Items.append(s, List.append(&1, Mp.Item, out, prior)) : Mp.Step}:
  match s:
    case Mp.Bad{e}: {==}
    case Mp.More{st, buf, emitted}:
      Equal.cong(List<&1, Mp.Item>, Mp.Step, xs => Mp.More{st, buf, xs}, List.append(&1, Mp.Item, List.append(&1, Mp.Item, emitted, out), prior),
        List.append(&1, Mp.Item, emitted, List.append(&1, Mp.Item, out, prior)), ListProof.append_assoc(&1, Mp.Item, emitted, out, prior))
    case Mp.Pause{st, buf, emitted}:
      Equal.cong(List<&1, Mp.Item>, Mp.Step, xs => Mp.Pause{st, buf, xs}, List.append(&1, Mp.Item, List.append(&1, Mp.Item, emitted, out), prior),
        List.append(&1, Mp.Item, emitted, List.append(&1, Mp.Item, out, prior)), ListProof.append_assoc(&1, Mp.Item, emitted, out, prior))

def step(+st: Mp.Stage, +d: String, +w: U32, +v: Bytes.View, -out: List<&1, Mp.Item>, -prior: List<&1, Mp.Item>) ->
    {Mp.step(st, d, w, Bytes.wire(v), List.append(&1, Mp.Item, out, prior)) == Items.append(Mp.step(st, d, w, Bytes.wire(v), out), prior) : Mp.Step}:
  zero = Mp.step(st, d, w, Bytes.wire(v), Nil{})
  -both = List.append(&1, Mp.Item, out, prior)
  %Equal.sym(Mp.Step, Mp.step(st, d, w, Bytes.wire(v), both), Items.append(zero, both), Items.step(st, d, w, Bytes.wire(v), both)) :
    {_ == Items.append(Mp.step(st, d, w, Bytes.wire(v), out), prior) : Mp.Step}
  %Equal.sym(Mp.Step, Mp.step(st, d, w, Bytes.wire(v), out), Items.append(zero, out), Items.step(st, d, w, Bytes.wire(v), out)) :
    {Items.append(zero, both) == Items.append(_, prior) : Mp.Step}
  Equal.sym(Mp.Step, Items.append(Items.append(zero, out), prior), Items.append(zero, both), join(zero, out, prior))

def rev_append(xs: List<&1, Mp.Item>, -ys: List<&1, Mp.Item>, -acc: List<&1, Mp.Item>) ->
    {List.reverse.go(&1, Mp.Item, List.append(&1, Mp.Item, xs, ys), acc) ==
      List.reverse.go(&1, Mp.Item, ys, List.reverse.go(&1, Mp.Item, xs, acc)) : List<&1, Mp.Item>}:
  match xs:
    case Nil{}: {==}
    case Con{x, rest}: rev_append(rest, ys, Con{x, acc})

def ResultItems() -> Type:
  Result<&1, &1, String, Mp.Dec & List<&1, Mp.Item>>

def earlier(r: ResultItems(), out: List<&1, Mp.Item>) -> ResultItems():
  match r:
    case Fail{e}: Fail{e}
    case Done{(dec, items)}: Done{(dec, List.reverse.go(&1, Mp.Item, out, items))}

def stop(+d: String, +w: U32, s: Mp.Step, -out: List<&1, Mp.Item>) ->
    {Mp.go.stop(d, w, Items.append(s, out)) == earlier(Mp.go.stop(d, w, s), out) : ResultItems()}:
  match s:
    case Mp.Bad{e}: {==}
    case Mp.More{st, buf, items}:
      Equal.cong(List<&1, Mp.Item>, ResultItems(), a => Done{(Mp.Dec{d, w, st, buf}, a)},
        List.reverse(&1, Mp.Item, List.append(&1, Mp.Item, items, out)), List.reverse.go(&1, Mp.Item, out, List.reverse(&1, Mp.Item, items)), rev_append(items, out, Nil{}))
    case Mp.Pause{st, buf, items}:
      Equal.cong(List<&1, Mp.Item>, ResultItems(), a => Done{(Mp.Dec{d, w, st, buf}, a)},
        List.reverse(&1, Mp.Item, List.append(&1, Mp.Item, items, out)), List.reverse.go(&1, Mp.Item, out, List.reverse(&1, Mp.Item, items)), rev_append(items, out, Nil{}))

