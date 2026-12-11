import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./packed-append-proof.bend as Bytes
import bend-mathlib@0.8.0.0/list.bend as ListProof
import ./multipart.bend as Mp
import ./step-items-proof.bend as Items
import ./step-rank-proof.bend as Rank
import ./feed-budget-proof.bend as Budget
import ./collect-proof.bend as Collect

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


def Extends(+fuel: Nat, +d: String, +w: U32, -s: Mp.Step, -prior: List<&1, Mp.Item>) -> Type:
  {Mp.go(fuel, d, w, Items.append(s, prior)) == earlier(Mp.go(fuel, d, w, s), prior) : ResultItems()}

def paused(fuel: Nat, +d: String, +w: U32, +st: Mp.Stage, buf: B.Bytes, items: List<&1, Mp.Item>, -prior: List<&1, Mp.Item>) ->
    Extends(fuel, d, w, Mp.Pause{st, buf, items}, prior):
  match fuel:
    case 0n: stop(d, w, Mp.Pause{st, buf, items}, prior)
    case 1n+p: stop(d, w, Mp.Pause{st, buf, items}, prior)

def failed(fuel: Nat, +d: String, +w: U32, +err: String, -prior: List<&1, Mp.Item>) -> Extends(fuel, d, w, Mp.Bad{err}, prior):
  match fuel:
    case 0n: {==}
    case 1n+p: {==}

def Recur(+fuel: Nat, +d: String, +w: U32, +bound: Nat, -prior: List<&1, Mp.Item>) -> Type:
  @+st:Mp.Stage -> @+v:Bytes.View -> @items:List<&1, Mp.Item> ->
    Bytes.Canonical(v) -> Bytes.room(Bytes.count(v), bound) -> Extends(fuel, d, w, Mp.More{st, Bytes.wire(v), items}, prior)

def advance(+fuel: Nat, +d: String, +w: U32, -s: Mp.Step, +rank: Nat, +bound: Nat, -prior: List<&1, Mp.Item>,
    shape: Rank.Outcome<s, rank, bound>, next: Recur(fuel, d, w, bound, prior)) -> Extends(fuel, d, w, s, prior):
  match shape:
    case Rank.Failed{err, e}:
      %Equal.sym(Mp.Step, s, Mp.Bad{err}, e) : Extends(fuel, d, w, _, prior)
      failed(fuel, d, w, err, prior)
    case Rank.Paused{st, buf, items, e}:
      %Equal.sym(Mp.Step, s, Mp.Pause{st, buf, items}, e) : Extends(fuel, d, w, _, prior)
      paused(fuel, d, w, st, buf, items, prior)
    case Rank.Advanced{st, v, items, e, clean, fit, less}:
      %Equal.sym(Mp.Step, s, Mp.More{st, Bytes.wire(v), items}, e) : Extends(fuel, d, w, _, prior)
      next(st, v, items, clean, fit)

def go(fuel: Nat, +st: Mp.Stage, +d: String, +w: U32, +v: Bytes.View, out: List<&1, Mp.Item>, -prior: List<&1, Mp.Item>, +bound: Nat,
    cv: Bytes.Canonical(v), fv: Bytes.room(Bytes.count(v), bound), +wide: N.le(bound, L.pow2(32n)),
    +nf: N.lt(String.length(d), bound), +nf4: N.lt(4n, bound), +width: {U32.to_nat(w) == String.length(d) : Nat}, +credit: N.lt(2n, U32.to_nat(w))) ->
    Extends(fuel, d, w, Mp.More{st, Bytes.wire(v), out}, prior):
  match fuel:
    case 0n: stop(d, w, Mp.More{st, Bytes.wire(v), out}, prior)
    case 1n+ +p:
      -s = Mp.step(st, d, w, Bytes.wire(v), out)
      %Equal.sym(Mp.Step, Mp.step(st, d, w, Bytes.wire(v), List.append(&1, Mp.Item, out, prior)), Items.append(s, prior), step(st, d, w, v, out, prior)) :
        {Mp.go(p, d, w, _) == earlier(Mp.go(p, d, w, s), prior) : ResultItems()}
      advance(p, d, w, s, Rank.rank(st, v), bound, prior, Budget.progress(st, v, d, w, out, bound, cv, fv, wide, nf, nf4, width, credit),
        ns => tail => items => clean => fit => go(p, ns, d, w, tail, items, prior, bound, clean, fit, wide, nf, nf4, width, credit))

def collect_reverse(out: List<&1, Mp.Item>, -rest: List<&1, Mp.Item>, acc: List<&1, Mp.Item>, ps: List<&1, Mp.Part>) ->
    {Mp.collect(List.reverse.go(&1, Mp.Item, out, List.append(&1, Mp.Item, acc, rest)), ps) ==
      Mp.collect(rest, Mp.collect(List.reverse.go(&1, Mp.Item, out, acc), ps)) : List<&1, Mp.Part>}:
  match out:
    case Nil{}: Collect.items(acc, rest, ps)
    case Con{item, tail}: collect_reverse(tail, rest, Con{item, acc}, ps)

def collected(r: ResultItems(), prior: List<&1, Mp.Item>, ps: List<&1, Mp.Part>) ->
    {Mp.chunks.fed(earlier(r, prior), ps) == Mp.chunks.fed(r, Mp.collect(List.reverse(&1, Mp.Item, prior), ps)) :
      Result<&1, &1, String, Mp.Dec & List<&1, Mp.Part>>}:
  match r:
    case Fail{err}: {==}
    case Done{(dec, items)}:
      Equal.cong(List<&1, Mp.Part>, Result<&1, &1, String, Mp.Dec & List<&1, Mp.Part>>, parts => Done{(dec, parts)},
        Mp.collect(List.reverse.go(&1, Mp.Item, prior, items), ps), Mp.collect(items, Mp.collect(List.reverse(&1, Mp.Item, prior), ps)),
        collect_reverse(prior, items, Nil{}, ps))

def Collected() -> Type:
  Result<&1, &1, String, Mp.Dec & List<&1, Mp.Part>>

def run(+fuel: Nat, st: Mp.Stage, +d: String, +w: U32, v: Bytes.View, ps: List<&1, Mp.Part>) -> Collected():
  Mp.chunks.fed(Mp.go(fuel, d, w, Mp.More{st, Bytes.wire(v), Nil{}}), ps)

def lift_collect(-left: ResultItems(), right: ResultItems(), items: List<&1, Mp.Item>, ps: List<&1, Mp.Part>,
    e: {left == earlier(right, items) : ResultItems()}) ->
    {Mp.chunks.fed(left, ps) == Mp.chunks.fed(right, Mp.collect(List.reverse(&1, Mp.Item, items), ps)) : Collected()}:
  %Equal.sym(ResultItems(), left, earlier(right, items), e) :
    {Mp.chunks.fed(_, ps) == Mp.chunks.fed(right, Mp.collect(List.reverse(&1, Mp.Item, items), ps)) : Collected()}
  collected(right, items, ps)

def continue_at(+fuel: Nat, +st: Mp.Stage, +d: String, +w: U32, +v: Bytes.View, items: List<&1, Mp.Item>, ps: List<&1, Mp.Part>, +bound: Nat,
    valid: Bytes.Canonical(v), fits: Bytes.room(Bytes.count(v), bound), wide: N.le(bound, L.pow2(32n)),
    nf: N.lt(String.length(d), bound), nf4: N.lt(4n, bound), width: {U32.to_nat(w) == String.length(d) : Nat}, credit: N.lt(2n, U32.to_nat(w))) ->
    {Mp.chunks.fed(Mp.go(fuel, d, w, Mp.More{st, Bytes.wire(v), items}), ps) ==
      run(fuel, st, d, w, v, Mp.collect(List.reverse(&1, Mp.Item, items), ps)) : Collected()}:
  lift_collect(Mp.go(fuel, d, w, Mp.More{st, Bytes.wire(v), items}), Mp.go(fuel, d, w, Mp.More{st, Bytes.wire(v), Nil{}}), items, ps,
    go(fuel, st, d, w, v, Nil{}, items, bound, valid, fits, wide, nf, nf4, width, credit))
