import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./go-items-proof.bend as Go
import ./step-rank-proof.bend as Rank
import ./feed-fuel-proof.bend as Fuel
import ./feed-budget-proof.bend as Budget
import ./frame-fuel-proof.bend as Frame
import ./parser-step-proof.bend as Step

def finish(f: Nat, +st: Mp.Stage, +d: String, +w: U32, -v: B.Bytes, -items: List<&1, Mp.Item>) ->
    {Mp.go(f, d, w, Mp.Pause{st, v, items}) == Done{(Mp.Dec{d, w, st, v}, List.reverse(&1, Mp.Item, items))} : Go.ResultItems()}:
  match f:
    case 0n: {==}
    case 1n+p: {==}

def bad(f: Nat, +d: String, +w: U32, +e: String) -> {Mp.go(f, d, w, Mp.Bad{e}) == Fail{e} : Go.ResultItems()}:
  match f:
    case 0n: {==}
    case 1n+p: {==}

def run_step(+fuel: Nat, +st: Mp.Stage, +d: String, +w: U32, +v: Bytes.View, -ps: List<&1, Mp.Part>) ->
    {Go.run(1n+fuel, st, d, w, v, ps) == Mp.chunks.fed(Mp.go(fuel, d, w, Mp.step(st, d, w, Bytes.wire(v), Nil{})), ps) : Go.Collected()}:
  {==}

def Continue(+fuel: Nat, +st: Mp.Stage, +d: String, +w: U32, +v: Bytes.View, +next: Mp.Stage, +buf: Bytes.View,
    -ps: List<&1, Mp.Part>, -new: List<&1, Mp.Part>) -> Type:
  {Go.run(1n+fuel, st, d, w, v, ps) == Go.run(fuel, next, d, w, buf, new) : Go.Collected()}

def advance(+fuel: Nat, +st: Mp.Stage, +d: String, +w: U32, +v: Bytes.View, +next: Mp.Stage, +buf: Bytes.View, items: List<&1, Mp.Item>,
    ps: List<&1, Mp.Part>, -new: List<&1, Mp.Part>, +bound: Nat,
    valid: Bytes.Canonical(buf), fit: Bytes.room(Bytes.count(buf), bound), wide: N.le(bound, L.pow2(32n)),
    nf: N.lt(String.length(d), bound), nf4: N.lt(4n, bound), width: {U32.to_nat(w) == String.length(d) : Nat}, credit: N.lt(2n, U32.to_nat(w)),
    e: {Mp.step(st, d, w, Bytes.wire(v), Nil{}) == Mp.More{next, Bytes.wire(buf), items} : Mp.Step},
    collect: {Mp.collect(List.reverse(&1, Mp.Item, items), ps) == new : List<&1, Mp.Part>}) -> Continue(fuel, st, d, w, v, next, buf, ps, new):
  %Equal.sym(Mp.Step, Mp.step(st, d, w, Bytes.wire(v), Nil{}), Mp.More{next, Bytes.wire(buf), items}, e) :
    {Mp.chunks.fed(Mp.go(fuel, d, w, _), ps) == Go.run(fuel, next, d, w, buf, new) : Go.Collected()}
  %collect :
    {Mp.chunks.fed(Mp.go(fuel, d, w, Mp.More{next, Bytes.wire(buf), items}), ps) == Go.run(fuel, next, d, w, buf, _) : Go.Collected()}
  Go.continue_at(fuel, next, d, w, buf, items, ps, bound, valid, fit, wide, nf, nf4, width, credit)

def pause(+fuel: Nat, +st: Mp.Stage, +d: String, +w: U32, +v: Bytes.View, +next: Mp.Stage, -buf: B.Bytes, -items: List<&1, Mp.Item>,
    -ps: List<&1, Mp.Part>, -new: List<&1, Mp.Part>, e: {Mp.step(st, d, w, Bytes.wire(v), Nil{}) == Mp.Pause{next, buf, items} : Mp.Step},
    collect: {Mp.collect(List.reverse(&1, Mp.Item, items), ps) == new : List<&1, Mp.Part>}) ->
    {Go.run(1n+fuel, st, d, w, v, ps) == Done{(Mp.Dec{d, w, next, buf}, new)} : Go.Collected()}:
  %Equal.sym(Mp.Step, Mp.step(st, d, w, Bytes.wire(v), Nil{}), Mp.Pause{next, buf, items}, e) :
    {Mp.chunks.fed(Mp.go(fuel, d, w, _), ps) == Done{(Mp.Dec{d, w, next, buf}, new)} : Go.Collected()}
  %Equal.sym(Go.ResultItems(), Mp.go(fuel, d, w, Mp.Pause{next, buf, items}), Done{(Mp.Dec{d, w, next, buf}, List.reverse(&1, Mp.Item, items))},
    finish(fuel, next, d, w, buf, items)) : {Mp.chunks.fed(_, ps) == Done{(Mp.Dec{d, w, next, buf}, new)} : Go.Collected()}
  %collect : {Done{(Mp.Dec{d, w, next, buf}, Mp.collect(List.reverse(&1, Mp.Item, items), ps))} == Done{(Mp.Dec{d, w, next, buf}, _)} : Go.Collected()}
  {==}

def reject(+fuel: Nat, +st: Mp.Stage, +d: String, +w: U32, +v: Bytes.View, -ps: List<&1, Mp.Part>, +error: String,
    e: {Mp.step(st, d, w, Bytes.wire(v), Nil{}) == Mp.Bad{error} : Mp.Step}) ->
    {Go.run(1n+fuel, st, d, w, v, ps) == Fail{error} : Go.Collected()}:
  %Equal.sym(Mp.Step, Mp.step(st, d, w, Bytes.wire(v), Nil{}), Mp.Bad{error}, e) : {Mp.chunks.fed(Mp.go(fuel, d, w, _), ps) == Fail{error} : Go.Collected()}
  %Equal.sym(Go.ResultItems(), Mp.go(fuel, d, w, Mp.Bad{error}), Fail{error}, bad(fuel, d, w, error)) :
    {Mp.chunks.fed(_, ps) == Fail{error} : Go.Collected()}
  {==}

def compare(+f: Nat, +g: Nat, +st: Mp.Stage, +d: String, +w: U32, +v: Bytes.View, -ps: List<&1, Mp.Part>,
    a: Budget.Settled(f, d, w, Mp.More{st, Bytes.wire(v), Nil{}}), b: Budget.Settled(g, d, w, Mp.More{st, Bytes.wire(v), Nil{}})) ->
    {Go.run(f, st, d, w, v, ps) == Go.run(g, st, d, w, v, ps) : Go.Collected()}:
  -s : Mp.Step = Mp.More{st, Bytes.wire(v), Nil{}}
  %Fuel.extra(f, Mp.More{st, Bytes.wire(v), Nil{}}, g, d, w, a) :
    {Mp.chunks.fed(_, ps) == Go.run(g, st, d, w, v, ps) : Go.Collected()}
  %Equal.sym(Nat, Nat.add(f, g), Nat.add(g, f), N.add_comm(f, g)) :
    {Mp.chunks.fed(Mp.go(_, d, w, s), ps) == Go.run(g, st, d, w, v, ps) : Go.Collected()}
  %Fuel.extra(g, Mp.More{st, Bytes.wire(v), Nil{}}, f, d, w, b) :
    {Mp.chunks.fed(Mp.go(Nat.add(g, f), d, w, s), ps) == Mp.chunks.fed(_, ps) : Go.Collected()}
  {==}
