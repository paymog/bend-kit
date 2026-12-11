import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ./multipart.bend as Mp
import ./packed-append-proof.bend as Bytes
import ./encode-frame-proof.bend as Enc
import ./chunk-sim-proof.bend as Sim
import ./header-extend-proof.bend as Header

def Stable(+cfg: Sim.Config, +st: Mp.Stage, +v: Bytes.View, +x: Bytes.View) -> Data:
  {Mp.step(st, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(Bytes.append(v, x)), Nil{}) ==
    Header.extend(Mp.step(st, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}), Bytes.wire(x)) : Mp.Step}

def more(+cfg: Sim.Config, +st: Mp.Stage, +v: Bytes.View, +x: Bytes.View, +next: Mp.Stage, +rest: Bytes.View, -items: List<&1, Mp.Item>,
    stable: Stable(cfg, st, v, x),
    old: {Mp.step(st, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Mp.More{next, Bytes.wire(rest), items} : Mp.Step}) ->
    {Mp.step(st, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(Bytes.append(v, x)), Nil{}) ==
      Mp.More{next, Bytes.wire(Bytes.append(rest, x)), items} : Mp.Step}:
  +d = Sim.delimiter(cfg)
  +w = Sim.word_width(cfg)
  %Equal.sym(Mp.Step, Mp.step(st, d, w, Bytes.wire(Bytes.append(v, x)), Nil{}), Header.extend(Mp.step(st, d, w, Bytes.wire(v), Nil{}), Bytes.wire(x)), stable) :
    {_ == Mp.More{next, Bytes.wire(Bytes.append(rest, x)), items} : Mp.Step}
  %Equal.sym(Mp.Step, Mp.step(st, d, w, Bytes.wire(v), Nil{}), Mp.More{next, Bytes.wire(rest), items}, old) :
    {Header.extend(_, Bytes.wire(x)) == Mp.More{next, Bytes.wire(Bytes.append(rest, x)), items} : Mp.Step}
  %Bytes.bridge(rest, x) : {Mp.More{next, B.append(Bytes.wire(rest), Bytes.wire(x)), items} == Mp.More{next, _, items} : Mp.Step}
  {==}

def refuted(+cfg: Sim.Config, +st: Mp.Stage, +v: Bytes.View, +x: Bytes.View, +e: String,
    stable: Stable(cfg, st, v, x), old: {Mp.step(st, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Mp.Bad{e} : Mp.Step}) ->
    {Mp.step(st, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(Bytes.append(v, x)), Nil{}) == Mp.Bad{e} : Mp.Step}:
  +d = Sim.delimiter(cfg)
  +w = Sim.word_width(cfg)
  %Equal.sym(Mp.Step, Mp.step(st, d, w, Bytes.wire(Bytes.append(v, x)), Nil{}), Header.extend(Mp.step(st, d, w, Bytes.wire(v), Nil{}), Bytes.wire(x)), stable) :
    {_ == Mp.Bad{e} : Mp.Step}
  %Equal.sym(Mp.Step, Mp.step(st, d, w, Bytes.wire(v), Nil{}), Mp.Bad{e}, old) : {Header.extend(_, Bytes.wire(x)) == Mp.Bad{e} : Mp.Step}
  {==}

def reject(+cfg: Sim.Config, +f: Nat, +g: Nat, +st: Mp.Stage, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>, +e: String,
    stable: Stable(cfg, st, v, x), +old: {Mp.step(st, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Mp.Bad{e} : Mp.Step}) ->
    Sim.Goal(cfg, 1n+f, 1n+g, st, v, x, ps):
  Sim.reject_pair(cfg, f, g, st, v, x, ps, e, old, refuted(cfg, st, v, x, e, stable, old))

def pair(~Payload: Data, ~items: Payload -> List<&1, Mp.Item>, +payload: Payload, +cfg: Sim.Config, +f: Nat, +g: Nat, +st: Mp.Stage, +v: Bytes.View, +x: Bytes.View, +ps: List<&2, Enc.Part>,
    +next: Mp.Stage, +rest: Bytes.View, +ps2: List<&2, Enc.Part>,
    cv: Bytes.Canonical(rest), fit: Bytes.room(Bytes.count(rest), Sim.width_of_bound(cfg)),
    ce: Bytes.Canonical(Bytes.append(rest, x)), fe: Bytes.room(Bytes.count(Bytes.append(rest, x)), Sim.width_of_bound(cfg)),
    +old: {Mp.step(st, Sim.delimiter(cfg), Sim.word_width(cfg), Bytes.wire(v), Nil{}) == Mp.More{next, Bytes.wire(rest), items(payload)} : Mp.Step},
    stable: Stable(cfg, st, v, x),
    +collect: {Mp.collect(List.reverse(&1, Mp.Item, items(payload)), Enc.parts(ps)) == Enc.parts(ps2) : List<&1, Mp.Part>},
    ih: Sim.Goal(cfg, f, g, next, rest, x, ps2)) -> Sim.Goal(cfg, 1n+f, 1n+g, st, v, x, ps):
  Sim.advance_pair(cfg, f, g, st, v, x, ps, next, rest, ps2,
    Sim.continuation(cfg, f, st, v, next, rest, items(payload), ps, ps2, cv, fit, old, collect),
    Sim.continuation(cfg, g, st, Bytes.append(v, x), next, Bytes.append(rest, x), items(payload), ps, ps2, ce, fe,
      more(cfg, st, v, x, next, rest, items(payload), stable, old), collect), ih)
