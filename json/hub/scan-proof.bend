# Generated from json/scan-proof.bend by python3 scripts/gen-hub-proof.py.
import Base
import ../../lemmas/array.bend as Tree
import ../scan-proof.bend as Shared
import bend-kit-json@0.7.3.3/json.bend as Json
import ./parser-proof.bend as Parse
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./writer-proof.bend as Writer
import ../../bytes/append-proof.bend as Packed

def pk.cur(+c: U32, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Shared.Cur(c <> xs, t, n, i)) -> {(Tree.reify(U32, t), c) == Json.pk(Tree.reify(U32, t), n, i) : Array<U32> & U32}:
  match cur:
    case Tuple{Tuple{head, more}, e}:
      Parse.pk.at(t, n, i, c, Shared.in.range(i, n, Shared.len(xs), e), head)

def pk.end(+t: Tree.Tree<U32>, +n: U32, +i: U32, e: {Nat.add(0n, U32.to_nat(i)) == U32.to_nat(n) : Nat}) -> {(Tree.reify(U32, t), 256) == Json.pk(Tree.reify(U32, t), n, i) : Array<U32> & U32}:
  +same : {i == n : U32} = Lemmas.u32_to_nat_inj(i, n, e)
  +off : {U32.is_lt(i, n) == False{} : Bool} = (%same : {U32.is_lt(i, _) == False{} : Bool}; %Shared.lt.nat(i, i) : {_ == False{} : Bool}; Shared.nat.lt.self(U32.to_nat(i)))
  %Equal.sym(Bool, U32.is_lt(i, n), False{}, off) : {(Tree.reify(U32, t), 256) == Json.pk.if(_, Tree.reify(U32, t), i) : Array<U32> & U32}
  {==}

def pk.first(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Shared.Cur(xs, t, n, i)) -> {(Tree.reify(U32, t), Shared.first(xs)) == Json.pk(Tree.reify(U32, t), n, i) : Array<U32> & U32}:
  match xs:
    case Nil{}:
      match cur:
        case Tuple{u, e}:
          pk.end(t, n, i, e)
    case +c <> +tail:
      pk.cur(c, tail, t, n, i, cur)

def cls.step(~ok: @+c: U32 -> Bool, +c: U32, -a: Array<U32>, e: {ok(c) == True{} : Bool}) -> {Json.run.cls(~ok, (a, c)) == (a, c, True{}) : Array<U32> & U32 & Bool}:
  %Equal.sym(Bool, ok(c), True{}, e) : {(a, c, _) == (a, c, True{}) : Array<U32> & U32 & Bool}
  {==}

def run.walk(~ok: @+c: U32 -> Bool, p: List<&2, U32>, g: Nat, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +j: U32,
  +cur: Shared.Cur(List.append(&2, U32, p, xs), t, n, i), oks: Shared.Oks(~ok, p), +room: MNat.le(Shared.len(p), g), stop: {ok(Shared.first(xs)) == False{} : Bool}, +ej: {Nat.add(Shared.len(xs), U32.to_nat(j)) == U32.to_nat(n) : Nat}) ->
  {Json.run(~ok, g, Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), j, Shared.first(xs)) : Array<U32> & U32 & U32}:
  match p g:
    case Nil{} _:
      +same = Shared.pos.eq(i, j, Shared.len(xs), n, Shared.cur.len(xs, t, n, i, cur), ej)
      %pk.first(xs, t, n, i, cur) : {Json.run.go(~ok, g, Json.run.cls(~ok, _), n, i) == (Tree.reify(U32, t), j, Shared.first(xs)) : Array<U32> & U32 & U32}
      %Equal.sym(Bool, ok(Shared.first(xs)), False{}, stop) : {Json.run.go(~ok, g, (Tree.reify(U32, t), Shared.first(xs), _), n, i) == (Tree.reify(U32, t), j, Shared.first(xs)) : Array<U32> & U32 & U32}
      %same : {Json.run.go(~ok, g, (Tree.reify(U32, t), Shared.first(xs), False{}), n, i) == (Tree.reify(U32, t), _, Shared.first(xs)) : Array<U32> & U32 & U32}
      Equal.sym(Array<U32> & U32 & U32, (Tree.reify(U32, t), i, Shared.first(xs)), Json.run.go(~ok, g, (Tree.reify(U32, t), Shared.first(xs), False{}), n, i), Parse.run.go.stopped(~ok, g, Tree.reify(U32, t), Shared.first(xs), n, i))
    case +c <> +rest 0n:
      Empty.absurd({Json.run(~ok, g, Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), j, Shared.first(xs)) : Array<U32> & U32 & U32}, MNat.lt_irrefl(0n)(MNat.lt_of_lt_of_le(0n, 1n+Shared.len(rest), 0n, {==}, room)))
    case +c <> +rest 1n+h:
      match oks:
        case Tuple{okc, more}:
          +whole = List.append(&2, U32, rest, xs)
          %pk.cur(c, whole, t, n, i, cur) : {Json.run.go(~ok, g, Json.run.cls(~ok, _), n, i) == (Tree.reify(U32, t), j, Shared.first(xs)) : Array<U32> & U32 & U32}
          %Equal.sym(Array<U32> & U32 & Bool, Json.run.cls(~ok, (Tree.reify(U32, t), c)), (Tree.reify(U32, t), c, True{}), cls.step(~ok, c, Tree.reify(U32, t), okc)) : {Json.run.go(~ok, g, _, n, i) == (Tree.reify(U32, t), j, Shared.first(xs)) : Array<U32> & U32 & U32}
          run.walk(~ok, rest, h, xs, t, n, U32.add(i, 1), j, Shared.cur.next(c, whole, t, n, i, cur), more, room, stop, ej)

def span(p: List<&2, U32>, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, -o: Json.W, +cur: Shared.Cur(List.append(&2, U32, p, xs), t, n, i)) ->
  {Json.w.span.go(Shared.len(p), Bytes.peek(Tree.reify(U32, t), i), i, o) == (Tree.reify(U32, t), Writer.feed(p, o)) : Array<U32> & Json.W}:
  match p:
    case Nil{}:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), Packed.peek(t, i)), Shared.peek.any(t, i)) : {Json.w.span.go(0n, _, i, o) == (Tree.reify(U32, t), o) : Array<U32> & Json.W}
      {==}
    case +c <> +rest:
      +whole = List.append(&2, U32, rest, xs)
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), c), Shared.peek.cur(c, whole, t, n, i, cur)) : {Json.w.span.go(1n+Shared.len(rest), _, i, o) == (Tree.reify(U32, t), Writer.feed(p, o)) : Array<U32> & Json.W}
      span(rest, xs, t, n, U32.add(i, 1), Json.w.put(o, c), Shared.cur.next(c, whole, t, n, i, cur))

def feed.append(+p: List<&2, U32>, +q: List<&2, U32>, -o: Json.W) -> {Writer.feed(List.append(&2, U32, p, q), o) == Writer.feed(q, Writer.feed(p, o)) : Json.W}:
  match p:
    case Nil{}:
      {==}
    case +c <> +rest:
      feed.append(rest, q, Json.w.put(o, c))

def run.one(~ok: @+c: U32 -> Bool, +c: U32, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, h: Nat, +cur: Shared.Cur(c <> xs, t, n, i), okc: {ok(c) == True{} : Bool}) ->
  {Json.run(~ok, 1n+h, Tree.reify(U32, t), n, i) == Json.run(~ok, h, Tree.reify(U32, t), n, U32.add(i, 1)) : Array<U32> & U32 & U32}:
  %pk.cur(c, xs, t, n, i, cur) : {Json.run.go(~ok, 1n+h, Json.run.cls(~ok, _), n, i) == Json.run(~ok, h, Tree.reify(U32, t), n, U32.add(i, 1)) : Array<U32> & U32 & U32}
  %Equal.sym(Array<U32> & U32 & Bool, Json.run.cls(~ok, (Tree.reify(U32, t), c)), (Tree.reify(U32, t), c, True{}), cls.step(~ok, c, Tree.reify(U32, t), okc)) : {Json.run.go(~ok, 1n+h, _, n, i) == Json.run(~ok, h, Tree.reify(U32, t), n, U32.add(i, 1)) : Array<U32> & U32 & U32}
  {==}

def run.stop(~ok: @+c: U32 -> Bool, +g: Nat, +xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Shared.Cur(xs, t, n, i), stop: {ok(Shared.first(xs)) == False{} : Bool}) ->
  {Json.run(~ok, g, Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), i, Shared.first(xs)) : Array<U32> & U32 & U32}:
  run.walk(~ok, Nil{}, g, xs, t, n, i, i, cur, Unit{}, MNat.zero_le(g), stop, Shared.cur.len(xs, t, n, i, cur))

def pos.first(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +i: U32, +cur: Shared.Cur(xs, t, n, i)) -> {Json.pos(Tree.reify(U32, t), n, i) == (Tree.reify(U32, t), i, Shared.first(xs)) : Array<U32> & U32 & U32}:
  %pk.first(xs, t, n, i, cur) : {Json.pos.of(i, _) == (Tree.reify(U32, t), i, Shared.first(xs)) : Array<U32> & U32 & U32}
  {==}
