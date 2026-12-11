# Generated from json/number-scan-proof.bend by python3 scripts/gen-hub-proof.py.
import Base
import ../number-scan-proof.bend as Shared
import ../../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Json
import ../../bytes/append-proof.bend as Packed
import ../number-proof.bend as Num
import ./number-proof.bend as Num2
import ../scan-proof.bend as Scan
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ../value-model.bend as Model
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./writer-proof.bend as Writer
import ./scan-proof.bend as Scan2
import ./grow-proof.bend as Grow

def R(+cfg: Shared.Config, f: Nat, +g: Nat, +t: Tree.Tree<U32>, +n: U32, sb: Json.Sb, +depth: U32) -> Maybe<&1, Json.Val>:
  Json.runb(f, g, (Tree.reify(U32, t), sb, depth), n, Shared.strict.mode(cfg), Shared.depth.cap(cfg, n))

def steps(xs: List<&2, U32>, +st: U32) -> Nat:
  match xs:
    case Nil{}:
      1n
    case +c <> +t:
      Bool.pick(Nat, Bool.and(Shared.loop(st), Json.digit(c)), steps(t, st), 1n+steps(t, Json.num.trans(st, c)))

def stay3(+c: U32, +hd: {Json.digit(c) == True{} : Bool}) -> {Json.num.trans(3, c) == 3 : U32}:
  %Equal.sym(Bool, Json.digit(c), True{}, hd) : {Bool.pick(U32, Bool.and(_, True{}), 3, Bool.pick(U32, U32.is_eq(c, 46), 4, Bool.pick(U32, Bool.or(U32.is_eq(c, 101), U32.is_eq(c, 69)), 6, 99))) == 3 : U32}
  {==}

def stay5(+c: U32, +hd: {Json.digit(c) == True{} : Bool}) -> {Json.num.trans(5, c) == 5 : U32}:
  %Equal.sym(Bool, Json.digit(c), True{}, hd) : {Bool.pick(U32, _, 5, Bool.pick(U32, Bool.and(Bool.or(U32.is_eq(c, 101), U32.is_eq(c, 69)), True{}), 6, 99)) == 5 : U32}
  {==}

def stay8(+c: U32, +hd: {Json.digit(c) == True{} : Bool}) -> {Json.num.trans(8, c) == 8 : U32}:
  %Equal.sym(Bool, Json.digit(c), True{}, hd) : {Bool.pick(U32, _, 8, 99) == 8 : U32}
  {==}

def stay.of(b3: Bool, b5: Bool, b8: Bool, +st: U32, +c: U32, +e3: {U32.is_eq(st, 3) == b3 : Bool}, +e5: {U32.is_eq(st, 5) == b5 : Bool}, +e8: {U32.is_eq(st, 8) == b8 : Bool}, +hl: {(b3 || b5 || b8) == True{} : Bool}, +hd: {Json.digit(c) == True{} : Bool}) -> {Json.num.trans(st, c) == st : U32}:
  match b3 b5 b8:
    case True{} _ _:
      %Equal.sym(U32, st, 3, Packed.u32_eq_true(st, 3, e3)) : {Json.num.trans(_, c) == _ : U32}
      stay3(c, hd)
    case False{} True{} _:
      %Equal.sym(U32, st, 5, Packed.u32_eq_true(st, 5, e5)) : {Json.num.trans(_, c) == _ : U32}
      stay5(c, hd)
    case False{} False{} True{}:
      %Equal.sym(U32, st, 8, Packed.u32_eq_true(st, 8, e8)) : {Json.num.trans(_, c) == _ : U32}
      stay8(c, hd)
    case False{} False{} False{}:
      Empty.absurd({Json.num.trans(st, c) == st : U32}, Shared.false_true(hl))

def stay(+st: U32, +c: U32, +hl: {Shared.loop(st) == True{} : Bool}, +hd: {Json.digit(c) == True{} : Bool}) -> {Json.num.trans(st, c) == st : U32}:
  stay.of(U32.is_eq(st, 3), U32.is_eq(st, 5), U32.is_eq(st, 8), st, c, {==}, {==}, {==}, hl, hd)

def digit.of(b: Bool, +st: U32, +c: U32, +eb: {Json.digit(c) == b : Bool}, +hl: {Shared.loop(st) == True{} : Bool}, +stop: {99 == Json.num.trans(st, c) : U32}) -> {Json.digit(c) == False{} : Bool}:
  match b:
    case False{}:
      eb
    case True{}:
      +same = Equal.trans(U32, st, Json.num.trans(st, c), 99, Equal.sym(U32, Json.num.trans(st, c), st, stay(st, c, hl, eb)), Equal.sym(U32, 99, Json.num.trans(st, c), stop))
      Empty.absurd({Json.digit(c) == False{} : Bool}, Shared.not99.of(U32.is_eq(st, 3), U32.is_eq(st, 5), U32.is_eq(st, 8), st, {==}, {==}, {==}, hl, same))

def stop.digit(+st: U32, +c: U32, +hl: {Shared.loop(st) == True{} : Bool}, +stop: {99 == Json.num.trans(st, c) : U32}) -> {Json.digit(c) == False{} : Bool}:
  digit.of(Json.digit(c), st, c, {==}, hl, stop)

def eof.stop(+st: U32) -> {99 == Json.num.trans(st, 256) : U32}:
  Num.stop.picks(U32.is_eq(st, 0), U32.is_eq(st, 1), U32.is_eq(st, 2) || U32.is_eq(st, 3), U32.is_eq(st, 4) || U32.is_eq(st, 5), U32.is_eq(st, 6), U32.is_eq(st, 7) || U32.is_eq(st, 8))

def next.stop(+rest: List<&2, U32>, +st: U32, +b: {99 == Num2.next(rest, st) : U32}) -> {99 == Json.num.trans(st, Scan.first(rest)) : U32}:
  match rest:
    case Nil{}:
      eof.stop(st)
    case c <> t:
      b

def slice.eq(+s: List<&2, U32>, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +start: U32, +j: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), octs: Model.octets(s), +fit: MNat.lt(Nat.add(String.length(Model.byte.text(s)), 3n), limit),
  +cs: Scan.Cur(List.append(&2, U32, s, rest), t, n, start), +ej: {Nat.add(Scan.len(rest), U32.to_nat(j)) == U32.to_nat(n) : Nat}) ->
  {Json.slice(U32.sub(j, start), start, Tree.reify(U32, t)) == (Tree.reify(U32, t), Model.pack(s)) : Array<U32> & Bytes.Bytes}:
  %Equal.sym(Nat, U32.to_nat(U32.sub(j, start)), Scan.len(s), Scan.gap(s, rest, n, start, j, Scan.cur.len(List.append(&2, U32, s, rest), t, n, start, cs), ej)) :
    {Json.slice.of(Json.w.span.go(_, Bytes.peek(Tree.reify(U32, t), start), start, Json.w.new())) == (Tree.reify(U32, t), Model.pack(s)) : Array<U32> & Bytes.Bytes}
  %Equal.sym(Array<U32> & Json.W, Json.w.span.go(Scan.len(s), Bytes.peek(Tree.reify(U32, t), start), start, Json.w.new()), (Tree.reify(U32, t), Writer.feed(s, Json.w.new())), Scan2.span(s, rest, t, n, start, Json.w.new(), cs)) : {Json.slice.of(_) == (Tree.reify(U32, t), Model.pack(s)) : Array<U32> & Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Json.w.done(Writer.feed(s, Json.w.new())), Model.pack(s), Grow.written(s, octs, limit, fit, hu)) : {(Tree.reify(U32, t), _) == (Tree.reify(U32, t), Model.pack(s)) : Array<U32> & Bytes.Bytes}
  {==}

def step.run(+cfg: Shared.Config, +f: Nat, +g: Nat, +t: Tree.Tree<U32>, +n: U32, +start: U32, +st: U32, -stack: List<&1, Json.Open>, +depth: U32, +i0: U32, +i: U32, +c: U32,
  +er: {Json.num.run(Shared.loop(st), g, Tree.reify(U32, t), n, i0) == (Tree.reify(U32, t), i, c) : Array<U32> & U32 & U32}) ->
  {R(cfg, 1n+f, g, t, n, Json.BNum{i0, start, st, stack}, depth) == Json.runb(f, g, Json.level.r(depth, Json.num.b((Tree.reify(U32, t), c), i, start, st, stack)), n, Shared.strict.mode(cfg), Shared.depth.cap(cfg, n)) : Maybe<&1, Json.Val>}:
  %Equal.sym(Array<U32> & U32 & U32, Json.num.run(Shared.loop(st), g, Tree.reify(U32, t), n, i0), (Tree.reify(U32, t), i, c), er) :
    {Json.runb(f, g, Json.level.r(depth, Json.num.r(start, st, stack, _)), n, Shared.strict.mode(cfg), Shared.depth.cap(cfg, n)) == Json.runb(f, g, Json.level.r(depth, Json.num.b((Tree.reify(U32, t), c), i, start, st, stack)), n, Shared.strict.mode(cfg), Shared.depth.cap(cfg, n)) : Maybe<&1, Json.Val>}
  {==}

def step.cont(+cfg: Shared.Config, +f: Nat, +g: Nat, +t: Tree.Tree<U32>, +n: U32, +start: U32, +st: U32, -stack: List<&1, Json.Open>, +depth: U32, +i: U32, +c: U32, +go: {U32.is_eq(Json.num.trans(st, c), 99) == False{} : Bool}) ->
  {Json.runb(f, g, Json.level.r(depth, Json.num.b((Tree.reify(U32, t), c), i, start, st, stack)), n, Shared.strict.mode(cfg), Shared.depth.cap(cfg, n)) == R(cfg, f, g, t, n, Json.BNum{U32.add(i, 1), start, Json.num.trans(st, c), stack}, depth) : Maybe<&1, Json.Val>}:
  %Equal.sym(Bool, U32.is_eq(Json.num.trans(st, c), 99), False{}, go) :
    {Json.runb(f, g, Json.level.r(depth, Json.num.b.if(_, Tree.reify(U32, t), i, start, st, Json.num.trans(st, c), stack)), n, Shared.strict.mode(cfg), Shared.depth.cap(cfg, n)) == R(cfg, f, g, t, n, Json.BNum{U32.add(i, 1), start, Json.num.trans(st, c), stack}, depth) : Maybe<&1, Json.Val>}
  {==}

def step.fin(+cfg: Shared.Config, +f: Nat, +g: Nat, +t: Tree.Tree<U32>, +n: U32, +start: U32, +st: U32, -stack: List<&1, Json.Open>, +depth: U32, +i: U32, +c: U32, -P: Bytes.Bytes,
  +stop: {U32.is_eq(Json.num.trans(st, c), 99) == True{} : Bool}, +acc: {Json.num.accepts(st) == True{} : Bool}, +sl: {Json.slice(U32.sub(i, start), start, Tree.reify(U32, t)) == (Tree.reify(U32, t), P) : Array<U32> & Bytes.Bytes}) ->
  {Json.runb(f, g, Json.level.r(depth, Json.num.b((Tree.reify(U32, t), c), i, start, st, stack)), n, Shared.strict.mode(cfg), Shared.depth.cap(cfg, n)) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{P}, i, stack}, depth) : Maybe<&1, Json.Val>}:
  %Equal.sym(Bool, U32.is_eq(Json.num.trans(st, c), 99), True{}, stop) :
    {Json.runb(f, g, Json.level.r(depth, Json.num.b.if(_, Tree.reify(U32, t), i, start, st, Json.num.trans(st, c), stack)), n, Shared.strict.mode(cfg), Shared.depth.cap(cfg, n)) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{P}, i, stack}, depth) : Maybe<&1, Json.Val>}
  %Equal.sym(Bool, Json.num.accepts(st), True{}, acc) :
    {Json.runb(f, g, Json.level.r(depth, Json.num.b.stop(_, Tree.reify(U32, t), i, start, stack)), n, Shared.strict.mode(cfg), Shared.depth.cap(cfg, n)) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{P}, i, stack}, depth) : Maybe<&1, Json.Val>}
  %Equal.sym(Array<U32> & Bytes.Bytes, Json.slice(U32.sub(i, start), start, Tree.reify(U32, t)), (Tree.reify(U32, t), P), sl) :
    {Json.runb(f, g, Json.level.r(depth, Json.num.b.fin(i, stack, _)), n, Shared.strict.mode(cfg), Shared.depth.cap(cfg, n)) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{P}, i, stack}, depth) : Maybe<&1, Json.Val>}
  {==}

def Pend(lp: Bool, +g: Nat, +t: Tree.Tree<U32>, +n: U32, +i0: U32, +i: U32, +gi: Nat, +k: Nat) -> Data:
  match lp:
    case True{}:
      Sigma<&2, &2, {Json.run(~Json.digit, g, Tree.reify(U32, t), n, i0) == Json.run(~Json.digit, gi, Tree.reify(U32, t), n, i) : Array<U32> & U32 & U32}, h => MNat.le(k, gi)>
    case False{}:
      {i0 == i : U32}

def pend.fresh(lp: Bool, +g: Nat, +t: Tree.Tree<U32>, +n: U32, +i: U32, +k: Nat, +hg: MNat.le(k, g)) -> Pend(lp, g, t, n, i, i, g, k):
  match lp:
    case True{}:
      ({==}, hg)
    case False{}:
      {==}

def StopIf(lp: Bool, +c: U32) -> Data:
  match lp:
    case True{}:
      {Json.digit(c) == False{} : Bool}
    case False{}:
      Unit

def run.at(lp: Bool, +st: U32, +g: Nat, +t: Tree.Tree<U32>, +n: U32, +i0: U32, +i: U32, +gi: Nat, +k: Nat, +xs: List<&2, U32>,
  +el: {Shared.loop(st) == lp : Bool}, +pend: Pend(lp, g, t, n, i0, i, gi, k), +cx: Scan.Cur(xs, t, n, i), +stop: StopIf(lp, Scan.first(xs))) ->
  {Json.num.run(Shared.loop(st), g, Tree.reify(U32, t), n, i0) == (Tree.reify(U32, t), i, Scan.first(xs)) : Array<U32> & U32 & U32}:
  match lp:
    case True{}:
      match pend:
        case Tuple{+same, room}:
          %Equal.sym(Bool, Shared.loop(st), True{}, el) : {Json.num.run(_, g, Tree.reify(U32, t), n, i0) == (Tree.reify(U32, t), i, Scan.first(xs)) : Array<U32> & U32 & U32}
          %Equal.sym(Array<U32> & U32 & U32, Json.run(~Json.digit, g, Tree.reify(U32, t), n, i0), Json.run(~Json.digit, gi, Tree.reify(U32, t), n, i), same) : {_ == (Tree.reify(U32, t), i, Scan.first(xs)) : Array<U32> & U32 & U32}
          Scan2.run.stop(~Json.digit, gi, xs, t, n, i, cx, stop)
    case False{}:
      %Equal.sym(Bool, Shared.loop(st), False{}, el) : {Json.num.run(_, g, Tree.reify(U32, t), n, i0) == (Tree.reify(U32, t), i, Scan.first(xs)) : Array<U32> & U32 & U32}
      %pend : {Json.pos(Tree.reify(U32, t), n, i0) == (Tree.reify(U32, t), _, Scan.first(xs)) : Array<U32> & U32 & U32}
      Scan2.pos.first(xs, t, n, i0, (%Equal.sym(U32, i0, i, pend) : Scan.Cur(xs, t, n, _); cx))

def stop.if(lp: Bool, +st: U32, +c: U32, +el: {Shared.loop(st) == lp : Bool}, +stop: {99 == Json.num.trans(st, c) : U32}) -> StopIf(lp, c):
  match lp:
    case True{}:
      stop.digit(st, c, el, stop)
    case False{}:
      Unit{}

def walk.end(+cfg: Shared.Config, +lp: Bool, +f: Nat, +st: U32, +i0: U32, +i: U32, +gi: Nat,
  +s: List<&2, U32>, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +start: U32, +j: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +octs: Model.octets(s), +fit: MNat.lt(Nat.add(String.length(Model.byte.text(s)), 3n), limit),
  +cs: Scan.Cur(List.append(&2, U32, s, rest), t, n, start), +ej: {Nat.add(Scan.len(rest), U32.to_nat(j)) == U32.to_nat(n) : Nat}, -stack: List<&1, Json.Open>, +depth: U32,
  +el: {Shared.loop(st) == lp : Bool}, +pend: Pend(lp, g, t, n, i0, i, gi, 0n), +cx: Scan.Cur(rest, t, n, i), +acc: {Json.num.accepts(st) == True{} : Bool}, +stopc: {99 == Json.num.trans(st, Scan.first(rest)) : U32}) ->
  {R(cfg, 1n+f, g, t, n, Json.BNum{i0, start, st, stack}, depth) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, j, stack}, depth) : Maybe<&1, Json.Val>}:
  +c = Scan.first(rest)
  +same : {i == j : U32} = Scan.pos.eq(i, j, Scan.len(rest), n, Scan.cur.len(rest, t, n, i, cx), ej)
  +er = run.at(lp, st, g, t, n, i0, i, gi, 0n, rest, el, pend, cx, stop.if(lp, st, c, el, stopc))
  %same : {R(cfg, 1n+f, g, t, n, Json.BNum{i0, start, st, stack}, depth) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, _, stack}, depth) : Maybe<&1, Json.Val>}
  Equal.trans(Maybe<&1, Json.Val>, R(cfg, 1n+f, g, t, n, Json.BNum{i0, start, st, stack}, depth), Json.runb(f, g, Json.level.r(depth, Json.num.b((Tree.reify(U32, t), c), i, start, st, stack)), n, Shared.strict.mode(cfg), Shared.depth.cap(cfg, n)), R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, i, stack}, depth),
    step.run(cfg, f, g, t, n, start, st, stack, depth, i0, i, c, er),
    step.fin(cfg, f, g, t, n, start, st, stack, depth, i, c, Model.pack(s), Shared.is99(Json.num.trans(st, c), stopc), acc,
      slice.eq(s, rest, t, n, start, i, limit, hu, octs, fit, cs, Scan.cur.len(rest, t, n, i, cx))))

def walk.step(+cfg: Shared.Config, lp: Bool, +f: Nat, +st: U32, +i0: U32, +i: U32, +gi: Nat, +k: Nat, +c: U32, +more: List<&2, U32>,
  +t: Tree.Tree<U32>, +n: U32, +g: Nat, +start: U32, -stack: List<&1, Json.Open>, +depth: U32,
  +el: {Shared.loop(st) == lp : Bool}, +pend: Pend(lp, g, t, n, i0, i, gi, k), +cx: Scan.Cur(c <> more, t, n, i), +stop: StopIf(lp, c), +go: {U32.is_eq(Json.num.trans(st, c), 99) == False{} : Bool}) ->
  {R(cfg, 1n+f, g, t, n, Json.BNum{i0, start, st, stack}, depth) == R(cfg, f, g, t, n, Json.BNum{U32.add(i, 1), start, Json.num.trans(st, c), stack}, depth) : Maybe<&1, Json.Val>}:
  Equal.trans(Maybe<&1, Json.Val>, R(cfg, 1n+f, g, t, n, Json.BNum{i0, start, st, stack}, depth), Json.runb(f, g, Json.level.r(depth, Json.num.b((Tree.reify(U32, t), c), i, start, st, stack)), n, Shared.strict.mode(cfg), Shared.depth.cap(cfg, n)), R(cfg, f, g, t, n, Json.BNum{U32.add(i, 1), start, Json.num.trans(st, c), stack}, depth),
    step.run(cfg, f, g, t, n, start, st, stack, depth, i0, i, c, run.at(lp, st, g, t, n, i0, i, gi, k, c <> more, el, pend, cx, stop)),
    step.cont(cfg, f, g, t, n, start, st, stack, depth, i, c, go))

def walk(+cfg: Shared.Config, xs: List<&2, U32>, lp: Bool, dg: Bool, gi: Nat, +st: U32, +i0: U32, +i: U32, +f: Nat,
  +s: List<&2, U32>, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +start: U32, +j: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +octs: Model.octets(s), +fit: MNat.lt(Nat.add(String.length(Model.byte.text(s)), 3n), limit),
  +cs: Scan.Cur(List.append(&2, U32, s, rest), t, n, start), +ej: {Nat.add(Scan.len(rest), U32.to_nat(j)) == U32.to_nat(n) : Nat}, -stack: List<&1, Json.Open>, +depth: U32,
  +el: {Shared.loop(st) == lp : Bool}, +ed: {Json.digit(Scan.first(xs)) == dg : Bool}, +pend: Pend(lp, g, t, n, i0, i, gi, Scan.len(xs)), +hg: MNat.le(Scan.len(xs), g),
  +cx: Scan.Cur(List.append(&2, U32, xs, rest), t, n, i), +valid: Num2.valid(xs, st), +end: Num2.boundary(xs, st, rest)) ->
  {R(cfg, Nat.add(steps(xs, st), f), g, t, n, Json.BNum{i0, start, st, stack}, depth) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, j, stack}, depth) : Maybe<&1, Json.Val>}:
  match xs lp dg gi:
    case Nil{} _ _ _:
      walk.end(cfg, lp, f, st, i0, i, gi, s, rest, t, n, g, start, j, limit, hu, octs, fit, cs, ej, stack, depth, el, pend, cx, valid, next.stop(rest, st, end))
    case +c <> +more True{} True{} 0n:
      match pend:
        case Tuple{same, room}:
          Empty.absurd({R(cfg, Nat.add(steps(xs, st), f), g, t, n, Json.BNum{i0, start, st, stack}, depth) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, j, stack}, depth) : Maybe<&1, Json.Val>}, Shared.false_true(room))
    case +c <> +more True{} True{} 1n+ +h:
      match pend valid:
        case Tuple{+same, +room} Tuple{+go, +rest_ok}:
          +hst : {Json.num.trans(st, c) == st : U32} = stay(st, c, el, ed)
          +same2 : {Json.run(~Json.digit, g, Tree.reify(U32, t), n, i0) == Json.run(~Json.digit, h, Tree.reify(U32, t), n, U32.add(i, 1)) : Array<U32> & U32 & U32} = Equal.trans(Array<U32> & U32 & U32, Json.run(~Json.digit, g, Tree.reify(U32, t), n, i0), Json.run(~Json.digit, 1n+h, Tree.reify(U32, t), n, i), Json.run(~Json.digit, h, Tree.reify(U32, t), n, U32.add(i, 1)), same, Scan2.run.one(~Json.digit, c, List.append(&2, U32, more, rest), t, n, i, h, cx, ed))
          +v2 : Num2.valid(more, st) = (%hst : Num2.valid(more, _); rest_ok)
          +b2 : Num2.boundary(more, st, rest) = (%hst : Num2.boundary(more, _, rest); end)
          %Equal.sym(Bool, Shared.loop(st), True{}, el) : {R(cfg, Nat.add(Bool.pick(Nat, Bool.and(_, Json.digit(c)), steps(more, st), 1n+steps(more, Json.num.trans(st, c))), f), g, t, n, Json.BNum{i0, start, st, stack}, depth) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, j, stack}, depth) : Maybe<&1, Json.Val>}
          %Equal.sym(Bool, Json.digit(c), True{}, ed) : {R(cfg, Nat.add(Bool.pick(Nat, Bool.and(True{}, _), steps(more, st), 1n+steps(more, Json.num.trans(st, c))), f), g, t, n, Json.BNum{i0, start, st, stack}, depth) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, j, stack}, depth) : Maybe<&1, Json.Val>}
          walk(cfg, more, True{}, Json.digit(Scan.first(more)), h, st, i0, U32.add(i, 1), f, s, rest, t, n, g, start, j, limit, hu, octs, fit, cs, ej, stack, depth,
            el, {==}, (same2, room), Shared.le.tail(Scan.len(more), g, hg), Scan.cur.next(c, List.append(&2, U32, more, rest), t, n, i, cx), v2, b2)
    case +c <> +more True{} False{} +gk:
      match valid:
        case Tuple{+go, +rest_ok}:
          +nst = {Json.num.trans(st, c) : U32}
          +hg2 : MNat.le(Scan.len(more), g) = Shared.le.tail(Scan.len(more), g, hg)
          %Equal.sym(Bool, Shared.loop(st), True{}, el) : {R(cfg, Nat.add(Bool.pick(Nat, Bool.and(_, Json.digit(c)), steps(more, st), 1n+steps(more, nst)), f), g, t, n, Json.BNum{i0, start, st, stack}, depth) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, j, stack}, depth) : Maybe<&1, Json.Val>}
          %Equal.sym(Bool, Json.digit(c), False{}, ed) : {R(cfg, Nat.add(Bool.pick(Nat, Bool.and(True{}, _), steps(more, st), 1n+steps(more, nst)), f), g, t, n, Json.BNum{i0, start, st, stack}, depth) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, j, stack}, depth) : Maybe<&1, Json.Val>}
          Equal.trans(Maybe<&1, Json.Val>, R(cfg, 1n+Nat.add(steps(more, nst), f), g, t, n, Json.BNum{i0, start, st, stack}, depth), R(cfg, Nat.add(steps(more, nst), f), g, t, n, Json.BNum{U32.add(i, 1), start, nst, stack}, depth), R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, j, stack}, depth),
            walk.step(cfg, True{}, Nat.add(steps(more, nst), f), st, i0, i, gk, Scan.len(c <> more), c, List.append(&2, U32, more, rest), t, n, g, start, stack, depth, el, pend, cx, ed, go),
            walk(cfg, more, Shared.loop(nst), Json.digit(Scan.first(more)), g, nst, U32.add(i, 1), U32.add(i, 1), f, s, rest, t, n, g, start, j, limit, hu, octs, fit, cs, ej, stack, depth,
              {==}, {==}, pend.fresh(Shared.loop(nst), g, t, n, U32.add(i, 1), Scan.len(more), hg2), hg2, Scan.cur.next(c, List.append(&2, U32, more, rest), t, n, i, cx), rest_ok, end))
    case +c <> +more False{} _ +gk:
      match valid:
        case Tuple{+go, +rest_ok}:
          +nst = {Json.num.trans(st, c) : U32}
          +hg2 : MNat.le(Scan.len(more), g) = Shared.le.tail(Scan.len(more), g, hg)
          %Equal.sym(Bool, Shared.loop(st), False{}, el) : {R(cfg, Nat.add(Bool.pick(Nat, Bool.and(_, Json.digit(c)), steps(more, st), 1n+steps(more, nst)), f), g, t, n, Json.BNum{i0, start, st, stack}, depth) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, j, stack}, depth) : Maybe<&1, Json.Val>}
          Equal.trans(Maybe<&1, Json.Val>, R(cfg, 1n+Nat.add(steps(more, nst), f), g, t, n, Json.BNum{i0, start, st, stack}, depth), R(cfg, Nat.add(steps(more, nst), f), g, t, n, Json.BNum{U32.add(i, 1), start, nst, stack}, depth), R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, j, stack}, depth),
            walk.step(cfg, False{}, Nat.add(steps(more, nst), f), st, i0, i, gk, Scan.len(c <> more), c, List.append(&2, U32, more, rest), t, n, g, start, stack, depth, el, pend, cx, Unit{}, go),
            walk(cfg, more, Shared.loop(nst), Json.digit(Scan.first(more)), g, nst, U32.add(i, 1), U32.add(i, 1), f, s, rest, t, n, g, start, j, limit, hu, octs, fit, cs, ej, stack, depth,
              {==}, {==}, pend.fresh(Shared.loop(nst), g, t, n, U32.add(i, 1), Scan.len(more), hg2), hg2, Scan.cur.next(c, List.append(&2, U32, more, rest), t, n, i, cx), rest_ok, end))

def NumFirst(+c: U32, -a: Array<U32>, +n: U32, +i: U32, -stack: List<&1, Json.Open>) -> Type:
  {Json.is_ws(c) == False{} : Bool} & {Json.value.b((a, c), n, i, stack) == (a, Json.BNum{i, i, 0, stack}) : Array<U32> & Json.Sb}

def nf.lit(+c: U32, +lit: U32, -a: Array<U32>, +n: U32, +i: U32, -stack: List<&1, Json.Open>, +e: {c == lit : U32}, h: NumFirst(lit, a, n, i, stack)) -> NumFirst(c, a, n, i, stack):
  %Equal.sym(U32, c, lit, e) : NumFirst(_, a, n, i, stack)
  h

def nf.dig(k: Nat, +c: U32, -a: Array<U32>, +n: U32, +i: U32, -stack: List<&1, Json.Open>, +e: {U32.to_nat(c) == Nat.add(48n, k) : Nat}, +hk: MNat.le(Nat.add(48n, k), 57n)) -> NumFirst(c, a, n, i, stack):
  match k:
    case 0n:
      nf.lit(c, 48, a, n, i, stack, Lemmas.u32_to_nat_inj(c, 48, e), ({==}, {==}))
    case 1n:
      nf.lit(c, 49, a, n, i, stack, Lemmas.u32_to_nat_inj(c, 49, e), ({==}, {==}))
    case 2n:
      nf.lit(c, 50, a, n, i, stack, Lemmas.u32_to_nat_inj(c, 50, e), ({==}, {==}))
    case 3n:
      nf.lit(c, 51, a, n, i, stack, Lemmas.u32_to_nat_inj(c, 51, e), ({==}, {==}))
    case 4n:
      nf.lit(c, 52, a, n, i, stack, Lemmas.u32_to_nat_inj(c, 52, e), ({==}, {==}))
    case 5n:
      nf.lit(c, 53, a, n, i, stack, Lemmas.u32_to_nat_inj(c, 53, e), ({==}, {==}))
    case 6n:
      nf.lit(c, 54, a, n, i, stack, Lemmas.u32_to_nat_inj(c, 54, e), ({==}, {==}))
    case 7n:
      nf.lit(c, 55, a, n, i, stack, Lemmas.u32_to_nat_inj(c, 55, e), ({==}, {==}))
    case 8n:
      nf.lit(c, 56, a, n, i, stack, Lemmas.u32_to_nat_inj(c, 56, e), ({==}, {==}))
    case 9n:
      nf.lit(c, 57, a, n, i, stack, Lemmas.u32_to_nat_inj(c, 57, e), ({==}, {==}))
    case 10n+p:
      Empty.absurd(NumFirst(c, a, n, i, stack), Shared.false_true(hk))

def nf.digit(+c: U32, -a: Array<U32>, +n: U32, +i: U32, -stack: List<&1, Json.Open>, +ed: {Json.digit(c) == True{} : Bool}) -> NumFirst(c, a, n, i, stack):
  +x = U32.to_nat(c)
  +lo : MNat.le(48n, x) = Shared.le.of.u32(48, c, Shared.and.left(U32.is_le(48, c), U32.is_le(c, 57), ed))
  +hi : MNat.le(x, 57n) = Shared.le.of.u32(c, 57, Shared.and.right(U32.is_le(48, c), U32.is_le(c, 57), ed))
  +k = Nat.sub(x, 48n)
  +e : {x == Nat.add(48n, k) : Nat} = Equal.trans(Nat, x, Nat.add(k, 48n), Nat.add(48n, k), Equal.sym(Nat, Nat.add(k, 48n), x, MNat.sub_add_cancel(x, 48n, lo)), MNat.add_comm(k, 48n))
  nf.dig(k, c, a, n, i, stack, e, (%e : MNat.le(_, 57n); hi))

def nf.of(b45: Bool, b48: Bool, bd: Bool, +c: U32, -a: Array<U32>, +n: U32, +i: U32, -stack: List<&1, Json.Open>,
  +e45: {U32.is_eq(c, 45) == b45 : Bool}, +e48: {U32.is_eq(c, 48) == b48 : Bool}, +ed: {Json.digit(c) == bd : Bool},
  ok: {U32.is_eq(Bool.pick(U32, b45, 1, Bool.pick(U32, b48, 2, Bool.pick(U32, bd, 3, 99))), 99) == False{} : Bool}) -> NumFirst(c, a, n, i, stack):
  match b45 b48 bd:
    case True{} _ _:
      nf.lit(c, 45, a, n, i, stack, Packed.u32_eq_true(c, 45, e45), ({==}, {==}))
    case False{} True{} _:
      nf.lit(c, 48, a, n, i, stack, Packed.u32_eq_true(c, 48, e48), ({==}, {==}))
    case False{} False{} True{}:
      nf.digit(c, a, n, i, stack, ed)
    case False{} False{} False{}:
      Empty.absurd(NumFirst(c, a, n, i, stack), Shared.false_true(Equal.sym(Bool, True{}, False{}, ok)))

def nf(+c: U32, -a: Array<U32>, +n: U32, +i: U32, -stack: List<&1, Json.Open>, +ok: {U32.is_eq(Json.num.trans(0, c), 99) == False{} : Bool}) -> NumFirst(c, a, n, i, stack):
  nf.of(U32.is_eq(c, 45), U32.is_eq(c, 48), Json.digit(c), c, a, n, i, stack, {==}, {==}, {==}, ok)

def value.step(+cfg: Shared.Config, +F: Nat, +g: Nat, +t: Tree.Tree<U32>, +n: U32, +i: U32, +c: U32, +xs: List<&2, U32>, -stack: List<&1, Json.Open>, +depth: U32, -sb: Json.Sb,
  +cur: Scan.Cur(c <> xs, t, n, i), +ws: {Json.is_ws(c) == False{} : Bool}, vb: {Json.value.b((Tree.reify(U32, t), c), n, i, stack) == (Tree.reify(U32, t), sb) : Array<U32> & Json.Sb}) ->
  {R(cfg, 1n+F, g, t, n, Json.BValue{i, stack}, depth) == R(cfg, F, g, t, n, sb, depth) : Maybe<&1, Json.Val>}:
  %Equal.sym(Array<U32> & U32 & U32, Json.run(~Json.is_ws, g, Tree.reify(U32, t), n, i), (Tree.reify(U32, t), i, c), Scan2.run.stop(~Json.is_ws, g, c <> xs, t, n, i, cur, ws)) :
    {Json.runb(F, g, Json.level.r(depth, Json.value.r(n, stack, _)), n, Shared.strict.mode(cfg), Shared.depth.cap(cfg, n)) == R(cfg, F, g, t, n, sb, depth) : Maybe<&1, Json.Val>}
  %Equal.sym(Array<U32> & Json.Sb, Json.value.b((Tree.reify(U32, t), c), n, i, stack), (Tree.reify(U32, t), sb), vb) :
    {Json.runb(F, g, Json.level.r(depth, _), n, Shared.strict.mode(cfg), Shared.depth.cap(cfg, n)) == R(cfg, F, g, t, n, sb, depth) : Maybe<&1, Json.Val>}
  {==}

def number.at(+cfg: Shared.Config, +c: U32, +more: List<&2, U32>, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +i: U32, +j: U32, +f: Nat, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +octs: Model.octets(c <> more), +fit: MNat.lt(Nat.add(String.length(Model.byte.text(c <> more)), 3n), limit), -stack: List<&1, Json.Open>, +depth: U32,
  +cs: Scan.Cur(List.append(&2, U32, c <> more, rest), t, n, i), +ej: {Nat.add(Scan.len(rest), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +valid: Num2.valid(c <> more, 0), +end: Num2.boundary(c <> more, 0, rest), +hg: MNat.le(Scan.len(c <> more), g), first: NumFirst(c, Tree.reify(U32, t), n, i, stack)) ->
  {R(cfg, 1n+Nat.add(steps(c <> more, 0), f), g, t, n, Json.BValue{i, stack}, depth) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(c <> more)}, j, stack}, depth) : Maybe<&1, Json.Val>}:
  match first:
    case Tuple{+ws, vb}:
      +F = Nat.add(steps(c <> more, 0), f)
      Equal.trans(Maybe<&1, Json.Val>, R(cfg, 1n+F, g, t, n, Json.BValue{i, stack}, depth), R(cfg, F, g, t, n, Json.BNum{i, i, 0, stack}, depth), R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(c <> more)}, j, stack}, depth),
        value.step(cfg, F, g, t, n, i, c, List.append(&2, U32, more, rest), stack, depth, Json.BNum{i, i, 0, stack}, cs, ws, vb),
        walk(cfg, c <> more, Shared.loop(0), Json.digit(c), g, 0, i, i, f, c <> more, rest, t, n, g, i, j, limit, hu, octs, fit, cs, ej, stack, depth,
          {==}, {==}, pend.fresh(Shared.loop(0), g, t, n, i, Scan.len(c <> more), hg), hg, cs, valid, end))

def number(+cfg: Shared.Config, +s: List<&2, U32>, +rest: List<&2, U32>, +t: Tree.Tree<U32>, +n: U32, +g: Nat, +i: U32, +j: U32, +f: Nat, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +octs: Model.octets(s), +fit: MNat.lt(Nat.add(String.length(Model.byte.text(s)), 3n), limit), -stack: List<&1, Json.Open>, +depth: U32,
  +cs: Scan.Cur(List.append(&2, U32, s, rest), t, n, i), +ej: {Nat.add(Scan.len(rest), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +valid: Num2.valid(s, 0), +end: Num2.boundary(s, 0, rest), +hg: MNat.le(Scan.len(s), g)) ->
  {R(cfg, 1n+Nat.add(steps(s, 0), f), g, t, n, Json.BValue{i, stack}, depth) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, j, stack}, depth) : Maybe<&1, Json.Val>}:
  match s:
    case Nil{}:
      Empty.absurd({R(cfg, 1n+Nat.add(steps(s, 0), f), g, t, n, Json.BValue{i, stack}, depth) == R(cfg, f, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, j, stack}, depth) : Maybe<&1, Json.Val>}, Shared.false_true(valid))
    case +c <> +more:
      match valid:
        case Tuple{+ok, +rest_ok}:
          number.at(cfg, c, more, rest, t, n, g, i, j, f, limit, hu, octs, fit, stack, depth, cs, ej, (ok, rest_ok), end, hg, nf(c, Tree.reify(U32, t), n, i, stack, ok))
