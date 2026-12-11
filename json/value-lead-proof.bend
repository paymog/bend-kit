import Base
import ./json.bend as Json
import ./scan-proof.bend as Scan
import ./number-scan-proof.bend as NumScan
import ./list-proof.bend as Wire
import ./structure-proof.bend as Tr
import ./value-model.bend as Model
import ../lemmas/array.bend as AT
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Parser steps at structural bytes
# --------------------------------

def ws.stop(+g: Nat, +xs: List<&2, U32>, +t: AT.Tree<U32>, +n: U32, +i: U32, +cur: Scan.Cur(xs, t, n, i), +ws: {Json.is_ws(Scan.first(xs)) == False{} : Bool}) ->
  {(AT.reify(U32, t), i, Scan.first(xs)) == Json.run(~Json.is_ws, g, AT.reify(U32, t), n, i) : Array<U32> & U32 & U32}:
  Equal.sym(Array<U32> & U32 & U32, Json.run(~Json.is_ws, g, AT.reify(U32, t), n, i), (AT.reify(U32, t), i, Scan.first(xs)), Scan.run.stop(~Json.is_ws, g, xs, t, n, i, cur, ws))

def value.step(+cfg: NumScan.Config, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +xs: List<&2, U32>, -stack: List<&1, Json.Open>, +d: U32, -sb: Json.Sb,
  +cur: Scan.Cur(xs, t, n, i), +ws: {Json.is_ws(Scan.first(xs)) == False{} : Bool}, vb: {Json.value.b((AT.reify(U32, t), Scan.first(xs)), n, i, stack) == (AT.reify(U32, t), sb) : Array<U32> & Json.Sb}) ->
  {NumScan.R(cfg, 1n+F, g, t, n, Json.BValue{i, stack}, d) == NumScan.R(cfg, F, g, t, n, sb, d) : Maybe<&1, Json.Val>}:
  %ws.stop(g, xs, t, n, i, cur, ws) : {Json.runb(F, g, Json.level.r(d, Json.value.r(n, stack, _)), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == NumScan.R(cfg, F, g, t, n, sb, d) : Maybe<&1, Json.Val>}
  %Equal.sym(Array<U32> & Json.Sb, Json.value.b((AT.reify(U32, t), Scan.first(xs)), n, i, stack), (AT.reify(U32, t), sb), vb) : {Json.runb(F, g, Json.level.r(d, _), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == NumScan.R(cfg, F, g, t, n, sb, d) : Maybe<&1, Json.Val>}
  {==}

def first.step(+cfg: NumScan.Config, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +xs: List<&2, U32>, -open: Json.Open, -stack: List<&1, Json.Open>, +d: U32, -sb: Json.Sb, +d2: U32,
  +cur: Scan.Cur(xs, t, n, i), +ws: {Json.is_ws(Scan.first(xs)) == False{} : Bool}, +lt: {U32.is_lt(d, NumScan.depth.cap(cfg, n)) == True{} : Bool},
  fa: {Json.first.at(AT.reify(U32, t), Scan.first(xs), i, d, open, stack) == (AT.reify(U32, t), sb, d2) : Array<U32> & Json.Sb & U32}) ->
  {NumScan.R(cfg, 1n+F, g, t, n, Json.BFirst{i, open, stack}, d) == NumScan.R(cfg, F, g, t, n, sb, d2) : Maybe<&1, Json.Val>}:
  %ws.stop(g, xs, t, n, i, cur, ws) : {Json.runb(F, g, Json.first.limit(NumScan.depth.cap(cfg, n), d, open, stack, _), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == NumScan.R(cfg, F, g, t, n, sb, d2) : Maybe<&1, Json.Val>}
  %Equal.sym(Bool, U32.is_lt(d, NumScan.depth.cap(cfg, n)), True{}, lt) : {Json.runb(F, g, Json.first.r(_, d, open, stack, (AT.reify(U32, t), i, Scan.first(xs))), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == NumScan.R(cfg, F, g, t, n, sb, d2) : Maybe<&1, Json.Val>}
  %Equal.sym(Array<U32> & Json.Sb & U32, Json.first.at(AT.reify(U32, t), Scan.first(xs), i, d, open, stack), (AT.reify(U32, t), sb, d2), fa) : {Json.runb(F, g, _, n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == NumScan.R(cfg, F, g, t, n, sb, d2) : Maybe<&1, Json.Val>}
  {==}

def sep.step(+cfg: NumScan.Config, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +xs: List<&2, U32>, -open: Json.Open, -up: List<&1, Json.Open>, +d: U32, -sb: Json.Sb, +d2: U32,
  +cur: Scan.Cur(xs, t, n, i), +ws: {Json.is_ws(Scan.first(xs)) == False{} : Bool},
  sa: {Json.sep.at(AT.reify(U32, t), Scan.first(xs), i, d, open, up) == (AT.reify(U32, t), sb, d2) : Array<U32> & Json.Sb & U32}) ->
  {NumScan.R(cfg, 1n+F, g, t, n, Json.BSep{i, open, up}, d) == NumScan.R(cfg, F, g, t, n, sb, d2) : Maybe<&1, Json.Val>}:
  %ws.stop(g, xs, t, n, i, cur, ws) : {Json.runb(F, g, Json.sep.r(d, open, up, _), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == NumScan.R(cfg, F, g, t, n, sb, d2) : Maybe<&1, Json.Val>}
  %Equal.sym(Array<U32> & Json.Sb & U32, Json.sep.at(AT.reify(U32, t), Scan.first(xs), i, d, open, up), (AT.reify(U32, t), sb, d2), sa) : {Json.runb(F, g, _, n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == NumScan.R(cfg, F, g, t, n, sb, d2) : Maybe<&1, Json.Val>}
  {==}

def colon.step(+cfg: NumScan.Config, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +xs: List<&2, U32>, -k: Bytes.Bytes, -stack: List<&1, Json.Open>, +d: U32, -sb: Json.Sb,
  +cur: Scan.Cur(xs, t, n, i), +ws: {Json.is_ws(Scan.first(xs)) == False{} : Bool},
  cb: {Json.colon.b((AT.reify(U32, t), Scan.first(xs)), k, i, stack) == (AT.reify(U32, t), sb) : Array<U32> & Json.Sb}) ->
  {NumScan.R(cfg, 1n+F, g, t, n, Json.BColon{k, i, stack}, d) == NumScan.R(cfg, F, g, t, n, sb, d) : Maybe<&1, Json.Val>}:
  %ws.stop(g, xs, t, n, i, cur, ws) : {Json.runb(F, g, Json.level.r(d, Json.colon.r(k, stack, _)), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == NumScan.R(cfg, F, g, t, n, sb, d) : Maybe<&1, Json.Val>}
  %Equal.sym(Array<U32> & Json.Sb, Json.colon.b((AT.reify(U32, t), Scan.first(xs)), k, i, stack), (AT.reify(U32, t), sb), cb) : {Json.runb(F, g, Json.level.r(d, _), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == NumScan.R(cfg, F, g, t, n, sb, d) : Maybe<&1, Json.Val>}
  {==}

# The end of input after the value.
def end.step(+cfg: NumScan.Config, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, -v: Json.Val, +d: U32, +e: {Nat.add(0n, U32.to_nat(i)) == U32.to_nat(n) : Nat}) ->
  {NumScan.R(cfg, 2n+F, g, t, n, Json.BEnd{v, i}, d) == Some{v} : Maybe<&1, Json.Val>}:
  %ws.stop(g, Nil{}, t, n, i, (Unit{}, e), {==}) : {Json.runb(1n+F, g, Json.level.r(d, Json.end.r(v, _)), n, NumScan.strict.mode(cfg), NumScan.depth.cap(cfg, n)) == Some{v} : Maybe<&1, Json.Val>}
  {==}

# A first item's lead byte opens it one level down.
# --------------------------------------------------

def Lead(+c: U32, +t: AT.Tree<U32>, +i: U32, +d: U32, -open: Json.Open, -stack: List<&1, Json.Open>) -> Type:
  {Json.is_ws(c) == False{} : Bool} & {Json.first.at(AT.reify(U32, t), c, i, d, open, stack) == (AT.reify(U32, t), Json.first.b.open(open, i, stack), U32.add(d, 1)) : Array<U32> & Json.Sb & U32}

def lead.lit(+c: U32, +lit: U32, +t: AT.Tree<U32>, +i: U32, +d: U32, -open: Json.Open, -stack: List<&1, Json.Open>, +e: {c == lit : U32}, h: Lead(lit, t, i, d, open, stack)) -> Lead(c, t, i, d, open, stack):
  %Equal.sym(U32, c, lit, e) : Lead(_, t, i, d, open, stack)
  h

def lead.dig(k: Nat, +c: U32, +t: AT.Tree<U32>, +i: U32, +d: U32, -open: Json.Open, -stack: List<&1, Json.Open>, +e: {U32.to_nat(c) == Nat.add(48n, k) : Nat}, +hk: MNat.le(Nat.add(48n, k), 57n)) -> Lead(c, t, i, d, open, stack):
  match k:
    case 0n:
      lead.lit(c, 48, t, i, d, open, stack, Lemmas.u32_to_nat_inj(c, 48, e), ({==}, {==}))
    case 1n:
      lead.lit(c, 49, t, i, d, open, stack, Lemmas.u32_to_nat_inj(c, 49, e), ({==}, {==}))
    case 2n:
      lead.lit(c, 50, t, i, d, open, stack, Lemmas.u32_to_nat_inj(c, 50, e), ({==}, {==}))
    case 3n:
      lead.lit(c, 51, t, i, d, open, stack, Lemmas.u32_to_nat_inj(c, 51, e), ({==}, {==}))
    case 4n:
      lead.lit(c, 52, t, i, d, open, stack, Lemmas.u32_to_nat_inj(c, 52, e), ({==}, {==}))
    case 5n:
      lead.lit(c, 53, t, i, d, open, stack, Lemmas.u32_to_nat_inj(c, 53, e), ({==}, {==}))
    case 6n:
      lead.lit(c, 54, t, i, d, open, stack, Lemmas.u32_to_nat_inj(c, 54, e), ({==}, {==}))
    case 7n:
      lead.lit(c, 55, t, i, d, open, stack, Lemmas.u32_to_nat_inj(c, 55, e), ({==}, {==}))
    case 8n:
      lead.lit(c, 56, t, i, d, open, stack, Lemmas.u32_to_nat_inj(c, 56, e), ({==}, {==}))
    case 9n:
      lead.lit(c, 57, t, i, d, open, stack, Lemmas.u32_to_nat_inj(c, 57, e), ({==}, {==}))
    case 10n+p:
      Empty.absurd(Lead(c, t, i, d, open, stack), NumScan.false_true(hk))

def lead.digit(+c: U32, +t: AT.Tree<U32>, +i: U32, +d: U32, -open: Json.Open, -stack: List<&1, Json.Open>, +ed: {Json.digit(c) == True{} : Bool}) -> Lead(c, t, i, d, open, stack):
  +x = U32.to_nat(c)
  +lo : MNat.le(48n, x) = NumScan.le.of.u32(48, c, NumScan.and.left(U32.is_le(48, c), U32.is_le(c, 57), ed))
  +hi : MNat.le(x, 57n) = NumScan.le.of.u32(c, 57, NumScan.and.right(U32.is_le(48, c), U32.is_le(c, 57), ed))
  +k = Nat.sub(x, 48n)
  +e : {x == Nat.add(48n, k) : Nat} = Equal.trans(Nat, x, Nat.add(k, 48n), Nat.add(48n, k), Equal.sym(Nat, Nat.add(k, 48n), x, MNat.sub_add_cancel(x, 48n, lo)), MNat.add_comm(k, 48n))
  lead.dig(k, c, t, i, d, open, stack, e, (%e : MNat.le(_, 57n); hi))

def lead.of(b45: Bool, b48: Bool, bd: Bool, +c: U32, +t: AT.Tree<U32>, +i: U32, +d: U32, -open: Json.Open, -stack: List<&1, Json.Open>,
  +e45: {U32.is_eq(c, 45) == b45 : Bool}, +e48: {U32.is_eq(c, 48) == b48 : Bool}, +ed: {Json.digit(c) == bd : Bool},
  ok: {U32.is_eq(Bool.pick(U32, b45, 1, Bool.pick(U32, b48, 2, Bool.pick(U32, bd, 3, 99))), 99) == False{} : Bool}) -> Lead(c, t, i, d, open, stack):
  match b45 b48 bd:
    case True{} _ _:
      lead.lit(c, 45, t, i, d, open, stack, Packed.u32_eq_true(c, 45, e45), ({==}, {==}))
    case False{} True{} _:
      lead.lit(c, 48, t, i, d, open, stack, Packed.u32_eq_true(c, 48, e48), ({==}, {==}))
    case False{} False{} True{}:
      lead.digit(c, t, i, d, open, stack, ed)
    case False{} False{} False{}:
      Empty.absurd(Lead(c, t, i, d, open, stack), NumScan.false_true(Equal.sym(Bool, True{}, False{}, ok)))

def lead.num(+c: U32, +t: AT.Tree<U32>, +i: U32, +d: U32, -open: Json.Open, -stack: List<&1, Json.Open>, +ok: {U32.is_eq(Json.num.trans(0, c), 99) == False{} : Bool}) -> Lead(c, t, i, d, open, stack):
  lead.of(U32.is_eq(c, 45), U32.is_eq(c, 48), Json.digit(c), c, t, i, d, open, stack, {==}, {==}, {==}, ok)

# The lead byte of any value written first.
def lead(+v: Tr.Value, +rest: List<&2, Tr.Token>, +valid: Wire.Value.valid(v), +t: AT.Tree<U32>, +i: U32, +d: U32, -open: Json.Open, -stack: List<&1, Json.Open>) -> Lead(Scan.first(Wire.render(Tr.emit(v, True{}, rest))), t, i, d, open, stack):
  match v:
    case Tr.Leaf{Tr.SNull{}}:
      ({==}, {==})
    case Tr.Leaf{Tr.SFlag{True{}}}:
      ({==}, {==})
    case Tr.Leaf{Tr.SFlag{False{}}}:
      ({==}, {==})
    case Tr.Leaf{Tr.SText{s}}:
      ({==}, {==})
    case Tr.Leaf{Tr.SNumber{Nil{}}}:
      Empty.absurd(Lead(Scan.first(Wire.render(rest)), t, i, d, open, stack), NumScan.false_true(valid))
    case Tr.Leaf{Tr.SNumber{+c <> s}}:
      match valid:
        case Tuple{+ok, more}:
          lead.num(c, t, i, d, open, stack, ok)
    case Tr.ArrayOf{Nil{}}:
      ({==}, {==})
    case Tr.ArrayOf{h <> tl}:
      ({==}, {==})
    case Tr.ObjectOf{Nil{}}:
      ({==}, {==})
    case Tr.ObjectOf{Tr.Field{k, w} <> tl}:
      ({==}, {==})

# Models of container contents
# ----------------------------

def vals(xs: List<&2, Tr.Value>) -> List<&1, Json.Val>:
  match xs:
    case Nil{}:
      Nil{}
    case h <> t:
      Model.reify(h) <> vals(t)

def fields(xs: List<&2, Tr.Field>) -> List<&1, Bytes.Bytes & Json.Val>:
  match xs:
    case Nil{}:
      Nil{}
    case Tr.Field{k, w} <> t:
      (Model.pack(k), Model.reify(w)) <> fields(t)

def reify.array(+xs: List<&2, Tr.Value>) -> {Model.reify(Tr.ArrayOf{xs}) == Json.Arr{vals(xs)} : Json.Val}:
  match xs:
    case Nil{}:
      {==}
    case +h <> +t:
      %reify.array(t) : {Model.array.cons(Model.reify(h), Model.reify(Tr.ArrayOf{t})) == Model.array.cons(Model.reify(h), _) : Json.Val}
      {==}

def reify.object(+xs: List<&2, Tr.Field>) -> {Model.reify(Tr.ObjectOf{xs}) == Json.Obj{fields(xs)} : Json.Val}:
  match xs:
    case Nil{}:
      {==}
    case Tr.Field{+k, +w} <> +t:
      %reify.object(t) : {Model.object.cons(Model.pack(k), Model.reify(w), Model.reify(Tr.ObjectOf{t})) == Model.object.cons(Model.pack(k), Model.reify(w), _) : Json.Val}
      {==}
