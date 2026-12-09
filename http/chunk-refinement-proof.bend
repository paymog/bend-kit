# A complete packed feed is equivalent to the byte-by-byte string decoder.
import Base
import ./pure.bend as Http
import ./packed-chunk-proof.bend as Bulk
import ./chunk-view-proof.bend as View
import ./chunk-step-proof.bend as Step
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/slice-proof.bend as Slice
import ../bytes/copy-model.bend as Copy
import ../bytes/canonical-model.bend as Model
import ../bits/array-proof.bend as Bound
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

import ../bytes/search-proof.bend as Search

def active(+len: U32, +i: U32, +st: Http.Dc) -> Bool:
  Bool.and(U32.is_lt(i, len), Http.dc.live(st))

def Ready(+len: U32, +i: U32, +f: Nat) -> Data:
  MNat.le(U32.to_nat(len), Nat.add(f, U32.to_nat(i)))

def Canon(+len: U32, +t: Tree.Tree<U32>) -> Data:
  {Local.canonical(Local.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}

def Bounded(+len: U32, +limit: Nat) -> Data:
  MNat.lt(Nat.add(U32.to_nat(len), 3n), limit)

def stopped(inside: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32, +st: Http.Dc, -parts: List<&1, Bytes.Bytes>,
    +canon: Canon(len, t), +limit: Nat, +size: Bounded(len, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    e: {U32.is_lt(i, len) == inside : Bool}, stop: {Bool.and(inside, Http.dc.live(st)) == False{} : Bool}) ->
    {View.view_of(st, View.body_rev(parts), View.suffix(len, t, i)) == View.pending(len, t, i, st, parts) : Http.Dco}:
  match inside:
    case True{}:
      View.feed_done(st, View.suffix(len, t, i), View.body_rev(parts), stop)
    case False{}:
      View.stop_empty(st, View.suffix(len, t, i), View.body_rev(parts),
        View.no_bytes(len, t, i, canon, limit, size, fits, Bound.u32_ge_bound(i, len, e)))

def before(+len: U32, +i: U32, +st: Http.Dc, h: {active(len, i, st) == True{} : Bool}) ->
    MNat.lt(U32.to_nat(i), U32.to_nat(len)):
  Bound.u32_lt_bound(i, len, MBool.eq_true_of_and_left(U32.is_lt(i, len), Http.dc.live(st), h))

def Obs(+f: Nat, +len: U32, +t: Tree.Tree<U32>, +i: U32, +st: Http.Dc, -parts: List<&1, Bytes.Bytes>) -> Type:
  {View.view(Bulk.feed(f, Bulk.moved(len, i, st, parts), len, t)) == View.pending(len, t, i, st, parts) : Http.Dco}

def Continue(+f: Nat, +len: U32, +t: Tree.Tree<U32>) -> Type:
  @+i:U32 -> @+st:Http.Dc -> @-parts:List<&1, Bytes.Bytes> ->
    MNat.le(U32.to_nat(i), U32.to_nat(len)) -> Ready(len, i, f) -> Step.valid(st) -> Obs(f, len, t, i, st, parts)

def Control(+st: Http.Dc) -> Type:
  @+c:U32 -> @-s:String -> @-a:String ->
    {Http.dc.feed(SCon{Chr{c}, s}, st, a) == Http.dc.feed(s, Http.dc.step(st, c), a) : Http.Dco}

def control_go(+f: Nat, +len: U32, +t: Tree.Tree<U32>, +i: U32, +st: Http.Dc, -parts: List<&1, Bytes.Bytes>,
    +canon: Canon(len, t), +limit: Nat, +size: Bounded(len, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +inside: MNat.lt(U32.to_nat(i), U32.to_nat(len)), budget: Ready(len, i, 1n+f),
    e: {Bulk.step(len, t, i, st, parts) == Bulk.byte(Bulk.get(U32.is_lt(i, len), t, i), len, i, st, parts) : Bulk.BulkState},
    advance: Control(st), cont: Continue(f, len, t)) ->
    {View.view(Bulk.feed(f, Bulk.step(len, t, i, st, parts), len, t)) == View.pending(len, t, i, st, parts) : Http.Dco}:
  +k = U32.to_nat(i)
  +l = U32.to_nat(len)
  +j = U32.add(i, 1)
  +c = Packed.peek(t, i)
  +next = Http.dc.step(st, c)
  -a = View.body_rev(parts)
  +s = View.suffix(len, t, j)
  +le = MNat.succ_le_of_lt(k, l, inside)
  +inc = Packed.add_one_nat(i, MNat.lt_of_le_of_lt(1n+k, l, Lemmas.pow2(32n), le, Lemmas.u32_to_nat_lt(len)))
  +sum = Equal.trans(Nat, U32.to_nat(j), 1n+k, Nat.add(k, 1n), inc, Equal.sym(Nat, Nat.add(k, 1n), 1n+k, Copy.add_one(k)))
  +within : MNat.le(U32.to_nat(j), l) = (%Equal.sym(Nat, U32.to_nat(j), 1n+k, inc) : MNat.le(_, l); le)
  +lt : {U32.is_lt(i, len) == True{} : Bool} = (%Equal.sym(Bool, U32.is_lt(i, len), Nat.is_lt(k, l), Lemmas.u32_is_lt_nat(i, len)) : {_ == True{} : Bool}; inside)
  %Equal.sym(Bulk.BulkState, Bulk.step(len, t, i, st, parts), Bulk.byte(Bulk.get(U32.is_lt(i, len), t, i), len, i, st, parts), e) :
    {View.view(Bulk.feed(f, _, len, t)) == View.pending(len, t, i, st, parts) : Http.Dco}
  %Equal.sym(Bool, U32.is_lt(i, len), True{}, lt) :
    {View.view(Bulk.feed(f, Bulk.byte(Bulk.get(_, t, i), len, i, st, parts), len, t)) == View.pending(len, t, i, st, parts) : Http.Dco}
  %Equal.sym(String, View.suffix(len, t, i), SCon{Chr{c}, s}, Step.at_byte(len, t, i, canon, limit, size, fits, inside)) :
    {View.view(Bulk.feed(f, Bulk.moved(len, j, next, parts), len, t)) == Http.dc.feed(_, st, a) : Http.Dco}
  %Equal.sym(Http.Dco, Http.dc.feed(SCon{Chr{c}, s}, st, a), Http.dc.feed(s, next, a), advance(c, s, a)) :
    {View.view(Bulk.feed(f, Bulk.moved(len, j, next, parts), len, t)) == _ : Http.Dco}
  cont(j, next, parts, within, Step.progress(f, len, i, 1, sum, {==}, budget), Step.valid_step(st, c))

def run_go.of(+f: Nat, +len: U32, +t: Tree.Tree<U32>, +i: U32, +k: U32, -parts: List<&1, Bytes.Bytes>,
    +canon: Canon(len, t), +limit: Nat, +size: Bounded(len, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +within: MNat.le(U32.to_nat(i), U32.to_nat(len)), budget: Ready(len, i, 1n+f),
    h: MNat.lt(0n, U32.to_nat(U32.min(k, U32.sub(len, i)))) & MNat.le(U32.to_nat(U32.min(k, U32.sub(len, i))), U32.to_nat(k)),
    cont: Continue(f, len, t)) ->
    {View.view(Bulk.feed(f, Bulk.step(len, t, i, Http.DcData{k}, parts), len, t)) == View.pending(len, t, i, Http.DcData{k}, parts) : Http.Dco}:
  (+pos, m_ok) = h
  +r = U32.sub(len, i)
  +m = U32.min(k, r)
  +j = U32.add(i, m)
  +st = Http.dc.data(k, m)
  -ps : List<&1, Bytes.Bytes> = Con{Bulk.slice(len, t, i, m), parts}
  +rem = Slice.min_le(k, r)
  +l = U32.to_nat(len)
  +n = Nat.add(U32.to_nat(i), U32.to_nat(m))
  +have = Step.step_offset(len, i, m, within, rem)
  +es = Lemmas.u32_add_nat(i, m, MNat.lt_of_le_of_lt(n, l, Lemmas.pow2(32n), have, Lemmas.u32_to_nat_lt(len)))
  +within2 : MNat.le(U32.to_nat(j), l) = (%Equal.sym(Nat, U32.to_nat(j), n, es) : MNat.le(_, l); have)
  %Equal.sym(Http.Dco, View.pending(len, t, i, Http.DcData{k}, parts), View.pending(len, t, j, st, ps),
      Step.run_window(len, t, i, m, k, parts, canon, limit, size, fits, within, es, rem, pos, m_ok)) :
    {View.view(Bulk.feed(f, Bulk.moved(len, j, st, ps), len, t)) == _ : Http.Dco}
  cont(j, st, ps, within2, Step.progress(f, len, i, m, es, pos, budget), Step.valid_data(U32.is_le(k, m), k, m, {==}))

def run_go(+f: Nat, +len: U32, +t: Tree.Tree<U32>, +i: U32, +k: U32, -parts: List<&1, Bytes.Bytes>,
    canon: Canon(len, t), +limit: Nat, size: Bounded(len, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    +inside: MNat.lt(U32.to_nat(i), U32.to_nat(len)), budget: Ready(len, i, 1n+f), kp: MNat.lt(0n, U32.to_nat(k)),
    cont: Continue(f, len, t)) ->
    {View.view(Bulk.feed(f, Bulk.step(len, t, i, Http.DcData{k}, parts), len, t)) == View.pending(len, t, i, Http.DcData{k}, parts) : Http.Dco}:
  +l = U32.to_nat(len)
  +p = U32.to_nat(i)
  +r = U32.sub(len, i)
  +le = MNat.le_of_lt(p, l, inside)
  +rp : MNat.lt(0n, U32.to_nat(r)) = (
    %Equal.sym(Nat, U32.to_nat(r), Nat.sub(l, p), Lemmas.u32_sub_nat(len, i, le)) : MNat.lt(0n, _)
    Step.pos_sub(l, p, inside))
  run_go.of(f, len, t, i, k, parts, canon, limit, size, fits, le, budget, Step.read_min(U32.is_lt(k, r), k, r, {==}, kp, rp), cont)

def advancing(+st: Http.Dc, +f: Nat, +len: U32, +t: Tree.Tree<U32>, +i: U32, -parts: List<&1, Bytes.Bytes>,
    canon: Canon(len, t), +limit: Nat, size: Bounded(len, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    +running: {active(len, i, st) == True{} : Bool}, budget: Ready(len, i, 1n+f), sane: Step.valid(st),
    cont: Continue(f, len, t)) ->
    {View.view(Bulk.feed(f, Bulk.step(len, t, i, st, parts), len, t)) == View.pending(len, t, i, st, parts) : Http.Dco}:
  match st:
    case Http.DcData{+k}:
      run_go(f, len, t, i, k, parts, canon, limit, size, fits, before(len, i, Http.DcData{k}, running), budget, sane, cont)
    case Http.DcBad{}:
      Empty.absurd({View.view(Bulk.feed(f, Bulk.step(len, t, i, Http.DcBad{}, parts), len, t)) == View.pending(len, t, i, Http.DcBad{}, parts) : Http.Dco},
        MBool.false_ne_true()(MBool.eq_true_of_and_right(U32.is_lt(i, len), False{}, running)))
    case Http.DcDone{}:
      Empty.absurd({View.view(Bulk.feed(f, Bulk.step(len, t, i, Http.DcDone{}, parts), len, t)) == View.pending(len, t, i, Http.DcDone{}, parts) : Http.Dco},
        MBool.false_ne_true()(MBool.eq_true_of_and_right(U32.is_lt(i, len), False{}, running)))
    case Http.DcSize{a, b}:
      control_go(f, len, t, i, Http.DcSize{a, b}, parts, canon, limit, size, fits, before(len, i, Http.DcSize{a, b}, running), budget, {==}, c => s => r => {==}, cont)
    case Http.DcExt{n}:
      control_go(f, len, t, i, Http.DcExt{n}, parts, canon, limit, size, fits, before(len, i, Http.DcExt{n}, running), budget, {==}, c => s => r => {==}, cont)
    case Http.DcSizeLf{n}:
      control_go(f, len, t, i, Http.DcSizeLf{n}, parts, canon, limit, size, fits, before(len, i, Http.DcSizeLf{n}, running), budget, {==}, c => s => r => {==}, cont)
    case Http.DcDataCr{}:
      control_go(f, len, t, i, Http.DcDataCr{}, parts, canon, limit, size, fits, before(len, i, Http.DcDataCr{}, running), budget, {==}, c => s => r => {==}, cont)
    case Http.DcDataLf{}:
      control_go(f, len, t, i, Http.DcDataLf{}, parts, canon, limit, size, fits, before(len, i, Http.DcDataLf{}, running), budget, {==}, c => s => r => {==}, cont)
    case Http.DcTr{j}:
      control_go(f, len, t, i, Http.DcTr{j}, parts, canon, limit, size, fits, before(len, i, Http.DcTr{j}, running), budget, {==}, c => s => r => {==}, cont)

def sound(f: Nat, go: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32, +st: Http.Dc, -parts: List<&1, Bytes.Bytes>,
    +canon: Canon(len, t), +limit: Nat, +size: Bounded(len, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    e: {active(len, i, st) == go : Bool}, within: MNat.le(U32.to_nat(i), U32.to_nat(len)),
    budget: Ready(len, i, f), sane: Step.valid(st)) ->
    {View.view(Bulk.feed(f, Bulk.BulkState{go, i, st, parts}, len, t)) == View.pending(len, t, i, st, parts) : Http.Dco}:
  match f go:
    case 0n _:
      %Equal.sym(Http.Dco, View.view(Bulk.finish(len, t, i, st, parts)), View.view_of(st, View.body_rev(parts), View.suffix(len, t, i)),
          View.view_finish(len, t, i, st, parts, canon, limit, size, fits, within)) :
        {_ == View.pending(len, t, i, st, parts) : Http.Dco}
      View.stop_empty(st, View.suffix(len, t, i), View.body_rev(parts), View.no_bytes(len, t, i, canon, limit, size, fits, budget))
    case 1n+p False{}:
      %Equal.sym(Http.Dco, View.view(Bulk.finish(len, t, i, st, parts)), View.view_of(st, View.body_rev(parts), View.suffix(len, t, i)),
          View.view_finish(len, t, i, st, parts, canon, limit, size, fits, within)) :
        {_ == View.pending(len, t, i, st, parts) : Http.Dco}
      stopped(U32.is_lt(i, len), len, t, i, st, parts, canon, limit, size, fits, {==}, e)
    case 1n+ +p True{}:
      advancing(st, p, len, t, i, parts, canon, limit, size, fits, e, budget, sane,
        +j => +next => ps => inside => left => ok =>
          sound(p, active(len, j, next), len, t, j, next, ps, canon, limit, size, fits, {==}, inside, left, ok))

def ck_view(+len: U32, +t: Tree.Tree<U32>, +st: Http.Dc, parts: List<&1, Bytes.Bytes>,
    canon: Canon(len, t), +limit: Nat, size: Bounded(len, limit), fits: MNat.le(limit, Lemmas.pow2(32n)), sane: Step.valid(st)) ->
    {View.view(Http.ck(Bulk.buf(len, t), st, parts)) ==
      Http.dc.feed(Search.visible(len, t), st, View.body_rev(parts)) : Http.Dco}:
  +n = U32.to_nat(len)
  %Equal.sym(Http.Ck, Http.ck(Bulk.buf(len, t), st, parts), Bulk.feed(n, Bulk.moved(len, 0, st, parts), len, t), Bulk.ck_tree(len, t, st, parts)) :
    {View.view(_) == Http.dc.feed(Search.visible(len, t), st, View.body_rev(parts)) : Http.Dco}
  sound(n, active(len, 0, st), len, t, 0, st, parts, canon, limit, size, fits, {==}, MNat.zero_le(n),
    (%MNat.add_zero_sym(n) : MNat.le(n, _); MNat.le_refl(n)), sane)
