# The translation-validation check: a table that passes decodes each checked code to its symbol.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./reader-proof.bend as R
import ./zlib.bend as Z
import ../lemmas/array.bend as Tree
import ../bytes/lane-proof.bend as Lane
import ../bytes/canonical-model.bend as BM
import ../bits/field-proof.bend as Field
import ../bits/capacity-proof.bend as Cap
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- the check on tree snapshots of the tables

def hf(+max: U32, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>) -> Bits.Huff:
  Bits.Huff{False{}, max, Tree.reify(U32, tt), Tree.reify(U32, ts)}

# The entry decode.sub answers: the root entry, or the secondary entry it points to.
def ent.sub(ptr: Bool, +ts: Tree.Tree<U32>, +max: U32, +w: U32, +e: U32) -> U32:
  match ptr:
    case False{}:
      e
    case True{}:
      +width = (max - 9 : U32)
      +all = Bits.field(False{}, max, w)
      +i = Bool.pick(U32, False{}, (all .&. (U32.shln(1, U32.to_nat(width)) - 1) : U32), U32.shrn(all, 9n))
      Tree.read(U32, ts, (U32.shrn(e, 5n) + i : U32))

def root.e(+tt: Tree.Tree<U32>, +max: U32, +w: U32) -> U32:
  Tree.read(U32, tt, Bits.field(False{}, U32.min(max, 9), w))

def ptr(+e: U32) -> Bool:
  U32.is_eq((e .&. 31 : U32), 31)

# The entry Bits.Huff.decode finds for window w.
def ent(+tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +w: U32) -> U32:
  ent.sub(ptr(root.e(tt, max, w)), ts, max, w, root.e(tt, max, w))

def one_b(+tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +short: Bool, +s: U32, +l: U32, +w: U32) -> Bool:
  +x = ent(tt, ts, max, w)
  Bool.and(Bool.not(Bool.and(short, ptr(root.e(tt, max, w)))), Bool.and(U32.is_eq((x .&. 31 : U32), l), U32.is_eq(U32.shrn(x, 5n), s)))

def wk(+c: U32, +l: U32, +i: U32) -> U32:
  (c .|. U32.shln(i, U32.to_nat(l)) : U32)

def all_b(k: Nat, +ok: Bool, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +short: Bool, +s: U32, +l: U32, +c: U32, +i: U32) -> Bool:
  match k:
    case 0n:
      ok
    case 1n+p:
      all_b(p, Bool.and(ok, one_b(tt, ts, max, short, s, l, wk(c, l, i))), tt, ts, max, short, s, l, c, (i + 1 : U32))

def short(+max: U32, +l: U32) -> Bool:
  U32.is_le(l, U32.min(max, 9))

def span(+max: U32, +l: U32) -> U32:
  Bool.pick(U32, short(max, l), (U32.min(max, 9) - l : U32), (max - l : U32))

def count(+max: U32, +l: U32) -> Nat:
  U32.to_nat(U32.shln(1, U32.to_nat(span(max, l))))

def sym_b(z: Bool, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +s: U32, +l: U32, +c: U32) -> Bool:
  match z:
    case True{}:
      True{}
    case False{}:
      all_b(count(max, l), U32.is_le(l, max), tt, ts, max, short(max, l), s, l, (c .&. Bits.mask(l) : U32), 0)

def code_l(+v: U32) -> U32:
  (v .&. 31 : U32)

def code_c(+v: U32) -> U32:
  U32.shrn(v, 5n)

def tab_b(k: Nat, +ok: Bool, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +ta: Tree.Tree<U32>, +s: U32) -> Bool:
  match k:
    case 0n:
      ok
    case 1n+p:
      +v = Tree.read(U32, ta, s)
      tab_b(p, Bool.and(ok, sym_b(U32.is_eq(code_l(v), 0), tt, ts, max, s, code_l(v), code_c(v))), tt, ts, max, ta, (s + 1 : U32))

# ---- the shipped check computes the model and hands the arrays back

def sub_eq(ptr: Bool, +ts: Tree.Tree<U32>, +max: U32, +w: U32, +e: U32) -> {Bits.decode.sub(ptr, False{}, max, w, e, Tree.reify(U32, ts)) == (Tree.reify(U32, ts), ent.sub(ptr, ts, max, w, e)) : Array<U32> & U32}:
  match ptr:
    case False{}:
      {==}
    case True{}:
      +j = (U32.shrn(e, 5n) + U32.shrn(Bits.field(False{}, max, w), 9n) : U32)
      Equal.sym(Array<U32> & U32, (Tree.reify(U32, ts), Tree.read(U32, ts, j)), Array.get(U32, Tree.reify(U32, ts), j), Tree.tree_get(U32, ts, j))

def hsub_eq(ptr: Bool, +ts: Tree.Tree<U32>, +max: U32, +w: U32, +e: U32) -> {Z.hk.sub(ptr, Bits.mask(max), w, e, Tree.reify(U32, ts)) == (Tree.reify(U32, ts), ent.sub(ptr, ts, max, w, e)) : Array<U32> & U32}:
  match ptr:
    case False{}:
      {==}
    case True{}:
      +j = (U32.shrn(e, 5n) + U32.shrn((w .&. Bits.mask(max) : U32), 9n) : U32)
      Equal.sym(Array<U32> & U32, (Tree.reify(U32, ts), Tree.read(U32, ts, j)), Array.get(U32, Tree.reify(U32, ts), j), Tree.tree_get(U32, ts, j))

def one_eq(+max: U32, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +short: Bool, +s: U32, +l: U32, +w: U32) -> {Z.hk.one(hf(max, tt, ts), short, s, l, Bits.mask(U32.min(max, 9)), Bits.mask(max), w) == (hf(max, tt, ts), one_b(tt, ts, max, short, s, l, w)) : Bits.Huff & Bool}:
  +e = root.e(tt, max, w)
  -rhs : Bits.Huff & Bool = (hf(max, tt, ts), one_b(tt, ts, max, short, s, l, w))
  %Tree.tree_get(U32, tt, (w .&. Bits.mask(U32.min(max, 9)) : U32)) : {Z.hk.root(short, s, l, max, Bits.mask(max), w, Tree.reify(U32, ts), _) == rhs : Bits.Huff & Bool}
  %Equal.sym(Array<U32> & U32, Z.hk.sub(ptr(e), Bits.mask(max), w, e, Tree.reify(U32, ts)), (Tree.reify(U32, ts), ent.sub(ptr(e), ts, max, w, e)), hsub_eq(ptr(e), ts, max, w, e)) : {Z.hk.got(short, s, l, Tree.reify(U32, tt), max, ptr(e), _) == rhs : Bits.Huff & Bool}
  {==}

def all_eq(k: Nat, +ok: Bool, +max: U32, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +short: Bool, +s: U32, +l: U32, +c: U32, +i: U32) -> {Z.hk.all(k, (hf(max, tt, ts), ok), short, s, l, Bits.mask(U32.min(max, 9)), Bits.mask(max), c, i) == (hf(max, tt, ts), all_b(k, ok, tt, ts, max, short, s, l, c, i)) : Bits.Huff & Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +w = wk(c, l, i)
      %Equal.sym(Bits.Huff & Bool, Z.hk.one(hf(max, tt, ts), short, s, l, Bits.mask(U32.min(max, 9)), Bits.mask(max), w), (hf(max, tt, ts), one_b(tt, ts, max, short, s, l, w)), one_eq(max, tt, ts, short, s, l, w)) : {Z.hk.all(p, Z.hk.and(ok, _), short, s, l, Bits.mask(U32.min(max, 9)), Bits.mask(max), c, (i + 1 : U32)) == (hf(max, tt, ts), all_b(1n+p, ok, tt, ts, max, short, s, l, c, i)) : Bits.Huff & Bool}
      all_eq(p, Bool.and(ok, one_b(tt, ts, max, short, s, l, w)), max, tt, ts, short, s, l, c, (i + 1 : U32))

def sym_eq(z: Bool, +max: U32, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +s: U32, +l: U32, +c: U32) -> {Z.hk.sym(z, hf(max, tt, ts), s, l, c) == (hf(max, tt, ts), sym_b(z, tt, ts, max, s, l, c)) : Bits.Huff & Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      all_eq(count(max, l), U32.is_le(l, max), max, tt, ts, short(max, l), s, l, (c .&. Bits.mask(l) : U32), 0)

def tab_eq(k: Nat, +ok: Bool, +max: U32, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +ta: Tree.Tree<U32>, +s: U32) -> {Z.hk.tab(k, (hf(max, tt, ts), ok), (Tree.reify(U32, ta), Tree.read(U32, ta, s)), s) == (hf(max, tt, ts), Tree.reify(U32, ta), tab_b(k, ok, tt, ts, max, ta, s)) : Bits.Huff & Array<U32> & Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +v = Tree.read(U32, ta, s)
      +j = (s + 1 : U32)
      +b = sym_b(U32.is_eq(code_l(v), 0), tt, ts, max, s, code_l(v), code_c(v))
      -rhs : Bits.Huff & Array<U32> & Bool = (hf(max, tt, ts), Tree.reify(U32, ta), tab_b(1n+p, ok, tt, ts, max, ta, s))
      %Equal.sym(Bits.Huff & Bool, Z.hk.sym(U32.is_eq(code_l(v), 0), hf(max, tt, ts), s, code_l(v), code_c(v)), (hf(max, tt, ts), b), sym_eq(U32.is_eq(code_l(v), 0), max, tt, ts, s, code_l(v), code_c(v))) : {Z.hk.tab(p, Z.hk.and(ok, _), Array.get(U32, Tree.reify(U32, ta), j), j) == rhs : Bits.Huff & Array<U32> & Bool}
      %Tree.tree_get(U32, ta, j) : {Z.hk.tab(p, (hf(max, tt, ts), Bool.and(ok, b)), _, j) == rhs : Bits.Huff & Array<U32> & Bool}
      tab_eq(p, Bool.and(ok, b), max, tt, ts, ta, j)

# ---- a passing check: the table, and the facts it gives

def false_true(e: {False{} == True{} : Bool}) -> Empty:
  MNat.internal_false_ne_true(e)

def Table(-m: Maybe<&1, Bits.Huff>, +ta: Tree.Tree<U32>, +count: Nat) -> Type:
  &max: U32 -> &tt: Tree.Tree<U32> -> &ts: Tree.Tree<U32> -> {m == Some{hf(max, tt, ts)} : Maybe<&1, Bits.Huff>} & {tab_b(count, U32.is_le(max, 16), tt, ts, max, ta, 0) == True{} : Bool}

def done_eq(+max: U32, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +ta: Tree.Tree<U32>, +count: Nat) -> {Pair.snd(Array<U32>, Bool, Z.hk.done(Z.hk.tab(count, (hf(max, tt, ts), U32.is_le(max, 16)), (Tree.reify(U32, ta), Tree.read(U32, ta, 0)), 0))) == tab_b(count, U32.is_le(max, 16), tt, ts, max, ta, 0) : Bool}:
  %Equal.sym(Bits.Huff & Array<U32> & Bool, Z.hk.tab(count, (hf(max, tt, ts), U32.is_le(max, 16)), (Tree.reify(U32, ta), Tree.read(U32, ta, 0)), 0), (hf(max, tt, ts), Tree.reify(U32, ta), tab_b(count, U32.is_le(max, 16), tt, ts, max, ta, 0)), tab_eq(count, U32.is_le(max, 16), max, tt, ts, ta, 0)) : {Pair.snd(Array<U32>, Bool, Z.hk.done(_)) == tab_b(count, U32.is_le(max, 16), tt, ts, max, ta, 0) : Bool}
  {==}

def table_snap(+max: U32, -t: Array<U32>, -sub: Array<U32>, +ta: Tree.Tree<U32>, +count: Nat, +e: {Pair.snd(Array<U32>, Bool, Z.hk.check(False{}, max, t, sub, Tree.reify(U32, ta), count)) == True{} : Bool}, st: Tree.Snapshot(U32, t), ss: Tree.Snapshot(U32, sub)) -> Table(Some{Bits.Huff{False{}, max, t, sub}}, ta, count):
  match st ss:
    case Tuple{+tt, Tuple{+et, ut}} Tuple{+ts, Tuple{+es, us}}:
      +eqm : {Some{Bits.Huff{False{}, max, t, sub}} == Some{hf(max, tt, ts)} : Maybe<&1, Bits.Huff>} = (
        %Equal.sym(Array<U32>, Tree.reify(U32, tt), t, et) : {Some{Bits.Huff{False{}, max, t, sub}} == Some{Bits.Huff{False{}, max, _, Tree.reify(U32, ts)}} : Maybe<&1, Bits.Huff>}
        %Equal.sym(Array<U32>, Tree.reify(U32, ts), sub, es) : {Some{Bits.Huff{False{}, max, t, sub}} == Some{Bits.Huff{False{}, max, t, _}} : Maybe<&1, Bits.Huff>}
        {==})
      +fact : {tab_b(count, U32.is_le(max, 16), tt, ts, max, ta, 0) == True{} : Bool} = (
        %done_eq(max, tt, ts, ta, count) : {_ == True{} : Bool}
        %Equal.sym(Array<U32> & U32, (Tree.reify(U32, ta), Tree.read(U32, ta, 0)), Array.get(U32, Tree.reify(U32, ta), 0), Tree.tree_get(U32, ta, 0)) : {Pair.snd(Array<U32>, Bool, Z.hk.done(Z.hk.tab(count, (hf(max, tt, ts), U32.is_le(max, 16)), _, 0))) == True{} : Bool}
        %Equal.sym(Array<U32>, Tree.reify(U32, tt), t, et) : {Pair.snd(Array<U32>, Bool, Z.hk.done(Z.hk.tab(count, (Bits.Huff{False{}, max, _, Tree.reify(U32, ts)}, U32.is_le(max, 16)), Array.get(U32, Tree.reify(U32, ta), 0), 0))) == True{} : Bool}
        %Equal.sym(Array<U32>, Tree.reify(U32, ts), sub, es) : {Pair.snd(Array<U32>, Bool, Z.hk.done(Z.hk.tab(count, (Bits.Huff{False{}, max, t, _}, U32.is_le(max, 16)), Array.get(U32, Tree.reify(U32, ta), 0), 0))) == True{} : Bool}
        e)
      (max, tt, ts, eqm, fact)

def table_huff(msb: Bool, +max: U32, t: Array<U32>, sub: Array<U32>, +ta: Tree.Tree<U32>, +count: Nat, +e: {Pair.snd(Array<U32>, Bool, Z.hk.check(msb, max, t, sub, Tree.reify(U32, ta), count)) == True{} : Bool}) -> Table(Some{Bits.Huff{msb, max, t, sub}}, ta, count):
  match msb:
    case True{}:
      Empty.absurd(Table(Some{Bits.Huff{True{}, max, t, sub}}, ta, count), false_true(e))
    case False{}:
      table_snap(max, t, sub, ta, count, e, Tree.snapshot(U32, t), Tree.snapshot(U32, sub))

# hk.table passed: m is some LSB-first table, and the model check holds.
def table_sound(m: Maybe<&1, Bits.Huff>, +ta: Tree.Tree<U32>, +count: Nat, +e: {Pair.snd(Array<U32>, Bool, Z.hk.table(m, Tree.reify(U32, ta), count)) == True{} : Bool}) -> Table(m, ta, count):
  match m:
    case None{}:
      Empty.absurd(Table(None{}, ta, count), false_true(e))
    case Some{h}:
      match h:
        case Bits.Huff{msb, +max, t, sub}:
          table_huff(msb, max, t, sub, ta, count, e)

def all_ok(k: Nat, +ok: Bool, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +short: Bool, +s: U32, +l: U32, +c: U32, +i: U32, e: {all_b(k, ok, tt, ts, max, short, s, l, c, i) == True{} : Bool}) -> {ok == True{} : Bool}:
  match k:
    case 0n:
      e
    case 1n+p:
      +b = one_b(tt, ts, max, short, s, l, wk(c, l, i))
      BM.and_left(ok, b, all_ok(p, Bool.and(ok, b), tt, ts, max, short, s, l, c, (i + 1 : U32), e))

def u32_eq(+i: U32, +j: U32, e: {Nat.is_eq(U32.to_nat(i), U32.to_nat(j)) == True{} : Bool}) -> {i == j : U32}:
  Lemmas.u32_to_nat_inj(i, j, MNat.eq_of_is_eq(U32.to_nat(i), U32.to_nat(j), e))

def lt_of_le_ne(+a: Nat, +b: Nat, h: MNat.le(a, b), e: {Nat.is_eq(a, b) == False{} : Bool}) -> MNat.lt(a, b):
  %Equal.sym(Bool, Nat.is_lt(a, b), Bool.and(Nat.is_le(a, b), Bool.not(Nat.is_eq(a, b))), MNat.lt_iff_le_and_ne(a, b)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Nat.is_le(a, b), True{}, h) : {Bool.and(_, Bool.not(Nat.is_eq(a, b))) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_eq(a, b), False{}, e) : {Bool.and(True{}, Bool.not(_)) == True{} : Bool}
  {==}

def succ_u32(+i: U32, +j: U32, h: MNat.lt(U32.to_nat(i), U32.to_nat(j))) -> {U32.to_nat((i + 1 : U32)) == 1n+U32.to_nat(i) : Nat}:
  Cap.successor_nat(i, MNat.lt_of_le_of_lt(1n+U32.to_nat(i), U32.to_nat(j), Lemmas.pow2(32n), TB.lt_le_succ(U32.to_nat(i), U32.to_nat(j), h), Lemmas.u32_to_nat_lt(j)))

def none_below(+a: Nat, +b: Nat, hlo: MNat.le(a, b), hhi: MNat.lt(b, Nat.add(a, 0n))) -> Empty:
  MNat.lt_irrefl(b)(MNat.lt_of_lt_of_le(b, Nat.add(a, 0n), b, hhi, (%Equal.sym(Nat, Nat.add(a, 0n), a, MNat.add_zero(a)) : MNat.le(_, b); hlo)))

def all_at.go(k: Nat, eq: Bool, +ok: Bool, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +short: Bool, +s: U32, +l: U32, +c: U32, +i: U32, +j: U32, +ee: {Nat.is_eq(U32.to_nat(i), U32.to_nat(j)) == eq : Bool}, +hlo: MNat.le(U32.to_nat(i), U32.to_nat(j)), +hhi: MNat.lt(U32.to_nat(j), Nat.add(U32.to_nat(i), k)), e: {all_b(k, ok, tt, ts, max, short, s, l, c, i) == True{} : Bool}) -> {one_b(tt, ts, max, short, s, l, wk(c, l, j)) == True{} : Bool}:
  match k eq:
    case 0n _:
      Empty.absurd({one_b(tt, ts, max, short, s, l, wk(c, l, j)) == True{} : Bool}, none_below(U32.to_nat(i), U32.to_nat(j), hlo, hhi))
    case 1n+p True{}:
      +b = one_b(tt, ts, max, short, s, l, wk(c, l, i))
      +ok2 = all_ok(p, Bool.and(ok, b), tt, ts, max, short, s, l, c, (i + 1 : U32), e)
      %u32_eq(i, j, ee) : {one_b(tt, ts, max, short, s, l, wk(c, l, _)) == True{} : Bool}
      BM.and_right(ok, b, ok2)
    case 1n+p False{}:
      +b = one_b(tt, ts, max, short, s, l, wk(c, l, i))
      +i1 = (i + 1 : U32)
      +hlt : MNat.lt(U32.to_nat(i), U32.to_nat(j)) = lt_of_le_ne(U32.to_nat(i), U32.to_nat(j), hlo, ee)
      +e1 : {U32.to_nat(i1) == 1n+U32.to_nat(i) : Nat} = succ_u32(i, j, hlt)
      +hlo1 : MNat.le(U32.to_nat(i1), U32.to_nat(j)) = (%Equal.sym(Nat, U32.to_nat(i1), 1n+U32.to_nat(i), e1) : MNat.le(_, U32.to_nat(j)); TB.lt_le_succ(U32.to_nat(i), U32.to_nat(j), hlt))
      +hhi1 : MNat.lt(U32.to_nat(j), Nat.add(U32.to_nat(i1), p)) = (
        %Equal.sym(Nat, U32.to_nat(i1), 1n+U32.to_nat(i), e1) : MNat.lt(U32.to_nat(j), Nat.add(_, p))
        %MNat.add_succ(U32.to_nat(i), p) : MNat.lt(U32.to_nat(j), _)
        hhi)
      all_at.go(p, Nat.is_eq(U32.to_nat(i1), U32.to_nat(j)), Bool.and(ok, b), tt, ts, max, short, s, l, c, i1, j, {==}, hlo1, hhi1, e)

# Every window the loop visits passed.
def all_at(k: Nat, +ok: Bool, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +short: Bool, +s: U32, +l: U32, +c: U32, +i: U32, +j: U32, +hlo: MNat.le(U32.to_nat(i), U32.to_nat(j)), +hhi: MNat.lt(U32.to_nat(j), Nat.add(U32.to_nat(i), k)), e: {all_b(k, ok, tt, ts, max, short, s, l, c, i) == True{} : Bool}) -> {one_b(tt, ts, max, short, s, l, wk(c, l, j)) == True{} : Bool}:
  all_at.go(k, Nat.is_eq(U32.to_nat(i), U32.to_nat(j)), ok, tt, ts, max, short, s, l, c, i, j, {==}, hlo, hhi, e)

def tab_ok(k: Nat, +ok: Bool, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +ta: Tree.Tree<U32>, +s: U32, e: {tab_b(k, ok, tt, ts, max, ta, s) == True{} : Bool}) -> {ok == True{} : Bool}:
  match k:
    case 0n:
      e
    case 1n+p:
      +v = Tree.read(U32, ta, s)
      +b = sym_b(U32.is_eq(code_l(v), 0), tt, ts, max, s, code_l(v), code_c(v))
      BM.and_left(ok, b, tab_ok(p, Bool.and(ok, b), tt, ts, max, ta, (s + 1 : U32), e))

def sym_fact(+tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +ta: Tree.Tree<U32>, +s: U32) -> Bool:
  +v = Tree.read(U32, ta, s)
  sym_b(U32.is_eq(code_l(v), 0), tt, ts, max, s, code_l(v), code_c(v))

def tab_at.go(k: Nat, eq: Bool, +ok: Bool, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +ta: Tree.Tree<U32>, +i: U32, +j: U32, +ee: {Nat.is_eq(U32.to_nat(i), U32.to_nat(j)) == eq : Bool}, +hlo: MNat.le(U32.to_nat(i), U32.to_nat(j)), +hhi: MNat.lt(U32.to_nat(j), Nat.add(U32.to_nat(i), k)), e: {tab_b(k, ok, tt, ts, max, ta, i) == True{} : Bool}) -> {sym_fact(tt, ts, max, ta, j) == True{} : Bool}:
  match k eq:
    case 0n _:
      Empty.absurd({sym_fact(tt, ts, max, ta, j) == True{} : Bool}, none_below(U32.to_nat(i), U32.to_nat(j), hlo, hhi))
    case 1n+p True{}:
      +b = sym_fact(tt, ts, max, ta, i)
      +ok2 = tab_ok(p, Bool.and(ok, b), tt, ts, max, ta, (i + 1 : U32), e)
      %u32_eq(i, j, ee) : {sym_fact(tt, ts, max, ta, _) == True{} : Bool}
      BM.and_right(ok, b, ok2)
    case 1n+p False{}:
      +b = sym_fact(tt, ts, max, ta, i)
      +i1 = (i + 1 : U32)
      +hlt : MNat.lt(U32.to_nat(i), U32.to_nat(j)) = lt_of_le_ne(U32.to_nat(i), U32.to_nat(j), hlo, ee)
      +e1 : {U32.to_nat(i1) == 1n+U32.to_nat(i) : Nat} = succ_u32(i, j, hlt)
      +hlo1 : MNat.le(U32.to_nat(i1), U32.to_nat(j)) = (%Equal.sym(Nat, U32.to_nat(i1), 1n+U32.to_nat(i), e1) : MNat.le(_, U32.to_nat(j)); TB.lt_le_succ(U32.to_nat(i), U32.to_nat(j), hlt))
      +hhi1 : MNat.lt(U32.to_nat(j), Nat.add(U32.to_nat(i1), p)) = (
        %Equal.sym(Nat, U32.to_nat(i1), 1n+U32.to_nat(i), e1) : MNat.lt(U32.to_nat(j), Nat.add(_, p))
        %MNat.add_succ(U32.to_nat(i), p) : MNat.lt(U32.to_nat(j), _)
        hhi)
      tab_at.go(p, Nat.is_eq(U32.to_nat(i1), U32.to_nat(j)), Bool.and(ok, b), tt, ts, max, ta, i1, j, {==}, hlo1, hhi1, e)

# Each symbol the loop visits passed.
def tab_at(k: Nat, +ok: Bool, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +ta: Tree.Tree<U32>, +j: U32, +hhi: MNat.lt(U32.to_nat(j), k), e: {tab_b(k, ok, tt, ts, max, ta, 0) == True{} : Bool}) -> {sym_fact(tt, ts, max, ta, j) == True{} : Bool}:
  tab_at.go(k, Nat.is_eq(0n, U32.to_nat(j)), ok, tt, ts, max, ta, 0, j, {==}, MNat.zero_le(U32.to_nat(j)), hhi, e)

# ---- the bits a lookup reads

def tk_nil(b: Nat) -> {B.tk(b, Nil{}) == Nil{} : List<&2, Bool>}:
  match b:
    case 0n:
      {==}
    case 1n+p:
      {==}

def tk_split(a: Nat, +b: Nat, +xs: List<&2, Bool>) -> {B.tk(Nat.add(a, b), xs) == B.app(B.tk(a, xs), B.tk(b, B.dp(a, xs))) : List<&2, Bool>}:
  match a xs:
    case 0n _:
      {==}
    case 1n+p Nil{}:
      %Equal.sym(List<&2, Bool>, B.tk(b, Nil{}), Nil{}, tk_nil(b)) : {B.tk(Nat.add(1n+p, b), Nil{}) == _ : List<&2, Bool>}
      {==}
    case 1n+p Con{+h, +t}:
      %tk_split(p, b, t) : {Con{h, B.tk(Nat.add(p, b), t)} == Con{h, _} : List<&2, Bool>}
      {==}

# The window loop's k-th window, for the k a lookup of W reads: W's first r bits.
def kw(+w: U32, +l: U32, +r: U32) -> U32:
  U32.and(U32.shrn(w, U32.to_nat(l)), Bits.mask((r - l : U32)))

def wkb(+w: U32, +l: U32, +r: U32, +c: U32, +hw: {B.tk(U32.to_nat(l), B.ub(w)) == B.tk(U32.to_nat(l), B.ub(c)) : List<&2, Bool>}, +hlr: MNat.le(U32.to_nat(l), U32.to_nat(r)), +hr: MNat.le(U32.to_nat(r), 32n)) -> {B.ub(wk(U32.and(c, Bits.mask(l)), l, kw(w, l, r))) == B.pad(32n, B.tk(U32.to_nat(r), B.ub(w))) : List<&2, Bool>}:
  +ll = U32.to_nat(l)
  +rr = U32.to_nat(r)
  +ss = Nat.sub(rr, ll)
  +k = kw(w, l, r)
  +uw = B.ub(w)
  +x = B.tk(ll, uw)
  +d = B.dp(ll, uw)
  +y = B.tk(ss, d)
  +hl : MNat.le(ll, 32n) = MNat.le_trans(ll, rr, 32n, hlr, hr)
  +es : {U32.to_nat((r - l : U32)) == ss : Nat} = Lemmas.u32_sub_nat(r, l, hlr)
  +hsd : MNat.le(ss, B.len(d)) = (
    %Equal.sym(Nat, B.len(d), Nat.sub(B.len(uw), ll), B.len_dp(ll, uw)) : MNat.le(ss, _)
    %Equal.sym(Nat, B.len(uw), 32n, B.len_ub(w)) : MNat.le(ss, Nat.sub(_, ll))
    MNat.sub_le_sub_right(rr, 32n, hr, ll))
  +ek : {B.ub(k) == B.pad(32n, y) : List<&2, Bool>} = (
    %Equal.sym(List<&2, Bool>, B.ub(k), B.pad(32n, B.tk(U32.to_nat((r - l : U32)), B.ub(U32.shrn(w, ll)))), B.ub_mval((r - l : U32), U32.shrn(w, ll))) : {_ == B.pad(32n, y) : List<&2, Bool>}
    %Equal.sym(Nat, U32.to_nat((r - l : U32)), ss, es) : {B.pad(32n, B.tk(_, B.ub(U32.shrn(w, ll)))) == B.pad(32n, y) : List<&2, Bool>}
    %Equal.sym(List<&2, Bool>, B.ub(U32.shrn(w, ll)), B.app(d, B.zs(ll)), B.ub_shrn(w, ll, hl)) : {B.pad(32n, B.tk(ss, _)) == B.pad(32n, y) : List<&2, Bool>}
    %Equal.sym(List<&2, Bool>, B.tk(ss, B.app(d, B.zs(ll))), y, TB.tk_app_le(ss, d, B.zs(ll), hsd)) : {B.pad(32n, _) == B.pad(32n, y) : List<&2, Bool>}
    {==})
  +ehi : {B.ub(U32.shln(k, ll)) == B.pad(32n, B.app(B.zs(ll), y)) : List<&2, Bool>} = (
    %Equal.sym(List<&2, Bool>, B.ub(U32.shln(k, ll)), B.app(B.zs(ll), B.tk(Nat.sub(32n, ll), B.ub(k))), B.ub_shln(k, ll, hl)) : {_ == B.pad(32n, B.app(B.zs(ll), y)) : List<&2, Bool>}
    %Equal.sym(List<&2, Bool>, B.ub(k), B.pad(32n, y), ek) : {B.app(B.zs(ll), B.tk(Nat.sub(32n, ll), _)) == B.pad(32n, B.app(B.zs(ll), y)) : List<&2, Bool>}
    %Equal.sym(List<&2, Bool>, B.tk(Nat.sub(32n, ll), B.pad(32n, y)), B.pad(Nat.sub(32n, ll), y), B.tk_pad(Nat.sub(32n, ll), 32n, y, B.sub_le32(ll))) : {B.app(B.zs(ll), _) == B.pad(32n, B.app(B.zs(ll), y)) : List<&2, Bool>}
    %Equal.sym(List<&2, Bool>, B.app(B.zs(ll), B.pad(Nat.sub(32n, ll), y)), B.pad(Nat.add(B.len(B.zs(ll)), Nat.sub(32n, ll)), B.app(B.zs(ll), y)), B.app_pad(B.zs(ll), Nat.sub(32n, ll), y)) : {_ == B.pad(32n, B.app(B.zs(ll), y)) : List<&2, Bool>}
    %Equal.sym(Nat, B.len(B.zs(ll)), ll, B.len_zs(ll)) : {B.pad(Nat.add(_, Nat.sub(32n, ll)), B.app(B.zs(ll), y)) == B.pad(32n, B.app(B.zs(ll), y)) : List<&2, Bool>}
    %Equal.sym(Nat, Nat.add(ll, Nat.sub(32n, ll)), 32n, MNat.add_sub_of_le(ll, 32n, hl)) : {B.pad(_, B.app(B.zs(ll), y)) == B.pad(32n, B.app(B.zs(ll), y)) : List<&2, Bool>}
    {==})
  +elx : {B.len(x) == ll : Nat} = B.len_tk(ll, uw, (%Equal.sym(Nat, B.len(uw), 32n, B.len_ub(w)) : MNat.le(ll, _); hl))
  %Equal.sym(List<&2, Bool>, B.ub(wk(U32.and(c, Bits.mask(l)), l, k)), B.lor(B.ub(U32.and(c, Bits.mask(l))), B.ub(U32.shln(k, ll))), B.ub_or(U32.and(c, Bits.mask(l)), U32.shln(k, ll))) : {_ == B.pad(32n, B.tk(rr, uw)) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.ub(U32.and(c, Bits.mask(l))), B.pad(32n, B.tk(ll, B.ub(c))), B.ub_mval(l, c)) : {B.lor(_, B.ub(U32.shln(k, ll))) == B.pad(32n, B.tk(rr, uw)) : List<&2, Bool>}
  %hw : {B.lor(B.pad(32n, _), B.ub(U32.shln(k, ll))) == B.pad(32n, B.tk(rr, uw)) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.ub(U32.shln(k, ll)), B.pad(32n, B.app(B.zs(ll), y)), ehi) : {B.lor(B.pad(32n, x), _) == B.pad(32n, B.tk(rr, uw)) : List<&2, Bool>}
  %elx : {B.lor(B.pad(32n, x), B.pad(32n, B.app(B.zs(_), y))) == B.pad(32n, B.tk(rr, uw)) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.lor(B.pad(32n, x), B.pad(32n, B.app(B.zs(B.len(x)), y))), B.pad(32n, B.app(x, y)), B.lor_pad(32n, x, y)) : {_ == B.pad(32n, B.tk(rr, uw)) : List<&2, Bool>}
  %MNat.add_sub_of_le(ll, rr, hlr) : {B.pad(32n, B.app(x, y)) == B.pad(32n, B.tk(_, uw)) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.tk(Nat.add(ll, ss), uw), B.app(x, y), tk_split(ll, ss, uw)) : {B.pad(32n, B.app(x, y)) == B.pad(32n, _) : List<&2, Bool>}
  {==}

# A lookup of q <= r bits sees the same as for the window loop's k-th window.
def field_same(+w: U32, +l: U32, +r: U32, +q: U32, +c: U32, +hw: {B.tk(U32.to_nat(l), B.ub(w)) == B.tk(U32.to_nat(l), B.ub(c)) : List<&2, Bool>}, +hlr: MNat.le(U32.to_nat(l), U32.to_nat(r)), +hr: MNat.le(U32.to_nat(r), 32n), +hq: MNat.le(U32.to_nat(q), U32.to_nat(r))) -> {Bits.field(False{}, q, w) == Bits.field(False{}, q, wk(U32.and(c, Bits.mask(l)), l, kw(w, l, r))) : U32}:
  +wv = wk(U32.and(c, Bits.mask(l)), l, kw(w, l, r))
  +qq = U32.to_nat(q)
  +rr = U32.to_nat(r)
  +uw = B.ub(w)
  +hq32 : MNat.le(qq, 32n) = MNat.le_trans(qq, rr, 32n, hq, hr)
  +h32 : MNat.le(qq, B.len(uw)) = (%Equal.sym(Nat, B.len(uw), 32n, B.len_ub(w)) : MNat.le(qq, _); hq32)
  B.ub_inj(U32.and(w, Bits.mask(q)), U32.and(wv, Bits.mask(q)), (
    %Equal.sym(List<&2, Bool>, B.ub(U32.and(w, Bits.mask(q))), B.pad(32n, B.tk(qq, uw)), B.ub_mval(q, w)) : {_ == B.ub(U32.and(wv, Bits.mask(q))) : List<&2, Bool>}
    %Equal.sym(List<&2, Bool>, B.ub(U32.and(wv, Bits.mask(q))), B.pad(32n, B.tk(qq, B.ub(wv))), B.ub_mval(q, wv)) : {B.pad(32n, B.tk(qq, uw)) == _ : List<&2, Bool>}
    %Equal.sym(List<&2, Bool>, B.ub(wv), B.pad(32n, B.tk(rr, uw)), wkb(w, l, r, c, hw, hlr, hr)) : {B.pad(32n, B.tk(qq, uw)) == B.pad(32n, B.tk(qq, _)) : List<&2, Bool>}
    %Equal.sym(List<&2, Bool>, B.tk(qq, B.pad(32n, B.tk(rr, uw))), B.pad(qq, B.tk(rr, uw)), B.tk_pad(qq, 32n, B.tk(rr, uw), hq32)) : {B.pad(32n, B.tk(qq, uw)) == B.pad(32n, _) : List<&2, Bool>}
    %Equal.sym(List<&2, Bool>, B.pad(qq, B.tk(rr, uw)), B.pad(qq, uw), B.pad_tk(qq, rr, uw, hq)) : {B.pad(32n, B.tk(qq, uw)) == B.pad(32n, _) : List<&2, Bool>}
    %Equal.sym(List<&2, Bool>, B.pad(qq, uw), B.tk(qq, uw), B.pad_eq_tk(qq, uw, h32)) : {B.pad(32n, B.tk(qq, uw)) == B.pad(32n, _) : List<&2, Bool>}
    {==}))

# ---- a code that passed decodes, whatever bits follow it

def min_pick(+a: U32, +b: U32) -> {U32.min(a, b) == Bool.pick(U32, U32.is_lt(a, b), a, b) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      {==}

def min_le.go(c: Bool, +a: U32, +b: U32, +ec: {U32.is_lt(a, b) == c : Bool}) -> MNat.le(U32.to_nat(Bool.pick(U32, c, a, b)), U32.to_nat(a)) & MNat.le(U32.to_nat(Bool.pick(U32, c, a, b)), U32.to_nat(b)):
  match c:
    case True{}:
      (MNat.le_refl(U32.to_nat(a)), MNat.le_of_lt(U32.to_nat(a), U32.to_nat(b), (%Lemmas.u32_is_lt_nat(a, b) : {_ == True{} : Bool}; ec)))
    case False{}:
      (MNat.le_of_not_lt(U32.to_nat(a), U32.to_nat(b), (%Lemmas.u32_is_lt_nat(a, b) : {_ == False{} : Bool}; ec)), MNat.le_refl(U32.to_nat(b)))

def min_le(+a: U32, +b: U32) -> MNat.le(U32.to_nat(U32.min(a, b)), U32.to_nat(a)) & MNat.le(U32.to_nat(U32.min(a, b)), U32.to_nat(b)):
  %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), min_pick(a, b)) : MNat.le(U32.to_nat(_), U32.to_nat(a)) & MNat.le(U32.to_nat(_), U32.to_nat(b))
  min_le.go(U32.is_lt(a, b), a, b, {==})

def u32_le(+a: U32, +b: U32, e: {U32.is_le(a, b) == True{} : Bool}) -> MNat.le(U32.to_nat(a), U32.to_nat(b)):
  %Lemmas.u32_is_le_nat(a, b) : {_ == True{} : Bool}
  e

def ent_sub_eq(p: Bool, +ts: Tree.Tree<U32>, +max: U32, +w1: U32, +w2: U32, +e: U32, +h: {Bits.field(False{}, max, w1) == Bits.field(False{}, max, w2) : U32}) -> {ent.sub(p, ts, max, w1, e) == ent.sub(p, ts, max, w2, e) : U32}:
  match p:
    case False{}:
      {==}
    case True{}:
      %h : {Tree.read(U32, ts, (U32.shrn(e, 5n) + U32.shrn(Bits.field(False{}, max, w1), 9n) : U32)) == Tree.read(U32, ts, (U32.shrn(e, 5n) + U32.shrn(_, 9n) : U32)) : U32}
      {==}

def not_and_true(+b: Bool, e: {Bool.not(Bool.and(True{}, b)) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, false_true(e))

# The entry a decode finds for w, when w starts with symbol s's code.
def Ent(+tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +w: U32, +s: U32, +l: U32) -> Data:
  +Sigma<{U32.and(ent(tt, ts, max, w), 31) == l : U32}, _ => {U32.shrn(ent(tt, ts, max, w), 5n) == s : U32}>

def ent_of(+tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +w: U32, +x: U32, +s: U32, +l: U32, +ex: {ent(tt, ts, max, w) == x : U32}, +e2: {U32.is_eq(U32.and(x, 31), l) == True{} : Bool}, +e3: {U32.is_eq(U32.shrn(x, 5n), s) == True{} : Bool}) -> Ent(tt, ts, max, w, s, l):
  (%Equal.sym(U32, ent(tt, ts, max, w), x, ex) : {U32.and(_, 31) == l : U32}; Lane.is_eq_true(U32.and(x, 31), l, e2), %Equal.sym(U32, ent(tt, ts, max, w), x, ex) : {U32.shrn(_, 5n) == s : U32}; Lane.is_eq_true(U32.shrn(x, 5n), s, e3))

def lt32_of_le16(+x: Nat, +y: Nat, h: MNat.le(x, y), hy: MNat.le(y, 16n)) -> MNat.lt(x, 32n):
  MNat.lt_of_le_of_lt(x, 16n, 32n, MNat.le_trans(x, y, 16n, h, hy), {==})

def sub_le_self(+a: U32, +b: U32, +h: MNat.le(U32.to_nat(b), U32.to_nat(a))) -> MNat.le(U32.to_nat((a - b : U32)), U32.to_nat(a)):
  %Equal.sym(Nat, U32.to_nat((a - b : U32)), Nat.sub(U32.to_nat(a), U32.to_nat(b)), Lemmas.u32_sub_nat(a, b, h)) : MNat.le(_, U32.to_nat(a))
  MNat.sub_le(U32.to_nat(a), U32.to_nat(b))

# The loop's count is 2^span.
def count_pow(+max: U32, +l: U32, +r: U32, +esp: {span(max, l) == (r - l : U32) : U32}, +hlr: MNat.le(U32.to_nat(l), U32.to_nat(r)), +hr: MNat.le(U32.to_nat(r), 16n)) -> {count(max, l) == Lemmas.pow2(U32.to_nat((r - l : U32))) : Nat}:
  %Equal.sym(U32, span(max, l), (r - l : U32), esp) : {U32.to_nat(U32.shln(1, U32.to_nat(_))) == Lemmas.pow2(U32.to_nat((r - l : U32))) : Nat}
  Field.shln_one_nat(U32.to_nat((r - l : U32)), lt32_of_le16(U32.to_nat((r - l : U32)), U32.to_nat(r), sub_le_self(r, l, hlr), hr))

def k_below(+max: U32, +l: U32, +r: U32, +w: U32, +esp: {span(max, l) == (r - l : U32) : U32}, +hlr: MNat.le(U32.to_nat(l), U32.to_nat(r)), +hr: MNat.le(U32.to_nat(r), 16n)) -> MNat.lt(U32.to_nat(kw(w, l, r)), Nat.add(U32.to_nat(0), count(max, l))):
  %Equal.sym(Nat, count(max, l), Lemmas.pow2(U32.to_nat((r - l : U32))), count_pow(max, l, r, esp, hlr, hr)) : MNat.lt(U32.to_nat(kw(w, l, r)), _)
  Field.mask_lt(U32.shrn(w, U32.to_nat(l)), (r - l : U32))

def sym_ok.short(+tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +s: U32, +l: U32, +c: U32, +w: U32, +esh: {short(max, l) == True{} : Bool}, e: {sym_b(False{}, tt, ts, max, s, l, c) == True{} : Bool}, +hw: {B.tk(U32.to_nat(l), B.ub(w)) == B.tk(U32.to_nat(l), B.ub(c)) : List<&2, Bool>}) -> Ent(tt, ts, max, w, s, l):
  +r = U32.min(max, 9)
  +cm = U32.and(c, Bits.mask(l))
  +k = kw(w, l, r)
  +wq = wk(cm, l, k)
  +rq = root.e(tt, max, wq)
  +x = ent(tt, ts, max, wq)
  +hlr : MNat.le(U32.to_nat(l), U32.to_nat(r)) = u32_le(l, r, esh)
  +hr9 : MNat.le(U32.to_nat(r), 9n) = Pair.snd(MNat.le(U32.to_nat(r), U32.to_nat(max)), MNat.le(U32.to_nat(r), 9n), min_le(max, 9))
  +hr16 : MNat.le(U32.to_nat(r), 16n) = MNat.le_trans(U32.to_nat(r), 9n, 16n, hr9, {==})
  +hr : MNat.le(U32.to_nat(r), 32n) = MNat.le_trans(U32.to_nat(r), 9n, 32n, hr9, {==})
  +esp : {span(max, l) == (r - l : U32) : U32} = (
    %Equal.sym(Bool, short(max, l), True{}, esh) : {Bool.pick(U32, _, (r - l : U32), (max - l : U32)) == (r - l : U32) : U32}
    {==})
  +e1 : {all_b(count(max, l), U32.is_le(l, max), tt, ts, max, True{}, s, l, cm, 0) == True{} : Bool} = (%esh : {all_b(count(max, l), U32.is_le(l, max), tt, ts, max, _, s, l, cm, 0) == True{} : Bool}; e)
  +one : {one_b(tt, ts, max, True{}, s, l, wq) == True{} : Bool} = all_at(count(max, l), U32.is_le(l, max), tt, ts, max, True{}, s, l, cm, 0, k, MNat.zero_le(U32.to_nat(k)), k_below(max, l, r, w, esp, hlr, hr16), e1)
  +pa : {Bool.not(Bool.and(True{}, ptr(rq))) == True{} : Bool} = BM.and_left(Bool.not(Bool.and(True{}, ptr(rq))), Bool.and(U32.is_eq(U32.and(x, 31), l), U32.is_eq(U32.shrn(x, 5n), s)), one)
  +pbc : {Bool.and(U32.is_eq(U32.and(x, 31), l), U32.is_eq(U32.shrn(x, 5n), s)) == True{} : Bool} = BM.and_right(Bool.not(Bool.and(True{}, ptr(rq))), Bool.and(U32.is_eq(U32.and(x, 31), l), U32.is_eq(U32.shrn(x, 5n), s)), one)
  +np : {ptr(rq) == False{} : Bool} = not_and_true(ptr(rq), pa)
  +fr : {Bits.field(False{}, r, w) == Bits.field(False{}, r, wq) : U32} = field_same(w, l, r, r, c, hw, hlr, hr, MNat.le_refl(U32.to_nat(r)))
  +ex : {ent(tt, ts, max, w) == x : U32} = (
    %Equal.sym(U32, Bits.field(False{}, r, w), Bits.field(False{}, r, wq), fr) : {ent.sub(ptr(Tree.read(U32, tt, _)), ts, max, w, Tree.read(U32, tt, _)) == x : U32}
    %Equal.sym(Bool, ptr(rq), False{}, np) : {ent.sub(_, ts, max, w, rq) == ent.sub(_, ts, max, wq, rq) : U32}
    {==})
  ent_of(tt, ts, max, w, x, s, l, ex, BM.and_left(U32.is_eq(U32.and(x, 31), l), U32.is_eq(U32.shrn(x, 5n), s), pbc), BM.and_right(U32.is_eq(U32.and(x, 31), l), U32.is_eq(U32.shrn(x, 5n), s), pbc))

def sym_ok.long(+tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +s: U32, +l: U32, +c: U32, +w: U32, +esh: {short(max, l) == False{} : Bool}, e: {sym_b(False{}, tt, ts, max, s, l, c) == True{} : Bool}, +hw: {B.tk(U32.to_nat(l), B.ub(w)) == B.tk(U32.to_nat(l), B.ub(c)) : List<&2, Bool>}, +hm: MNat.le(U32.to_nat(max), 16n)) -> Ent(tt, ts, max, w, s, l):
  +r = max
  +q = U32.min(max, 9)
  +cm = U32.and(c, Bits.mask(l))
  +k = kw(w, l, r)
  +wq = wk(cm, l, k)
  +rq = root.e(tt, max, wq)
  +x = ent(tt, ts, max, wq)
  +e1 : {all_b(count(max, l), U32.is_le(l, max), tt, ts, max, False{}, s, l, cm, 0) == True{} : Bool} = (%esh : {all_b(count(max, l), U32.is_le(l, max), tt, ts, max, _, s, l, cm, 0) == True{} : Bool}; e)
  +hlr : MNat.le(U32.to_nat(l), U32.to_nat(r)) = u32_le(l, max, all_ok(count(max, l), U32.is_le(l, max), tt, ts, max, False{}, s, l, cm, 0, e1))
  +hr : MNat.le(U32.to_nat(r), 32n) = MNat.le_trans(U32.to_nat(r), 16n, 32n, hm, {==})
  +esp : {span(max, l) == (r - l : U32) : U32} = (
    %Equal.sym(Bool, short(max, l), False{}, esh) : {Bool.pick(U32, _, (q - l : U32), (max - l : U32)) == (r - l : U32) : U32}
    {==})
  +one : {one_b(tt, ts, max, False{}, s, l, wq) == True{} : Bool} = all_at(count(max, l), U32.is_le(l, max), tt, ts, max, False{}, s, l, cm, 0, k, MNat.zero_le(U32.to_nat(k)), k_below(max, l, r, w, esp, hlr, hm), e1)
  +pbc : {Bool.and(U32.is_eq(U32.and(x, 31), l), U32.is_eq(U32.shrn(x, 5n), s)) == True{} : Bool} = BM.and_right(Bool.not(Bool.and(False{}, ptr(rq))), Bool.and(U32.is_eq(U32.and(x, 31), l), U32.is_eq(U32.shrn(x, 5n), s)), one)
  +hq : MNat.le(U32.to_nat(q), U32.to_nat(r)) = Pair.fst(MNat.le(U32.to_nat(q), U32.to_nat(max)), MNat.le(U32.to_nat(q), 9n), min_le(max, 9))
  +fq : {Bits.field(False{}, q, w) == Bits.field(False{}, q, wq) : U32} = field_same(w, l, r, q, c, hw, hlr, hr, hq)
  +fm : {Bits.field(False{}, max, w) == Bits.field(False{}, max, wq) : U32} = field_same(w, l, r, r, c, hw, hlr, hr, MNat.le_refl(U32.to_nat(r)))
  +ex : {ent(tt, ts, max, w) == x : U32} = (
    %Equal.sym(U32, Bits.field(False{}, q, w), Bits.field(False{}, q, wq), fq) : {ent.sub(ptr(Tree.read(U32, tt, _)), ts, max, w, Tree.read(U32, tt, _)) == x : U32}
    ent_sub_eq(ptr(rq), ts, max, w, wq, rq, fm))
  ent_of(tt, ts, max, w, x, s, l, ex, BM.and_left(U32.is_eq(U32.and(x, 31), l), U32.is_eq(U32.shrn(x, 5n), s), pbc), BM.and_right(U32.is_eq(U32.and(x, 31), l), U32.is_eq(U32.shrn(x, 5n), s), pbc))

def sym_ok.go(sh: Bool, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +s: U32, +l: U32, +c: U32, +w: U32, +esh: {short(max, l) == sh : Bool}, e: {sym_b(False{}, tt, ts, max, s, l, c) == True{} : Bool}, +hw: {B.tk(U32.to_nat(l), B.ub(w)) == B.tk(U32.to_nat(l), B.ub(c)) : List<&2, Bool>}, +hm: MNat.le(U32.to_nat(max), 16n)) -> Ent(tt, ts, max, w, s, l):
  match sh:
    case True{}:
      sym_ok.short(tt, ts, max, s, l, c, w, esh, e, hw)
    case False{}:
      sym_ok.long(tt, ts, max, s, l, c, w, esh, e, hw, hm)

# A symbol whose code passed: any window that starts with the code finds the symbol and the code's length.
def sym_ok(+tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +max: U32, +s: U32, +l: U32, +c: U32, +w: U32, e: {sym_b(False{}, tt, ts, max, s, l, c) == True{} : Bool}, +hw: {B.tk(U32.to_nat(l), B.ub(w)) == B.tk(U32.to_nat(l), B.ub(c)) : List<&2, Bool>}, +hm: MNat.le(U32.to_nat(max), 16n)) -> Ent(tt, ts, max, w, s, l):
  sym_ok.go(short(max, l), tt, ts, max, s, l, c, w, {==}, e, hw, hm)

# ---- Bits.Huff.decode on a passing table

def hit_eq(+max: U32, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +x: U32, +s: U32, +l: U32, +e31: {U32.and(x, 31) == l : U32}, +e5: {U32.shrn(x, 5n) == s : U32}, +hnz: {U32.is_ne(l, 0) == True{} : Bool}, +hle: MNat.le(U32.to_nat(l), Nat.sub(total, p))) -> {Bits.decode.hit(False{}, max, total, Nat.sub(total, p), Nat.sub(total, p), last, Tree.reify(U32, tb), Tree.reify(U32, ts), (Tree.reify(U32, tt), x)) == (hf(max, tt, ts), R.rd(tb, total, Nat.add(p, U32.to_nat(l)), Some{False{}}), Some{s}) : Bits.Huff & Bits.Reader & Maybe<&2, U32>}:
  +a = U32.and(x, 31)
  +left = Nat.sub(total, p)
  -lhs : Bits.Huff & Bits.Reader & Maybe<&2, U32> = Bits.decode.hit(False{}, max, total, left, left, last, Tree.reify(U32, tb), Tree.reify(U32, ts), (Tree.reify(U32, tt), x))
  +hnz2 : {U32.is_ne(a, 0) == True{} : Bool} = (%Equal.sym(U32, a, l, e31) : {U32.is_ne(_, 0) == True{} : Bool}; hnz)
  +hle2 : MNat.le(U32.to_nat(a), left) = (%Equal.sym(U32, a, l, e31) : MNat.le(U32.to_nat(_), left); hle)
  %e31 : {lhs == (hf(max, tt, ts), R.rd(tb, total, Nat.add(p, U32.to_nat(_)), Some{False{}}), Some{s}) : Bits.Huff & Bits.Reader & Maybe<&2, U32>}
  %e5 : {lhs == (hf(max, tt, ts), R.rd(tb, total, Nat.add(p, U32.to_nat(a)), Some{False{}}), Some{_}) : Bits.Huff & Bits.Reader & Maybe<&2, U32>}
  %Equal.sym(Bool, Bool.and(U32.is_ne(a, 0), Nat.is_le(U32.to_nat(a), left)), True{}, BM.and_true(U32.is_ne(a, 0), Nat.is_le(U32.to_nat(a), left), hnz2, hle2)) : {(Bits.Huff{False{}, max, Tree.reify(U32, tt), Tree.reify(U32, ts)}, Bits.Reader{Tree.reify(U32, tb), total, Bool.pick(Nat, _, Nat.sub(left, U32.to_nat(a)), left), Bool.pick(Maybe<&2, Bool>, _, Some{False{}}, last)}, Bool.pick(Maybe<&2, U32>, _, Some{U32.shrn(x, 5n)}, None{})) == (hf(max, tt, ts), R.rd(tb, total, Nat.add(p, U32.to_nat(a)), Some{False{}}), Some{U32.shrn(x, 5n)}) : Bits.Huff & Bits.Reader & Maybe<&2, U32>}
  %MNat.sub_sub(total, p, U32.to_nat(a)) : {(hf(max, tt, ts), Bits.Reader{Tree.reify(U32, tb), total, Nat.sub(left, U32.to_nat(a)), Some{False{}}}, Some{U32.shrn(x, 5n)}) == (hf(max, tt, ts), Bits.Reader{Tree.reify(U32, tb), total, _, Some{False{}}}, Some{U32.shrn(x, 5n)}) : Bits.Huff & Bits.Reader & Maybe<&2, U32>}
  {==}

# Decoding at stream bit p, where the stream holds symbol s's passing code.
def dec_eq(+d: Nat, +max: U32, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +s: U32, +l: U32, hl: R.LsbLast(last), +e31: {U32.and(ent(tt, ts, max, R.wv(tb, p)), 31) == l : U32}, +e5: {U32.shrn(ent(tt, ts, max, R.wv(tb, p)), 5n) == s : U32}, +hnz: {U32.is_ne(l, 0) == True{} : Bool}, +hpl: MNat.le(Nat.add(p, U32.to_nat(l)), total)) -> {Bits.Huff.decode(hf(max, tt, ts), R.rd(tb, total, p, last)) == (hf(max, tt, ts), R.rd(tb, total, Nat.add(p, U32.to_nat(l)), Some{False{}}), Some{s}) : Bits.Huff & Bits.Reader & Maybe<&2, U32>}:
  +left = Nat.sub(total, p)
  +w = R.wv(tb, p)
  +e = root.e(tt, max, w)
  +hp : MNat.le(p, total) = MNat.le_trans(p, Nat.add(p, U32.to_nat(l)), total, MNat.le_add_right(p, U32.to_nat(l)), hpl)
  -rhs : Bits.Huff & Bits.Reader & Maybe<&2, U32> = (hf(max, tt, ts), R.rd(tb, total, Nat.add(p, U32.to_nat(l)), Some{False{}}), Some{s})
  %Equal.sym(Nat, Bits.read.left(last, False{}, left), left, R.left_lsb(last, left, hl)) : {Bits.decode.look(False{}, max, total, _, left, last, Tree.reify(U32, tt), Tree.reify(U32, ts), Bits.win(False{}, Tree.reify(U32, tb), Nat.sub(total, _))) == rhs : Bits.Huff & Bits.Reader & Maybe<&2, U32>}
  %Equal.sym(Nat, Nat.sub(total, left), p, MNat.sub_sub_self(total, p, hp)) : {Bits.decode.look(False{}, max, total, left, left, last, Tree.reify(U32, tt), Tree.reify(U32, ts), Bits.win(False{}, Tree.reify(U32, tb), _)) == rhs : Bits.Huff & Bits.Reader & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, Bits.win(False{}, Tree.reify(U32, tb), p), (Tree.reify(U32, tb), w), R.win_eq(tb, p)) : {Bits.decode.look(False{}, max, total, left, left, last, Tree.reify(U32, tt), Tree.reify(U32, ts), _) == rhs : Bits.Huff & Bits.Reader & Maybe<&2, U32>}
  %Tree.tree_get(U32, tt, Bits.field(False{}, U32.min(max, 9), w)) : {Bits.decode.root(False{}, max, total, left, left, last, w, Tree.reify(U32, tb), Tree.reify(U32, ts), _) == rhs : Bits.Huff & Bits.Reader & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, Bits.decode.sub(ptr(e), False{}, max, w, e, Tree.reify(U32, ts)), (Tree.reify(U32, ts), ent.sub(ptr(e), ts, max, w, e)), sub_eq(ptr(e), ts, max, w, e)) : {Bits.decode.found(False{}, max, total, left, left, last, Tree.reify(U32, tb), Tree.reify(U32, tt), _) == rhs : Bits.Huff & Bits.Reader & Maybe<&2, U32>}
  hit_eq(max, tt, ts, tb, total, p, last, ent(tt, ts, max, w), s, l, e31, e5, hnz, B.le_sub_of_add_le(p, U32.to_nat(l), total, hpl))
