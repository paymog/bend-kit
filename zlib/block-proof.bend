# deflate's dynamic-block check on tree snapshots of its arrays: a passing check gives the facts inflate's header decode needs.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./writer-proof.bend as W
import ./huff-proof.bend as H
import ./tok-proof.bend as T
import ./loop-proof.bend as L
import ./header-proof.bend as Hd
import ./emit-proof.bend as E
import ./zlib.bend as Z
import ./encode.bend as Encode
import ../lemmas/array.bend as Tree
import ../bytes/canonical-model.bend as BM
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- the check hands its arrays back

def table_tt(+max: U32, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +ta: Tree.Tree<U32>, +count: Nat) -> {Z.hk.table(Some{H.hf(max, tt, ts)}, Tree.reify(U32, ta), count) == (Tree.reify(U32, ta), Pair.snd(Array<U32>, Bool, Z.hk.table(Some{H.hf(max, tt, ts)}, Tree.reify(U32, ta), count))) : Array<U32> & Bool}:
  -HF : Bits.Huff = H.hf(max, tt, ts)
  +ok = U32.is_le(max, 16)
  %Tree.tree_get(U32, ta, 0) : {Z.hk.done(Z.hk.tab(count, (HF, ok), _, 0)) == (Tree.reify(U32, ta), Pair.snd(Array<U32>, Bool, Z.hk.done(Z.hk.tab(count, (HF, ok), _, 0)))) : Array<U32> & Bool}
  %Equal.sym(Bits.Huff & Array<U32> & Bool, Z.hk.tab(count, (HF, ok), (Tree.reify(U32, ta), Tree.read(U32, ta, 0)), 0), (HF, Tree.reify(U32, ta), H.tab_b(count, ok, tt, ts, max, ta, 0)), H.tab_eq(count, ok, max, tt, ts, ta, 0)) : {Z.hk.done(_) == (Tree.reify(U32, ta), Pair.snd(Array<U32>, Bool, Z.hk.done(_))) : Array<U32> & Bool}
  {==}

def table_snap(+max: U32, -t: Array<U32>, -sub: Array<U32>, +ta: Tree.Tree<U32>, +count: Nat, st: Tree.Snapshot(U32, t), ss: Tree.Snapshot(U32, sub)) -> {Z.hk.table(Some{Bits.Huff{False{}, max, t, sub}}, Tree.reify(U32, ta), count) == (Tree.reify(U32, ta), Pair.snd(Array<U32>, Bool, Z.hk.table(Some{Bits.Huff{False{}, max, t, sub}}, Tree.reify(U32, ta), count))) : Array<U32> & Bool}:
  match st ss:
    case Tuple{+tt, Tuple{+et, ut}} Tuple{+ts, Tuple{+es, us}}:
      %et : {Z.hk.table(Some{Bits.Huff{False{}, max, _, sub}}, Tree.reify(U32, ta), count) == (Tree.reify(U32, ta), Pair.snd(Array<U32>, Bool, Z.hk.table(Some{Bits.Huff{False{}, max, _, sub}}, Tree.reify(U32, ta), count))) : Array<U32> & Bool}
      %es : {Z.hk.table(Some{Bits.Huff{False{}, max, Tree.reify(U32, tt), _}}, Tree.reify(U32, ta), count) == (Tree.reify(U32, ta), Pair.snd(Array<U32>, Bool, Z.hk.table(Some{Bits.Huff{False{}, max, Tree.reify(U32, tt), _}}, Tree.reify(U32, ta), count))) : Array<U32> & Bool}
      table_tt(max, tt, ts, ta, count)

# hk.table gives its code array back whatever the table.
def table_pair(m: Maybe<&1, Bits.Huff>, +ta: Tree.Tree<U32>, +count: Nat) -> {Z.hk.table(m, Tree.reify(U32, ta), count) == (Tree.reify(U32, ta), Pair.snd(Array<U32>, Bool, Z.hk.table(m, Tree.reify(U32, ta), count))) : Array<U32> & Bool}:
  match m:
    case None{}:
      {==}
    case Some{h}:
      match h:
        case Bits.Huff{msb, +max, t, sub}:
          match msb:
            case True{}:
              {==}
            case False{}:
              table_snap(max, t, sub, ta, count, Tree.snapshot(U32, t), Tree.snapshot(U32, sub))

def nzv(+ta: Tree.Tree<U32>, +s: U32) -> Bool:
  U32.is_ne(H.code_l(Tree.read(U32, ta, s)), 0)

def rc_b(rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +ok: Bool) -> Bool:
  match rs:
    case Nil{}:
      ok
    case Con{Encode.Run{+s, +bits, v}, t}:
      rc_b(t, taC, Bool.and(Bool.and(ok, Bool.and(U32.is_lt(s, 19), U32.is_le(bits, 32))), nzv(taC, s)))

def rc_eq(rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +ok: Bool) -> {Z.rc.go(rs, (Tree.reify(U32, taC), ok)) == (Tree.reify(U32, taC), rc_b(rs, taC, ok)) : Array<U32> & Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Encode.Run{+s, +bits, v}, +t}:
      +ok1 = Bool.and(ok, Bool.and(U32.is_lt(s, 19), U32.is_le(bits, 32)))
      %Tree.tree_get(U32, taC, s) : {Z.rc.go(t, Z.rc.got(ok1, _)) == (Tree.reify(U32, taC), rc_b(t, taC, Bool.and(ok1, nzv(taC, s)))) : Array<U32> & Bool}
      rc_eq(t, taC, Bool.and(ok1, nzv(taC, s)))

def dct_b(xs: List<&2, Encode.Token>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +ok: Bool) -> Bool:
  match xs:
    case Nil{}:
      Bool.and(ok, nzv(taL, 256))
    case Con{Encode.Lit{+s}, t}:
      dct_b(t, taL, taD, Bool.and(ok, nzv(taL, s)))
    case Con{Encode.Copy{+ls, le, lv, +ds, de, dv}, t}:
      dct_b(t, taL, taD, Bool.and(Bool.and(ok, nzv(taL, ls)), nzv(taD, ds)))

def dct_eq(xs: List<&2, Encode.Token>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +ok: Bool) -> {Z.dc.tok(xs, (Tree.reify(U32, taL), Tree.reify(U32, taD), ok)) == (Tree.reify(U32, taL), Tree.reify(U32, taD), dct_b(xs, taL, taD, ok)) : Array<U32> & Array<U32> & Bool}:
  match xs:
    case Nil{}:
      -A : Array<U32> = Tree.reify(U32, taL)
      -D : Array<U32> = Tree.reify(U32, taD)
      %Tree.tree_get(U32, taL, 256) : {Z.dc.lit(ok, D, _) == (A, D, Bool.and(ok, nzv(taL, 256))) : Array<U32> & Array<U32> & Bool}
      {==}
    case Con{Encode.Lit{+s}, +t}:
      -A : Array<U32> = Tree.reify(U32, taL)
      -D : Array<U32> = Tree.reify(U32, taD)
      %Tree.tree_get(U32, taL, s) : {Z.dc.tok(t, Z.dc.lit(ok, D, _)) == (A, D, dct_b(t, taL, taD, Bool.and(ok, nzv(taL, s)))) : Array<U32> & Array<U32> & Bool}
      dct_eq(t, taL, taD, Bool.and(ok, nzv(taL, s)))
    case Con{Encode.Copy{+ls, le, lv, +ds, de, dv}, +t}:
      -A : Array<U32> = Tree.reify(U32, taL)
      -D : Array<U32> = Tree.reify(U32, taD)
      +ok1 = Bool.and(ok, nzv(taL, ls))
      %Tree.tree_get(U32, taL, ls) : {Z.dc.tok(t, Z.dc.copy(ok, D, ds, _)) == (A, D, dct_b(t, taL, taD, Bool.and(ok1, nzv(taD, ds)))) : Array<U32> & Array<U32> & Bool}
      %Tree.tree_get(U32, taD, ds) : {Z.dc.tok(t, Z.dc.dist(ok1, A, _)) == (A, D, dct_b(t, taL, taD, Bool.and(ok1, nzv(taD, ds)))) : Array<U32> & Array<U32> & Bool}
      dct_eq(t, taL, taD, Bool.and(ok1, nzv(taD, ds)))

# ---- dyn.check as one Bool over the snapshots

def tsnd(m: Maybe<&1, Bits.Huff>, +ta: Tree.Tree<U32>, +count: Nat) -> Bool:
  Pair.snd(Array<U32>, Bool, Z.hk.table(m, Tree.reify(U32, ta), count))

def lens_ok(m: Maybe<&2, List<&2, U32>>, +okr: Bool, +hl: U32, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +xs: List<&2, Encode.Token>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+lens}:
      dct_b(xs, taL, taD, Bool.and(okr, Bool.and(tsnd(Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(hl), lens)), taL, 286n), tsnd(Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(hl), lens)), taD, 30n))))

def ok0(+nl: U32, +nd: U32, +order: List<&2, U32>, +rs: List<&2, Encode.Run>) -> Bool:
  Bool.and(Nat.is_eq(Z.bits(Hd.HCLEN(order)), List.length(&2, U32, order)), Nat.is_le(List.length(&2, Encode.Run, rs), Z.bits((Hd.HLIT(nl) + Hd.HDIST(nd) : U32))))

def okb(+h: Encode.Header, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +taC: Tree.Tree<U32>, +xs: List<&2, Encode.Token>) -> Bool:
  match h:
    case Encode.Header{+nl, +nd, cl, +order, +rs}:
      +tot = (Hd.HLIT(nl) + Hd.HDIST(nd) : U32)
      +t1 = tsnd(Bits.Huff.from_lens(False{}, Z.cl.place(Z.cl.slot(), Z.dc.mask3(order))), taC, 19n)
      lens_ok(Z.rm.lens(Z.rm.go(rs, Some{Z.Rm{Nil{}, 0, 0}}, tot), tot), rc_b(rs, taC, Bool.and(ok0(nl, nd, order, rs), t1)), Hd.HLIT(nl), taL, taD, xs)

def lens_eq(m: Maybe<&2, List<&2, U32>>, +okr: Bool, +hl: U32, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +taC: Tree.Tree<U32>, +h: Encode.Header, +xs: List<&2, Encode.Token>) -> {Z.dc.lens(m, okr, hl, Tree.reify(U32, taL), Tree.reify(U32, taD), Tree.reify(U32, taC), h, xs) == (Encode.Tables{Tree.reify(U32, taL), Tree.reify(U32, taD), h, Tree.reify(U32, taC)}, lens_ok(m, okr, hl, taL, taD, xs)) : Encode.Tables & Bool}:
  match m:
    case None{}:
      {==}
    case Some{+lens}:
      -RHS : Encode.Tables & Bool = (Encode.Tables{Tree.reify(U32, taL), Tree.reify(U32, taD), h, Tree.reify(U32, taC)}, dct_b(xs, taL, taD, Bool.and(okr, Bool.and(tsnd(Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(hl), lens)), taL, 286n), tsnd(Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(hl), lens)), taD, 30n)))))
      %Equal.sym(Array<U32> & Bool, Z.hk.table(Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(hl), lens)), Tree.reify(U32, taL), 286n), (Tree.reify(U32, taL), tsnd(Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(hl), lens)), taL, 286n)), table_pair(Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(hl), lens)), taL, 286n)) : {Z.dc.tables(okr, _, Z.hk.table(Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(hl), lens)), Tree.reify(U32, taD), 30n), Tree.reify(U32, taC), h, xs) == RHS : Encode.Tables & Bool}
      %Equal.sym(Array<U32> & Bool, Z.hk.table(Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(hl), lens)), Tree.reify(U32, taD), 30n), (Tree.reify(U32, taD), tsnd(Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(hl), lens)), taD, 30n)), table_pair(Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(hl), lens)), taD, 30n)) : {Z.dc.tables(okr, (Tree.reify(U32, taL), tsnd(Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(hl), lens)), taL, 286n)), _, Tree.reify(U32, taC), h, xs) == RHS : Encode.Tables & Bool}
      %Equal.sym(Array<U32> & Array<U32> & Bool, Z.dc.tok(xs, (Tree.reify(U32, taL), Tree.reify(U32, taD), Bool.and(okr, Bool.and(tsnd(Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(hl), lens)), taL, 286n), tsnd(Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(hl), lens)), taD, 30n))))), (Tree.reify(U32, taL), Tree.reify(U32, taD), dct_b(xs, taL, taD, Bool.and(okr, Bool.and(tsnd(Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(hl), lens)), taL, 286n), tsnd(Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(hl), lens)), taD, 30n))))), dct_eq(xs, taL, taD, Bool.and(okr, Bool.and(tsnd(Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(hl), lens)), taL, 286n), tsnd(Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(hl), lens)), taD, 30n))))) : {Z.dc.done(_, Tree.reify(U32, taC), h) == RHS : Encode.Tables & Bool}
      {==}

# dyn.check on snapshot arrays answers okb and hands the tables back.
def check_eq(+h: Encode.Header, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +taC: Tree.Tree<U32>, +xs: List<&2, Encode.Token>) -> {Z.dyn.check(Encode.Tables{Tree.reify(U32, taL), Tree.reify(U32, taD), h, Tree.reify(U32, taC)}, xs) == (Encode.Tables{Tree.reify(U32, taL), Tree.reify(U32, taD), h, Tree.reify(U32, taC)}, okb(h, taL, taD, taC, xs)) : Encode.Tables & Bool}:
  match h:
    case Encode.Header{+nl, +nd, +cl, +order, +rs}:
      +HH : Encode.Header = Encode.Header{nl, nd, cl, order, rs}
      +hl = Hd.HLIT(nl)
      +tot = (hl + Hd.HDIST(nd) : U32)
      +a0 = Bool.and(ok0(nl, nd, order, rs), tsnd(Bits.Huff.from_lens(False{}, Z.cl.place(Z.cl.slot(), Z.dc.mask3(order))), taC, 19n))
      -RHS : Encode.Tables & Bool = (Encode.Tables{Tree.reify(U32, taL), Tree.reify(U32, taD), HH, Tree.reify(U32, taC)}, okb(HH, taL, taD, taC, xs))
      %Equal.sym(Array<U32> & Bool, Z.hk.table(Bits.Huff.from_lens(False{}, Z.cl.place(Z.cl.slot(), Z.dc.mask3(order))), Tree.reify(U32, taC), 19n), (Tree.reify(U32, taC), tsnd(Bits.Huff.from_lens(False{}, Z.cl.place(Z.cl.slot(), Z.dc.mask3(order))), taC, 19n)), table_pair(Bits.Huff.from_lens(False{}, Z.cl.place(Z.cl.slot(), Z.dc.mask3(order))), taC, 19n)) : {Z.dc.cl(_, ok0(nl, nd, order, rs), hl, tot, Tree.reify(U32, taL), Tree.reify(U32, taD), HH, xs) == RHS : Encode.Tables & Bool}
      %Equal.sym(Array<U32> & Bool, Z.rc.go(rs, (Tree.reify(U32, taC), a0)), (Tree.reify(U32, taC), rc_b(rs, taC, a0)), rc_eq(rs, taC, a0)) : {Z.dc.runs(_, hl, tot, Tree.reify(U32, taL), Tree.reify(U32, taD), HH, xs) == RHS : Encode.Tables & Bool}
      lens_eq(Z.rm.lens(Z.rm.go(rs, Some{Z.Rm{Nil{}, 0, 0}}, tot), tot), rc_b(rs, taC, a0), hl, taL, taD, taC, HH, xs)
