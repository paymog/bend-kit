# deflate's dynamic-block check on tree snapshots of its arrays: a passing check gives the facts inflate's header decode needs.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./writer-proof.bend as W
import ./huff-proof.bend as H
import ./tok-proof.bend as T
import ./sym-proof.bend as S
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

# ---- a passing check: the facts

def ToksNz(xs: List<&2, Encode.Token>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>) -> Data:
  match xs:
    case Nil{}:
      {nzv(taL, 256) == True{} : Bool}
    case Con{Encode.Lit{+s}, t}:
      L.And({nzv(taL, s) == True{} : Bool}, ToksNz(t, taL, taD))
    case Con{Encode.Copy{+ls, le, lv, +ds, de, dv}, t}:
      L.And({nzv(taL, ls) == True{} : Bool}, L.And({nzv(taD, ds) == True{} : Bool}, ToksNz(t, taL, taD)))

def dct_ok(xs: List<&2, Encode.Token>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +ok: Bool, +e: {dct_b(xs, taL, taD, ok) == True{} : Bool}) -> {ok == True{} : Bool}:
  match xs:
    case Nil{}:
      BM.and_left(ok, nzv(taL, 256), e)
    case Con{Encode.Lit{+s}, t}:
      BM.and_left(ok, nzv(taL, s), dct_ok(t, taL, taD, Bool.and(ok, nzv(taL, s)), e))
    case Con{Encode.Copy{+ls, le, lv, +ds, de, dv}, t}:
      BM.and_left(ok, nzv(taL, ls), BM.and_left(Bool.and(ok, nzv(taL, ls)), nzv(taD, ds), dct_ok(t, taL, taD, Bool.and(Bool.and(ok, nzv(taL, ls)), nzv(taD, ds)), e)))

def dct_nz(xs: List<&2, Encode.Token>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +ok: Bool, +e: {dct_b(xs, taL, taD, ok) == True{} : Bool}) -> ToksNz(xs, taL, taD):
  match xs:
    case Nil{}:
      BM.and_right(ok, nzv(taL, 256), e)
    case Con{Encode.Lit{+s}, +t}:
      +ok1 = Bool.and(ok, nzv(taL, s))
      (BM.and_right(ok, nzv(taL, s), dct_ok(t, taL, taD, ok1, e)), dct_nz(t, taL, taD, ok1, e))
    case Con{Encode.Copy{+ls, le, lv, +ds, de, dv}, +t}:
      +ok1 = Bool.and(ok, nzv(taL, ls))
      +ok2 = Bool.and(ok1, nzv(taD, ds))
      +h2 = dct_ok(t, taL, taD, ok2, e)
      (BM.and_right(ok, nzv(taL, ls), BM.and_left(ok1, nzv(taD, ds), h2)), (BM.and_right(ok1, nzv(taD, ds), h2), dct_nz(t, taL, taD, ok2, e)))

def rc_ok(rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +ok: Bool, +e: {rc_b(rs, taC, ok) == True{} : Bool}) -> {ok == True{} : Bool}:
  match rs:
    case Nil{}:
      e
    case Con{Encode.Run{+s, +bits, v}, t}:
      +ok1 = Bool.and(ok, Bool.and(U32.is_lt(s, 19), U32.is_le(bits, 32)))
      BM.and_left(ok, Bool.and(U32.is_lt(s, 19), U32.is_le(bits, 32)), BM.and_left(ok1, nzv(taC, s), rc_ok(t, taC, Bool.and(ok1, nzv(taC, s)), e)))

def rc_runs(rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +ok: Bool, +e: {rc_b(rs, taC, ok) == True{} : Bool}) -> Hd.RunsOk(rs, taC):
  match rs:
    case Nil{}:
      Unit{}
    case Con{Encode.Run{+s, +bits, v}, +t}:
      +ab = Bool.and(U32.is_lt(s, 19), U32.is_le(bits, 32))
      +ok1 = Bool.and(ok, ab)
      +h2 = rc_ok(t, taC, Bool.and(ok1, nzv(taC, s)), e)
      +hab = BM.and_right(ok, ab, BM.and_left(ok1, nzv(taC, s), h2))
      (BM.and_left(U32.is_lt(s, 19), U32.is_le(bits, 32), hab), (BM.and_right(U32.is_lt(s, 19), U32.is_le(bits, 32), hab), (BM.and_right(ok1, nzv(taC, s), h2), rc_runs(t, taC, Bool.and(ok1, nzv(taC, s)), e))))

def s0() -> Maybe<&2, Z.Rm>:
  Some{Z.Rm{Nil{}, 0, 0}}

def TOT(+nl: U32, +nd: U32) -> U32:
  (Hd.HLIT(nl) + Hd.HDIST(nd) : U32)

# What a passing check says about a dynamic block's header and tables.
type DynW<-nl: U32, -nd: U32, -order: List<&2, U32>, -rs: List<&2, Encode.Run>, -taC: Tree.Tree<U32>, -taL: Tree.Tree<U32>, -taD: Tree.Tree<U32>, -xs: List<&2, Encode.Token>> is Data:
  DynW{maxC: U32, ttC: Tree.Tree<U32>, tsC: Tree.Tree<U32>, maxL: U32, ttL: Tree.Tree<U32>, tsL: Tree.Tree<U32>, maxD: U32, ttD: Tree.Tree<U32>, tsD: Tree.Tree<U32>, accF: List<&2, U32>, nF: U32, prevF: U32, f1: {Nat.is_eq(Z.bits(Hd.HCLEN(order)), List.length(&2, U32, order)) == True{} : Bool}, f2e: {Bits.Huff.from_lens(False{}, Z.cl.place(Z.cl.slot(), Z.dc.mask3(order))) == Some{H.hf(maxC, ttC, tsC)} : Maybe<&1, Bits.Huff>}, f2t: {H.tab_b(19n, U32.is_le(maxC, 16), ttC, tsC, maxC, taC, 0) == True{} : Bool}, f3: Hd.RunsOk(rs, taC), f4: {Nat.is_le(List.length(&2, Encode.Run, rs), Z.bits(TOT(nl, nd))) == True{} : Bool}, f5: {Z.rm.go(rs, s0(), TOT(nl, nd)) == Some{Z.Rm{accF, nF, prevF}} : Maybe<&2, Z.Rm>}, f5n: {U32.is_eq(nF, TOT(nl, nd)) == True{} : Bool}, f6l: {Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(Hd.HLIT(nl)), List.reverse(&2, U32, accF))) == Some{H.hf(maxL, ttL, tsL)} : Maybe<&1, Bits.Huff>}, f6d: {Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(Hd.HLIT(nl)), List.reverse(&2, U32, accF))) == Some{H.hf(maxD, ttD, tsD)} : Maybe<&1, Bits.Huff>}, tl: {H.tab_b(286n, U32.is_le(maxL, 16), ttL, tsL, maxL, taL, 0) == True{} : Bool}, td: {H.tab_b(30n, U32.is_le(maxD, 16), ttD, tsD, maxD, taD, 0) == True{} : Bool}, nz: ToksNz(xs, taL, taD)}

def some_l(m: Maybe<&2, List<&2, U32>>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      True{}

def mget(m: Maybe<&2, List<&2, U32>>) -> List<&2, U32>:
  match m:
    case None{}:
      Nil{}
    case Some{x}:
      x

def none_some(+lens: List<&2, U32>, e: {None{} == Some{lens} : Maybe<&2, List<&2, U32>>}) -> Empty:
  H.false_true(Equal.cong(Maybe<&2, List<&2, U32>>, Bool, m => some_l(m), None{}, Some{lens}, e))

type RmW<-m: Maybe<&2, Z.Rm>, -tot: U32, -lens: List<&2, U32>> is Data:
  RmW{acc: List<&2, U32>, n: U32, prev: U32, e: {m == Some{Z.Rm{acc, n, prev}} : Maybe<&2, Z.Rm>}, en: {U32.is_eq(n, tot) == True{} : Bool}, el: {lens == List.reverse(&2, U32, acc) : List<&2, U32>}}

def kl(c: Bool, +acc: List<&2, U32>, +n: U32, +prev: U32, +tot: U32, +lens: List<&2, U32>, +ec: {U32.is_eq(n, tot) == c : Bool}, +em: {Z.keep.lens(c, List.reverse(&2, U32, acc)) == Some{lens} : Maybe<&2, List<&2, U32>>}) -> RmW<Some{Z.Rm{acc, n, prev}}, tot, lens>:
  match c:
    case False{}:
      Empty.absurd(RmW<Some{Z.Rm{acc, n, prev}}, tot, lens>, none_some(lens, em))
    case True{}:
      +el : {List.reverse(&2, U32, acc) == lens : List<&2, U32>} = Equal.cong(Maybe<&2, List<&2, U32>>, List<&2, U32>, m => mget(m), Some{List.reverse(&2, U32, acc)}, Some{lens}, em)
      RmW{acc, n, prev, {==}, ec, Equal.sym(List<&2, U32>, List.reverse(&2, U32, acc), lens, el)}

def rml(m: Maybe<&2, Z.Rm>, +tot: U32, +lens: List<&2, U32>, +em: {Z.rm.lens(m, tot) == Some{lens} : Maybe<&2, List<&2, U32>>}) -> RmW<m, tot, lens>:
  match m:
    case None{}:
      Empty.absurd(RmW<None{}, tot, lens>, none_some(lens, em))
    case Some{r}:
      match r:
        case Z.Rm{+acc, +n, +prev}:
          kl(U32.is_eq(n, tot), acc, n, prev, tot, lens, {==}, em)

def mk_dynw(+nl: U32, +nd: U32, +order: List<&2, U32>, +rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +xs: List<&2, Encode.Token>, +lens: List<&2, U32>, +f1: {Nat.is_eq(Z.bits(Hd.HCLEN(order)), List.length(&2, U32, order)) == True{} : Bool}, +f3: Hd.RunsOk(rs, taC), +f4: {Nat.is_le(List.length(&2, Encode.Run, rs), Z.bits(TOT(nl, nd))) == True{} : Bool}, +nz: ToksNz(xs, taL, taD), tc: H.Table(Bits.Huff.from_lens(False{}, Z.cl.place(Z.cl.slot(), Z.dc.mask3(order))), taC, 19n), tl: H.Table(Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(Hd.HLIT(nl)), lens)), taL, 286n), td: H.Table(Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(Hd.HLIT(nl)), lens)), taD, 30n), rw: RmW<Z.rm.go(rs, s0(), TOT(nl, nd)), TOT(nl, nd), lens>) -> DynW<nl, nd, order, rs, taC, taL, taD, xs>:
  match tc tl td rw:
    case Tuple{+maxC, Tuple{+ttC, Tuple{+tsC, Tuple{+f2e, +f2t}}}} Tuple{+maxL, Tuple{+ttL, Tuple{+tsL, Tuple{+el, +htl}}}} Tuple{+maxD, Tuple{+ttD, Tuple{+tsD, Tuple{+ed, +htd}}}} RmW{+acc, +n, +prev, +f5, +f5n, +elens}:
      +f6l : {Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(Hd.HLIT(nl)), List.reverse(&2, U32, acc))) == Some{H.hf(maxL, ttL, tsL)} : Maybe<&1, Bits.Huff>} = (%elens : {Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(Hd.HLIT(nl)), _)) == Some{H.hf(maxL, ttL, tsL)} : Maybe<&1, Bits.Huff>}; el)
      +f6d : {Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(Hd.HLIT(nl)), List.reverse(&2, U32, acc))) == Some{H.hf(maxD, ttD, tsD)} : Maybe<&1, Bits.Huff>} = (%elens : {Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(Hd.HLIT(nl)), _)) == Some{H.hf(maxD, ttD, tsD)} : Maybe<&1, Bits.Huff>}; ed)
      DynW{maxC, ttC, tsC, maxL, ttL, tsL, maxD, ttD, tsD, acc, n, prev, f1, f2e, f2t, f3, f4, f5, f5n, f6l, f6d, htl, htd, nz}

def lens_facts(m: Maybe<&2, List<&2, U32>>, +nl: U32, +nd: U32, +order: List<&2, U32>, +rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +xs: List<&2, Encode.Token>, +em: {Z.rm.lens(Z.rm.go(rs, s0(), TOT(nl, nd)), TOT(nl, nd)) == m : Maybe<&2, List<&2, U32>>}, +e: {lens_ok(m, rc_b(rs, taC, Bool.and(ok0(nl, nd, order, rs), tsnd(Bits.Huff.from_lens(False{}, Z.cl.place(Z.cl.slot(), Z.dc.mask3(order))), taC, 19n))), Hd.HLIT(nl), taL, taD, xs) == True{} : Bool}) -> DynW<nl, nd, order, rs, taC, taL, taD, xs>:
  match m:
    case None{}:
      Empty.absurd(DynW<nl, nd, order, rs, taC, taL, taD, xs>, H.false_true(e))
    case Some{+lens}:
      +t1 = tsnd(Bits.Huff.from_lens(False{}, Z.cl.place(Z.cl.slot(), Z.dc.mask3(order))), taC, 19n)
      +a0 = Bool.and(ok0(nl, nd, order, rs), t1)
      +okr = rc_b(rs, taC, a0)
      +tL = tsnd(Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(Hd.HLIT(nl)), lens)), taL, 286n)
      +tD = tsnd(Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(Hd.HLIT(nl)), lens)), taD, 30n)
      +hall = dct_ok(xs, taL, taD, Bool.and(okr, Bool.and(tL, tD)), e)
      +hokr = BM.and_left(okr, Bool.and(tL, tD), hall)
      +htt = BM.and_right(okr, Bool.and(tL, tD), hall)
      +ha0 = rc_ok(rs, taC, a0, hokr)
      +hok0 = BM.and_left(ok0(nl, nd, order, rs), t1, ha0)
      +q1 = Nat.is_eq(Z.bits(Hd.HCLEN(order)), List.length(&2, U32, order))
      +q2 = Nat.is_le(List.length(&2, Encode.Run, rs), Z.bits(TOT(nl, nd)))
      mk_dynw(nl, nd, order, rs, taC, taL, taD, xs, lens, BM.and_left(q1, q2, hok0), rc_runs(rs, taC, a0, hokr), BM.and_right(q1, q2, hok0), dct_nz(xs, taL, taD, Bool.and(okr, Bool.and(tL, tD)), e), H.table_sound(Bits.Huff.from_lens(False{}, Z.cl.place(Z.cl.slot(), Z.dc.mask3(order))), taC, 19n, BM.and_right(ok0(nl, nd, order, rs), t1, ha0)), H.table_sound(Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(Hd.HLIT(nl)), lens)), taL, 286n, BM.and_left(tL, tD, htt)), H.table_sound(Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(Hd.HLIT(nl)), lens)), taD, 30n, BM.and_right(tL, tD, htt)), rml(Z.rm.go(rs, s0(), TOT(nl, nd)), TOT(nl, nd), lens, em))

# A passing check on snapshot arrays.
def okb_facts(+nl: U32, +nd: U32, +cl: List<&2, U32>, +order: List<&2, U32>, +rs: List<&2, Encode.Run>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +taC: Tree.Tree<U32>, +xs: List<&2, Encode.Token>, +e: {okb(Encode.Header{nl, nd, cl, order, rs}, taL, taD, taC, xs) == True{} : Bool}) -> DynW<nl, nd, order, rs, taC, taL, taD, xs>:
  lens_facts(Z.rm.lens(Z.rm.go(rs, s0(), TOT(nl, nd)), TOT(nl, nd)), nl, nd, order, rs, taC, taL, taD, xs, {==}, e)

# ---- the header goes out

def assoc_r(+a: List<&2, Bool>, +b: List<&2, Bool>, +c: List<&2, Bool>, +r: List<&2, Bool>) -> {B.app(B.app(a, B.app(b, c)), r) == B.app(a, B.app(b, B.app(c, r))) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, B.app(B.app(a, B.app(b, c)), r), B.app(a, B.app(B.app(b, c), r)), B.app(a, B.app(b, B.app(c, r))), B.app_assoc(a, B.app(b, c), r), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => B.app(a, z), B.app(B.app(b, c), r), B.app(b, B.app(c, r)), B.app_assoc(b, c, r)))

def assoc3(+s: List<&2, Bool>, +a: List<&2, Bool>, +b: List<&2, Bool>, +r: List<&2, Bool>) -> {B.app(B.app(B.app(s, a), b), r) == B.app(s, B.app(a, B.app(b, r))) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, B.app(B.app(B.app(s, a), b), r), B.app(B.app(s, a), B.app(b, r)), B.app(s, B.app(a, B.app(b, r))), B.app_assoc(B.app(s, a), b, r), B.app_assoc(s, a, B.app(b, r)))

def obits_app(xs: List<&2, U32>, +r: List<&2, Bool>) -> {Hd.obits(xs, r) == B.app(Hd.obits(xs, Nil{}), r) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+o, +t}:
      +f = T.field(3, o)
      +O = Hd.obits(t, Nil{})
      Equal.trans(List<&2, Bool>, B.app(f, Hd.obits(t, r)), B.app(f, B.app(O, r)), B.app(B.app(f, O), r), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => B.app(f, z), Hd.obits(t, r), B.app(O, r), obits_app(t, r)), Equal.sym(List<&2, Bool>, B.app(B.app(f, O), r), B.app(f, B.app(O, r)), B.app_assoc(f, O, r)))

def rbits_app(rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +r: List<&2, Bool>) -> {Hd.rbits(rs, taC, r) == B.app(Hd.rbits(rs, taC, Nil{}), r) : List<&2, Bool>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Encode.Run{+s, +b, +v}, +t}:
      +c = T.code(taC, s)
      +f = T.field(b, v)
      +R0 = Hd.rbits(t, taC, Nil{})
      Equal.trans(List<&2, Bool>, B.app(c, B.app(f, Hd.rbits(t, taC, r))), B.app(c, B.app(f, B.app(R0, r))), B.app(B.app(c, B.app(f, R0)), r), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => B.app(c, B.app(f, z)), Hd.rbits(t, taC, r), B.app(R0, r), rbits_app(t, taC, r)), Equal.sym(List<&2, Bool>, B.app(B.app(c, B.app(f, R0)), r), B.app(c, B.app(f, B.app(R0, r))), assoc_r(c, f, R0, r)))

def header_ws(order: List<&2, U32>, -w: Bits.Writer, +s: List<&2, Bool>, +K: List<&2, Bool>, h: W.WS(w, s), +n35: Nat, +e35: {n35 == 35n : Nat}, +hr: MNat.lt(Nat.add(B.len(B.app(s, Hd.obits(order, K))), 31n), Lemmas.pow2(n35))) -> W.WS(Encode.header(order, w), B.app(s, Hd.obits(order, Nil{}))):
  match order:
    case Nil{}:
      %Equal.sym(List<&2, Bool>, B.app(s, Nil{}), s, B.app_nil(s)) : W.WS(w, _)
      h
    case Con{+o, +t}:
      +f = T.field(3, o)
      %B.app_assoc(s, f, Hd.obits(t, Nil{})) : W.WS(Encode.header(t, Bits.Writer.lsb(w, 3, o)), _)
      header_ws(t, Bits.Writer.lsb(w, 3, o), B.app(s, f), K, E.wput2(w, s, 3, o, Hd.obits(t, K), h, {==}, n35, e35, hr), n35, e35, E.room_shift(s, f, Hd.obits(t, K), Lemmas.pow2(n35), hr))

def runs_ws(rs: List<&2, Encode.Run>, -w: Bits.Writer, +s: List<&2, Bool>, +taC: Tree.Tree<U32>, +K: List<&2, Bool>, h: W.WS(w, s), +hrs: Hd.RunsOk(rs, taC), +n35: Nat, +e35: {n35 == 35n : Nat}, +hr: MNat.lt(Nat.add(B.len(B.app(s, Hd.rbits(rs, taC, K))), 31n), Lemmas.pow2(n35))) -> W.WS(Encode.runs.write(rs, (w, Tree.reify(U32, taC))), B.app(s, Hd.rbits(rs, taC, Nil{}))):
  match rs hrs:
    case Nil{} _:
      %Equal.sym(List<&2, Bool>, B.app(s, Nil{}), s, B.app_nil(s)) : W.WS(w, _)
      h
    case Con{Encode.Run{+s0, +bits, +value}, +t} Tuple{+e19, Tuple{+e32, Tuple{+hnz, +hrt}}}:
      -A : Array<U32> = Tree.reify(U32, taC)
      +v = Tree.read(U32, taC, s0)
      +c = T.code(taC, s0)
      +f = T.field(bits, value)
      -w1 : Bits.Writer = Bits.Writer.lsb(w, H.code_l(v), H.code_c(v))
      -w2 : Bits.Writer = Bits.Writer.lsb(w1, bits, value)
      +P = Lemmas.pow2(n35)
      +hr2 = E.room_shift(s, c, B.app(f, Hd.rbits(t, taC, K)), P, hr)
      h1 = E.wput2(w, s, H.code_l(v), H.code_c(v), B.app(f, Hd.rbits(t, taC, K)), h, S.code_l_le(v), n35, e35, hr)
      h2 = E.wput2(w1, B.app(s, c), bits, value, Hd.rbits(t, taC, K), h1, Hd.le_u(bits, 32, e32), n35, e35, hr2)
      %Equal.sym(Bits.Writer & Array<U32>, Encode.write(w, A, s0), (w1, A), E.write_eq(w, taC, s0)) : W.WS(Encode.runs.write(t, Encode.runs.write.of(_, bits, value)), B.app(s, B.app(c, B.app(f, Hd.rbits(t, taC, Nil{})))))
      %assoc3(s, c, f, Hd.rbits(t, taC, Nil{})) : W.WS(Encode.runs.write(t, (w2, A)), _)
      runs_ws(t, w2, B.app(B.app(s, c), f), taC, K, h2, hrt, n35, e35, E.room_shift(B.app(s, c), f, Hd.rbits(t, taC, K), P, hr2))
