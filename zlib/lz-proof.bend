# deflate's tokenizer on tree snapshots: the match finder's arrays as trees, and es.go as a pure model.
import Base
import ./zlib.bend as Z
import ./encode.bend as Encode
import ./out-proof.bend as O
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- the match finder's arrays as trees

def lzr(+s: Tree.Tree<U32>, +h: Tree.Tree<U32>, +p: Tree.Tree<U32>) -> Z.Lz:
  Z.Lz{Tree.reify(U32, s), Tree.reify(U32, h), Tree.reify(U32, p)}

# The hash heads and chain links.
type Hp is Data:
  Hp{h: Tree.Tree<U32>, p: Tree.Tree<U32>}

def lzh(+s: Tree.Tree<U32>, x: Hp) -> Z.Lz:
  match x:
    case Hp{+h, +p}:
      lzr(s, h, p)

def pk(+s: Tree.Tree<U32>, +i: U32) -> U32:
  Packed.peek(s, i)

def at_eq(+s: Tree.Tree<U32>, +h: Tree.Tree<U32>, +p: Tree.Tree<U32>, +i: U32) -> {Z.lz.at(lzr(s, h, p), i) == (lzr(s, h, p), pk(s, i)) : Z.Lz & U32}:
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, s), i), (Tree.reify(U32, s), Packed.peek(s, i)), O.peek_bridge(s, i)) : {Z.lz.at.of(_, Tree.reify(U32, h), Tree.reify(U32, p)) == (lzr(s, h, p), pk(s, i)) : Z.Lz & U32}
  {==}

def mh(+s: Tree.Tree<U32>, +i: U32) -> U32:
  U32.and(U32.xor(U32.xor(U32.shln(pk(s, i), 10n), U32.shln(pk(s, (i + 1 : U32)), 5n)), pk(s, (i + 2 : U32))), 32767)

def hash_eq(+s: Tree.Tree<U32>, +h: Tree.Tree<U32>, +p: Tree.Tree<U32>, +i: U32) -> {Z.lz.hash(lzr(s, h, p), i) == (lzr(s, h, p), mh(s, i)) : Z.Lz & U32}:
  -L : Z.Lz = lzr(s, h, p)
  +i1 = (i + 1 : U32)
  +i2 = (i + 2 : U32)
  %Equal.sym(Z.Lz & U32, Z.lz.at(L, i), (L, pk(s, i)), at_eq(s, h, p, i)) : {Z.lz.h1(_, i) == (L, mh(s, i)) : Z.Lz & U32}
  %Equal.sym(Z.Lz & U32, Z.lz.at(L, i1), (L, pk(s, i1)), at_eq(s, h, p, i1)) : {Z.lz.h2(_, i, pk(s, i)) == (L, mh(s, i)) : Z.Lz & U32}
  %Equal.sym(Z.Lz & U32, Z.lz.at(L, i2), (L, pk(s, i2)), at_eq(s, h, p, i2)) : {Z.lz.h3(_, pk(s, i), pk(s, i1)) == (L, mh(s, i)) : Z.Lz & U32}
  {==}

def mold(+s: Tree.Tree<U32>, +h: Tree.Tree<U32>, +i: U32) -> U32:
  Tree.read(U32, h, mh(s, i))

def mih(+s: Tree.Tree<U32>, +h: Tree.Tree<U32>, +i: U32) -> Tree.Tree<U32>:
  Packed.set(h, mh(s, i), (i + 1 : U32))

def mip(+s: Tree.Tree<U32>, +h: Tree.Tree<U32>, +p: Tree.Tree<U32>, +i: U32) -> Tree.Tree<U32>:
  Packed.set(p, U32.and(i, 32767), mold(s, h, i))

def ins_eq(+s: Tree.Tree<U32>, +h: Tree.Tree<U32>, +p: Tree.Tree<U32>, +i: U32) -> {Z.lz.insert(lzr(s, h, p), i) == (lzr(s, mih(s, h, i), mip(s, h, p, i)), mold(s, h, i)) : Z.Lz & U32}:
  -R : Z.Lz & U32 = (lzr(s, mih(s, h, i), mip(s, h, p, i)), mold(s, h, i))
  +hh = mh(s, i)
  +old = mold(s, h, i)
  %Equal.sym(Z.Lz & U32, Z.lz.hash(lzr(s, h, p), i), (lzr(s, h, p), hh), hash_eq(s, h, p, i)) : {Z.lz.ins.of(_, i) == R : Z.Lz & U32}
  %Tree.tree_get(U32, h, hh) : {Z.lz.link(_, i, hh, Tree.reify(U32, s), Tree.reify(U32, p)) == R : Z.Lz & U32}
  %Packed.set_bridge(h, hh, (i + 1 : U32)) : {(Z.Lz{Tree.reify(U32, s), _, Array.set(U32, Tree.reify(U32, p), U32.and(i, 32767), old)}, old) == R : Z.Lz & U32}
  %Packed.set_bridge(p, U32.and(i, 32767), old) : {(Z.Lz{Tree.reify(U32, s), Tree.reify(U32, mih(s, h, i)), _}, old) == R : Z.Lz & U32}
  {==}

# ---- match length

def mml(fuel: Nat, +s: Tree.Tree<U32>, +a: U32, +b: U32, +k: U32, eq: Bool) -> U32:
  match fuel:
    case 0n:
      Z.ml.len(k, eq)
    case 1n+f:
      match eq:
        case True{}:
          mml(f, s, a, b, (k + 1 : U32), U32.is_eq(pk(s, (a + k : U32)), pk(s, (b + k : U32))))
        case False{}:
          (k - 1 : U32)

def ml_eq(fuel: Nat, +s: Tree.Tree<U32>, +h: Tree.Tree<U32>, +p: Tree.Tree<U32>, +a: U32, +b: U32, +k: U32, eq: Bool) -> {Z.ml.go(fuel, Z.Ml{lzr(s, h, p), a, b, k, eq}) == (lzr(s, h, p), mml(fuel, s, a, b, k, eq)) : Z.Lz & U32}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      match eq:
        case True{}:
          -L : Z.Lz = lzr(s, h, p)
          +ak = (a + k : U32)
          +bk = (b + k : U32)
          -R : Z.Lz & U32 = (L, mml(1n+f, s, a, b, k, True{}))
          %Equal.sym(Z.Lz & U32, Z.lz.at(L, ak), (L, pk(s, ak)), at_eq(s, h, p, ak)) : {Z.ml.go(f, Z.ml.read(_, a, b, k)) == R : Z.Lz & U32}
          %Equal.sym(Z.Lz & U32, Z.lz.at(L, bk), (L, pk(s, bk)), at_eq(s, h, p, bk)) : {Z.ml.go(f, Z.ml.cmp(_, a, b, k, pk(s, ak))) == R : Z.Lz & U32}
          ml_eq(f, s, h, p, a, b, (k + 1 : U32), U32.is_eq(pk(s, ak), pk(s, bk)))
        case False{}:
          {==}

# ---- the chain walk

type ChM is Data:
  ChM{x: Hp, i: U32, c: U32, max: U32, blen: U32, bdist: U32, go: Bool}

def chr(+s: Tree.Tree<U32>, st: ChM) -> Z.Ch:
  match st:
    case ChM{x, +i, +c, +max, +blen, +bdist, go}:
      Z.Ch{lzh(s, x), i, c, max, blen, bdist, go}

# One candidate q compared, len bytes long: keep the longer match and follow q's link.
def mbest(+x: Hp, +i: U32, +q: U32, +max: U32, +blen: U32, +bdist: U32, +len: U32) -> ChM:
  match x:
    case Hp{+h, +p}:
      +more = U32.is_lt(blen, len)
      +bl = Bool.pick(U32, more, len, blen)
      +c2 = Tree.read(U32, p, U32.and(q, 32767))
      ChM{Hp{h, p}, i, c2, max, bl, Bool.pick(U32, more, (i - q : U32), bdist), Z.ch.ok(i, c2, max, bl)}

def probe(+s: Tree.Tree<U32>, +i: U32, +q: U32, +max: U32, +blen: U32) -> Nat:
  Bool.pick(Nat, U32.is_eq(pk(s, (i + blen : U32)), pk(s, (q + blen : U32))), Z.bits(max), 0n)

def probe_eq(+s: Tree.Tree<U32>, +h: Tree.Tree<U32>, +p: Tree.Tree<U32>, +i: U32, +q: U32, +max: U32, +blen: U32) -> {Z.ch.read(Z.lz.at(lzr(s, h, p), (i + blen : U32)), i, q, max, blen) == (lzr(s, h, p), mml(probe(s, i, q, max, blen), s, i, q, 0, True{})) : Z.Lz & U32}:
  -L : Z.Lz = lzr(s, h, p)
  +a = (i + blen : U32)
  +b = (q + blen : U32)
  +k = probe(s, i, q, max, blen)
  -R : Z.Lz & U32 = (L, mml(k, s, i, q, 0, True{}))
  %Equal.sym(Z.Lz & U32, Z.lz.at(L, a), (L, pk(s, a)), at_eq(s, h, p, a)) : {Z.ch.read(_, i, q, max, blen) == R : Z.Lz & U32}
  %Equal.sym(Z.Lz & U32, Z.lz.at(L, b), (L, pk(s, b)), at_eq(s, h, p, b)) : {Z.ch.test(_, pk(s, a), i, q, max) == R : Z.Lz & U32}
  ml_eq(k, s, h, p, i, q, 0, True{})

def mch(fuel: Nat, +s: Tree.Tree<U32>, st: ChM) -> ChM:
  match fuel:
    case 0n:
      st
    case 1n+f:
      match st:
        case ChM{+x, +i, +c, +max, +blen, +bdist, go}:
          match go:
            case True{}:
              +q = (c - 1 : U32)
              mch(f, s, mbest(x, i, q, max, blen, bdist, mml(probe(s, i, q, max, blen), s, i, q, 0, True{})))
            case False{}:
              ChM{x, i, c, max, blen, bdist, False{}}

def ch_eq(fuel: Nat, +s: Tree.Tree<U32>, st: ChM) -> {Z.ch.go(fuel, chr(s, st)) == chr(s, mch(fuel, s, st)) : Z.Ch}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      match st:
        case ChM{x, +i, +c, +max, +blen, +bdist, go}:
          match x:
            case Hp{+h, +p}:
              match go:
                case True{}:
                  +q = (c - 1 : U32)
                  +len = mml(probe(s, i, q, max, blen), s, i, q, 0, True{})
                  +more = U32.is_lt(blen, len)
                  +bl = Bool.pick(U32, more, len, blen)
                  +bd = Bool.pick(U32, more, (i - q : U32), bdist)
                  -RHS : Z.Ch = chr(s, mch(f, s, mbest(Hp{h, p}, i, q, max, blen, bdist, len)))
                  %Equal.sym(Z.Lz & U32, Z.ch.read(Z.lz.at(lzr(s, h, p), (i + blen : U32)), i, q, max, blen), (lzr(s, h, p), len), probe_eq(s, h, p, i, q, max, blen)) : {Z.ch.go(f, Z.ch.best(_, i, q, max, blen, bdist)) == RHS : Z.Ch}
                  %Tree.tree_get(U32, p, U32.and(q, 32767)) : {Z.ch.go(f, Z.ch.next(_, Tree.reify(U32, s), Tree.reify(U32, h), i, max, bl, bd)) == RHS : Z.Ch}
                  ch_eq(f, s, mbest(Hp{h, p}, i, q, max, blen, bdist, len))
                case False{}:
                  {==}

# ---- insertions inside a match

def m.ins.one(ok: Bool, +s: Tree.Tree<U32>, x: Hp, +j: U32) -> Hp:
  match ok:
    case True{}:
      match x:
        case Hp{+h, +p}:
          Hp{mih(s, h, j), mip(s, h, p, j)}
    case False{}:
      x

def ins_one_eq(ok: Bool, +s: Tree.Tree<U32>, +x: Hp, +j: U32) -> {Z.ins.one(ok, lzh(s, x), j) == lzh(s, m.ins.one(ok, s, x, j)) : Z.Lz}:
  match ok:
    case True{}:
      match x:
        case Hp{+h, +p}:
          %Equal.sym(Z.Lz & U32, Z.lz.insert(lzr(s, h, p), j), (lzr(s, mih(s, h, j), mip(s, h, p, j)), mold(s, h, j)), ins_eq(s, h, p, j)) : {Z.lz.drop(_) == lzr(s, mih(s, h, j), mip(s, h, p, j)) : Z.Lz}
          {==}
    case False{}:
      {==}

def m.ins.go(k: Nat, +s: Tree.Tree<U32>, +x: Hp, +j: U32, +n: U32) -> Hp:
  match k:
    case 0n:
      x
    case 1n+f:
      m.ins.go(f, s, m.ins.one(U32.is_le((j + 3 : U32), n), s, x, j), (j + 1 : U32), n)

def ins_go_eq(k: Nat, +s: Tree.Tree<U32>, +x: Hp, +j: U32, +n: U32) -> {Z.ins.go(k, lzh(s, x), j, n) == lzh(s, m.ins.go(k, s, x, j, n)) : Z.Lz}:
  match k:
    case 0n:
      {==}
    case 1n+f:
      +ok = U32.is_le((j + 3 : U32), n)
      %Equal.sym(Z.Lz, Z.ins.one(ok, lzh(s, x), j), lzh(s, m.ins.one(ok, s, x, j)), ins_one_eq(ok, s, x, j)) : {Z.ins.go(f, _, (j + 1 : U32), n) == lzh(s, m.ins.go(f, s, m.ins.one(ok, s, x, j), (j + 1 : U32), n)) : Z.Lz}
      ins_go_eq(f, s, m.ins.one(ok, s, x, j), (j + 1 : U32), n)

# ---- es.go as a pure model

type EsM is Data:
  EsM{x: Hp, tokens: List<&2, Encode.Token>, i: U32, n: U32, more: Bool, len: U32, dist: U32}

def esr(+s: Tree.Tree<U32>, st: EsM) -> Z.Es:
  match st:
    case EsM{x, tokens, +i, +n, more, +len, +dist}:
      Z.Es{lzh(s, x), tokens, i, n, more, len, dist}

def m.lit(+s: Tree.Tree<U32>, +x: Hp, tokens: List<&2, Encode.Token>, +i: U32, +n: U32) -> EsM:
  +j = (i + 1 : U32)
  EsM{x, Con{Encode.Lit{pk(s, i)}, tokens}, j, n, U32.is_lt(j, n), 0, 0}

def lit_eq(+s: Tree.Tree<U32>, +x: Hp, +tokens: List<&2, Encode.Token>, +i: U32, +n: U32) -> {Z.es.lit(lzh(s, x), tokens, i, n) == esr(s, m.lit(s, x, tokens, i, n)) : Z.Es}:
  match x:
    case Hp{+h, +p}:
      %Equal.sym(Z.Lz & U32, Z.lz.at(lzr(s, h, p), i), (lzr(s, h, p), pk(s, i)), at_eq(s, h, p, i)) : {Z.es.lit.of(_, tokens, i, n) == esr(s, m.lit(s, Hp{h, p}, tokens, i, n)) : Z.Es}
      {==}

def tok(+blen: U32, +bdist: U32) -> Encode.Token:
  Z.es.copy(blen, bdist, Z.cx.length(blen), Z.cx.distance(bdist))

def m.emit(hit: Bool, +s: Tree.Tree<U32>, +x: Hp, tokens: List<&2, Encode.Token>, +i: U32, +n: U32, +blen: U32, +bdist: U32) -> EsM:
  match hit:
    case True{}:
      +j = (i + blen : U32)
      EsM{m.ins.go(Z.bits((blen - 1 : U32)), s, x, (i + 1 : U32), n), Con{tok(blen, bdist), tokens}, j, n, U32.is_lt(j, n), 0, 0}
    case False{}:
      m.lit(s, x, tokens, i, n)

def emit_eq(hit: Bool, +s: Tree.Tree<U32>, +x: Hp, +tokens: List<&2, Encode.Token>, +i: U32, +n: U32, +blen: U32, +bdist: U32) -> {Z.es.emit(hit, lzh(s, x), tokens, i, n, blen, bdist) == esr(s, m.emit(hit, s, x, tokens, i, n, blen, bdist)) : Z.Es}:
  match hit:
    case True{}:
      +k = Z.bits((blen - 1 : U32))
      +j = (i + blen : U32)
      %Equal.sym(Z.Lz, Z.ins.go(k, lzh(s, x), (i + 1 : U32), n), lzh(s, m.ins.go(k, s, x, (i + 1 : U32), n)), ins_go_eq(k, s, x, (i + 1 : U32), n)) : {Z.Es{_, Con{tok(blen, bdist), tokens}, j, n, U32.is_lt(j, n), 0, 0} == esr(s, m.emit(True{}, s, x, tokens, i, n, blen, bdist)) : Z.Es}
      {==}
    case False{}:
      lit_eq(s, x, tokens, i, n)

def m.remember(st: EsM, +len: U32, +dist: U32) -> EsM:
  match st:
    case EsM{x, tokens, i, n, more, a, b}:
      EsM{x, tokens, i, n, more, len, dist}

def m.lazy.emit(keep: Bool, +s: Tree.Tree<U32>, +x: Hp, tokens: List<&2, Encode.Token>, +i: U32, +n: U32, +blen: U32, +bdist: U32, +next: U32, +dist: U32) -> EsM:
  match keep:
    case True{}:
      m.emit(True{}, s, x, tokens, i, n, blen, bdist)
    case False{}:
      m.remember(m.lit(s, x, tokens, i, n), next, dist)

def lazy_emit_eq(keep: Bool, +s: Tree.Tree<U32>, +x: Hp, +tokens: List<&2, Encode.Token>, +i: U32, +n: U32, +blen: U32, +bdist: U32, +next: U32, +dist: U32) -> {Z.es.lazy.emit(keep, lzh(s, x), tokens, i, n, blen, bdist, next, dist) == esr(s, m.lazy.emit(keep, s, x, tokens, i, n, blen, bdist, next, dist)) : Z.Es}:
  match keep:
    case True{}:
      emit_eq(True{}, s, x, tokens, i, n, blen, bdist)
    case False{}:
      %Equal.sym(Z.Es, Z.es.lit(lzh(s, x), tokens, i, n), esr(s, m.lit(s, x, tokens, i, n)), lit_eq(s, x, tokens, i, n)) : {Z.es.remember(_, next, dist) == esr(s, m.lazy.emit(False{}, s, x, tokens, i, n, blen, bdist, next, dist)) : Z.Es}
      {==}

def m.lazy.pick(st: ChM, +s: Tree.Tree<U32>, tokens: List<&2, Encode.Token>, +i: U32, +n: U32, +blen: U32, +bdist: U32) -> EsM:
  match st:
    case ChM{+x, j, c, max, +next, +d, go}:
      m.lazy.emit(U32.is_le(next, blen), s, x, tokens, i, n, blen, bdist, next, d)

def lazy_pick_eq(+st: ChM, +s: Tree.Tree<U32>, +tokens: List<&2, Encode.Token>, +i: U32, +n: U32, +blen: U32, +bdist: U32) -> {Z.es.lazy.pick(chr(s, st), tokens, i, n, blen, bdist) == esr(s, m.lazy.pick(st, s, tokens, i, n, blen, bdist)) : Z.Es}:
  match st:
    case ChM{+x, +j, +c, +max, +next, +d, +go}:
      lazy_emit_eq(U32.is_le(next, blen), s, x, tokens, i, n, blen, bdist, next, d)

def room(+n: U32, +j: U32) -> U32:
  +r = (n - j : U32)
  Bool.pick(U32, U32.is_lt(r, 258), r, 258)

def m.lazy(ok: Bool, +s: Tree.Tree<U32>, +x: Hp, tokens: List<&2, Encode.Token>, +i: U32, +n: U32, +blen: U32, +bdist: U32) -> EsM:
  match ok:
    case True{}:
      match x:
        case Hp{+h, +p}:
          +j = (i + 1 : U32)
          +c = Tree.read(U32, h, mh(s, j))
          +max = room(n, j)
          m.lazy.pick(mch(32n, s, ChM{Hp{h, p}, j, c, max, 0, 0, Z.ch.ok(j, c, max, 0)}), s, tokens, i, n, blen, bdist)
    case False{}:
      m.emit(U32.is_le(3, blen), s, x, tokens, i, n, blen, bdist)

def lazy_eq(ok: Bool, +s: Tree.Tree<U32>, +x: Hp, +tokens: List<&2, Encode.Token>, +i: U32, +n: U32, +blen: U32, +bdist: U32) -> {Z.es.lazy(ok, lzh(s, x), tokens, i, n, blen, bdist) == esr(s, m.lazy(ok, s, x, tokens, i, n, blen, bdist)) : Z.Es}:
  match ok:
    case True{}:
      match x:
        case Hp{+h, +p}:
          +j = (i + 1 : U32)
          +hh = mh(s, j)
          +c = Tree.read(U32, h, hh)
          +max = room(n, j)
          +C0 : ChM = ChM{Hp{h, p}, j, c, max, 0, 0, Z.ch.ok(j, c, max, 0)}
          -RHS : Z.Es = esr(s, m.lazy(True{}, s, Hp{h, p}, tokens, i, n, blen, bdist))
          %Equal.sym(Z.Lz & U32, Z.lz.hash(lzr(s, h, p), j), (lzr(s, h, p), hh), hash_eq(s, h, p, j)) : {Z.es.lazy.hash(_, tokens, i, n, blen, bdist) == RHS : Z.Es}
          %Tree.tree_get(U32, h, hh) : {Z.es.lazy.chain(_, Tree.reify(U32, s), Tree.reify(U32, p), tokens, i, n, blen, bdist) == RHS : Z.Es}
          %Equal.sym(Z.Ch, Z.ch.go(32n, chr(s, C0)), chr(s, mch(32n, s, C0)), ch_eq(32n, s, C0)) : {Z.es.lazy.pick(_, tokens, i, n, blen, bdist) == RHS : Z.Es}
          lazy_pick_eq(mch(32n, s, C0), s, tokens, i, n, blen, bdist)
    case False{}:
      emit_eq(U32.is_le(3, blen), s, x, tokens, i, n, blen, bdist)

# es.lazy's gate: a match worth a lazy look, with bytes left to look at.
def gate(+i: U32, +n: U32, +blen: U32) -> Bool:
  Bool.and(U32.is_le(3, blen), Bool.and(U32.is_lt(blen, 258), U32.is_le((i + 4 : U32), n)))

def m.pick(st: ChM, +s: Tree.Tree<U32>, tokens: List<&2, Encode.Token>, +n: U32) -> EsM:
  match st:
    case ChM{+x, +i, c, max, +blen, +bdist, go}:
      m.lazy(gate(i, n, blen), s, x, tokens, i, n, blen, bdist)

def pick_eq(+st: ChM, +s: Tree.Tree<U32>, +tokens: List<&2, Encode.Token>, +n: U32) -> {Z.es.pick(chr(s, st), tokens, n) == esr(s, m.pick(st, s, tokens, n)) : Z.Es}:
  match st:
    case ChM{+x, +i, +c, +max, +blen, +bdist, +go}:
      lazy_eq(gate(i, n, blen), s, x, tokens, i, n, blen, bdist)

def ch0(+x: Hp, +i: U32, +c: U32, +n: U32) -> ChM:
  +max = room(n, i)
  ChM{x, i, c, max, 0, 0, Z.ch.ok(i, c, max, 0)}

def m.chain(+s: Tree.Tree<U32>, +x: Hp, +c: U32, tokens: List<&2, Encode.Token>, +i: U32, +n: U32) -> EsM:
  m.pick(mch(32n, s, ch0(x, i, c, n)), s, tokens, n)

def chain_eq(+s: Tree.Tree<U32>, +x: Hp, +c: U32, +tokens: List<&2, Encode.Token>, +i: U32, +n: U32) -> {Z.es.chain((lzh(s, x), c), tokens, i, n) == esr(s, m.chain(s, x, c, tokens, i, n)) : Z.Es}:
  +C0 = ch0(x, i, c, n)
  %Equal.sym(Z.Ch, Z.ch.go(32n, chr(s, C0)), chr(s, mch(32n, s, C0)), ch_eq(32n, s, C0)) : {Z.es.pick(_, tokens, n) == esr(s, m.chain(s, x, c, tokens, i, n)) : Z.Es}
  pick_eq(mch(32n, s, C0), s, tokens, n)

def mold.x(+s: Tree.Tree<U32>, x: Hp, +i: U32) -> U32:
  match x:
    case Hp{+h, p}:
      mold(s, h, i)

def m.cached(hit: Bool, +s: Tree.Tree<U32>, +x: Hp, tokens: List<&2, Encode.Token>, +i: U32, +n: U32, +len: U32, +dist: U32) -> EsM:
  match hit:
    case True{}:
      m.pick(ChM{m.ins.one(True{}, s, x, i), i, 0, 0, len, dist, False{}}, s, tokens, n)
    case False{}:
      m.chain(s, m.ins.one(True{}, s, x, i), mold.x(s, x, i), tokens, i, n)

def cached_eq(hit: Bool, +s: Tree.Tree<U32>, +x: Hp, +tokens: List<&2, Encode.Token>, +i: U32, +n: U32, +len: U32, +dist: U32) -> {Z.es.cached(hit, lzh(s, x), tokens, i, n, len, dist) == esr(s, m.cached(hit, s, x, tokens, i, n, len, dist)) : Z.Es}:
  match hit:
    case True{}:
      match x:
        case Hp{+h, +p}:
          +x1 : Hp = Hp{mih(s, h, i), mip(s, h, p, i)}
          -RHS : Z.Es = esr(s, m.cached(True{}, s, Hp{h, p}, tokens, i, n, len, dist))
          %Equal.sym(Z.Lz & U32, Z.lz.insert(lzr(s, h, p), i), (lzh(s, x1), mold(s, h, i)), ins_eq(s, h, p, i)) : {Z.es.pick(Z.Ch{Z.lz.drop(_), i, 0, 0, len, dist, False{}}, tokens, n) == RHS : Z.Es}
          pick_eq(ChM{x1, i, 0, 0, len, dist, False{}}, s, tokens, n)
    case False{}:
      match x:
        case Hp{+h, +p}:
          +x1 : Hp = Hp{mih(s, h, i), mip(s, h, p, i)}
          -RHS : Z.Es = esr(s, m.cached(False{}, s, Hp{h, p}, tokens, i, n, len, dist))
          %Equal.sym(Z.Lz & U32, Z.lz.insert(lzr(s, h, p), i), (lzh(s, x1), mold(s, h, i)), ins_eq(s, h, p, i)) : {Z.es.chain(_, tokens, i, n) == RHS : Z.Es}
          chain_eq(s, x1, mold(s, h, i), tokens, i, n)

def m.find(short: Bool, +s: Tree.Tree<U32>, +x: Hp, tokens: List<&2, Encode.Token>, +i: U32, +n: U32, +len: U32, +dist: U32) -> EsM:
  match short:
    case True{}:
      m.lit(s, x, tokens, i, n)
    case False{}:
      m.cached(U32.is_le(3, len), s, x, tokens, i, n, len, dist)

def find_eq(short: Bool, +s: Tree.Tree<U32>, +x: Hp, +tokens: List<&2, Encode.Token>, +i: U32, +n: U32, +len: U32, +dist: U32) -> {Z.es.find(short, lzh(s, x), tokens, i, n, len, dist) == esr(s, m.find(short, s, x, tokens, i, n, len, dist)) : Z.Es}:
  match short:
    case True{}:
      lit_eq(s, x, tokens, i, n)
    case False{}:
      cached_eq(U32.is_le(3, len), s, x, tokens, i, n, len, dist)

def m.go(fuel: Nat, +s: Tree.Tree<U32>, st: EsM) -> EsM:
  match fuel:
    case 0n:
      st
    case 1n+f:
      match st:
        case EsM{+x, tokens, +i, +n, more, +len, +dist}:
          match more:
            case True{}:
              m.go(f, s, m.find(U32.is_lt((n - i : U32), 3), s, x, tokens, i, n, len, dist))
            case False{}:
              EsM{x, tokens, i, n, False{}, len, dist}

def go_eq(fuel: Nat, +s: Tree.Tree<U32>, +st: EsM) -> {Z.es.go(fuel, esr(s, st)) == esr(s, m.go(fuel, s, st)) : Z.Es}:
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      match st:
        case EsM{+x, +tokens, +i, +n, +more, +len, +dist}:
          match more:
            case True{}:
              +sh = U32.is_lt((n - i : U32), 3)
              %Equal.sym(Z.Es, Z.es.find(sh, lzh(s, x), tokens, i, n, len, dist), esr(s, m.find(sh, s, x, tokens, i, n, len, dist)), find_eq(sh, s, x, tokens, i, n, len, dist)) : {Z.es.go(f, _) == esr(s, m.go(f, s, m.find(sh, s, x, tokens, i, n, len, dist))) : Z.Es}
              go_eq(f, s, m.find(sh, s, x, tokens, i, n, len, dist))
            case False{}:
              {==}
