import Base
import ./zlib.bend as Z
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./writer-proof.bend as W
import ./reader-proof.bend as R
import ./tok-proof.bend as T
import ./out-proof.bend as O
import ./stream-proof.bend as S
import ./stream-position-proof.bend as SP
import ./rt-proof.bend as RT
import ./roundtrip-proof.bend as Round
import ../lemmas/array.bend as Tree
import ../bits/position-proof.bend as P
import ../bytes/bytes.bend as LB
import ./match-proof.bend as Input
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as N

def align_inv(+t: Tree.Tree<U32>, +dep: U32, +s: List<&2, Bool>, +h: W.WInv<t, dep, s>) -> W.WInv<t, dep, B.pad(P.rounded(B.len(s)), s)>:
  match h:
    case W.WInv{+hb, +hd, +hl, +e}:
      +p = B.len(s)
      +c = TB.cap(U32.to_nat(dep))
      +a = P.rounded(p)
      +ha : N.le(a, c) = P.le_right_rw(a, c, P.rounded(c), Equal.sym(Nat, P.rounded(c), c, Round.cap_rounded(U32.to_nat(dep))), Round.rounded_le(p, c, hl))
      +el = B.len_pad(a, s)
      +ep = B.pad_pad_short(c, a, s, P.rounded_lower(p))
      W.WInv{hb, hd, P.le_left_rw(B.len(B.pad(a, s)), a, c, el, ha), Equal.trans(List<&2, Bool>, TB.tb(t), B.pad(c, s), B.pad(c, B.pad(a, s)), e, Equal.sym(List<&2, Bool>, B.pad(c, B.pad(a, s)), B.pad(c, s), ep))}

def align(-w: Bits.Writer, +s: List<&2, Bool>, h: W.WS(w, s)) -> W.WS(Bits.Writer.align(w), B.pad(P.rounded(B.len(s)), s)):
  match h:
    case Tuple{+t, Tuple{+dep, Tuple{e, +inv}}}:
      +p = B.len(s)
      (t, dep, (%Equal.sym(Bits.Writer, w, Bits.Writer{Tree.reify(U32, t), dep, p, False{}}, e) : {Bits.Writer.align(_) == Bits.Writer{Tree.reify(U32, t), dep, B.len(B.pad(P.rounded(p), s)), False{}} : Bits.Writer}; %Equal.sym(Nat, B.len(B.pad(P.rounded(p), s)), P.rounded(p), B.len_pad(P.rounded(p), s)) : {Bits.Writer.align(Bits.Writer{Tree.reify(U32, t), dep, p, False{}}) == Bits.Writer{Tree.reify(U32, t), dep, _, False{}} : Bits.Writer}; {==}), align_inv(t, dep, s, inv))

def nbits(+bytes: U32) -> Nat:
  Nat.mul(U32.to_nat(bytes), 8n)

def finish_len(+len: U32) -> {U32.from_nat(Nat.div(nbits(len), 8n)) == len : U32}:
  +n = U32.to_nat(len)
  +a = Nat.div(nbits(len), 8n)
  +b = Nat.div(Nat.mul(8n, n), 8n)
  +e = Equal.trans(Nat, a, b, n, Equal.cong(Nat, Nat, x => Nat.div(x, 8n), nbits(len), Nat.mul(8n, n), N.mul_comm(n, 8n)), N.mul_div_cancel_left(n, 7n))
  Equal.trans(U32, U32.from_nat(a), U32.from_nat(n), len, Equal.cong(Nat, U32, U32.from_nat, a, n, e), Lemmas.u32_from_to_nat(len))

def read_field(+d: Nat, +t: Tree.Tree<U32>, +len: U32, +at: U32, +n: U32, +v: U32, +r: List<&2, Bool>, +hb: TB.Bal(d, t), +hd: N.lt(d, 31n), +ht: N.le(nbits(len), TB.cap(d)), +hn: N.le(U32.to_nat(n), 32n), +vw: T.View(t, nbits(len), nbits(at), B.app(T.field(n, v), r))) -> {Z.wrap.read(Bytes.Bytes{len, Tree.reify(U32, t)}, at, n) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{B.u32of(T.field(n, v))}) : Bytes.Bytes & Maybe<&2, U32>}:
  +p = nbits(at)
  +total = nbits(len)
  +k = U32.to_nat(n)
  +en = T.len_field(n, v, hn)
  +hpn = T.le_app_left(T.field(n, v), r, k, en, p, total, T.view_bound(t, total, p, B.app(T.field(n, v), r), vw))
  +v0 = R.bits_at(t, p, n)
  +eq = R.rd_lsb(d, t, total, p, None{}, n, Unit{}, hb, hd, hn, hpn, ht)
  +value = Equal.cong(List<&2, Bool>, U32, B.u32of, B.tk(k, B.dp(p, TB.tb(t))), T.field(n, v), T.view_head(t, total, p, T.field(n, v), r, k, en, vw))
  -src : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, t)}
  -a : Bits.Reader & Maybe<&2, U32> = Bits.Reader.lsb(R.rd(t, total, p, None{}), n)
  -b : Bits.Reader & Maybe<&2, U32> = (R.rd(t, total, Nat.add(p, k), Some{False{}}), Some{v0})
  Equal.trans(Bytes.Bytes & Maybe<&2, U32>, Z.wrap.read.back(len, a), (src, Some{v0}), (src, Some{B.u32of(T.field(n, v))}), Equal.cong(Bits.Reader & Maybe<&2, U32>, Bytes.Bytes & Maybe<&2, U32>, x => Z.wrap.read.back(len, x), a, b, eq), Equal.cong(U32, Bytes.Bytes & Maybe<&2, U32>, x => (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{x}), v0, B.u32of(T.field(n, v)), value))

def word_field(+v: U32) -> {B.u32of(T.field(32, v)) == v : U32}:
  +x = B.ub(v)
  +e : {T.field(32, v) == x : List<&2, Bool>} = Equal.trans(List<&2, Bool>, B.tk(32n, x), B.tk(B.len(x), x), x, Equal.cong(Nat, List<&2, Bool>, k => B.tk(k, x), 32n, B.len(x), Equal.sym(Nat, B.len(x), 32n, B.len_ub(v))), B.tk_full(x))
  Equal.trans(U32, B.u32of(T.field(32, v)), B.u32of(x), v, Equal.cong(List<&2, Bool>, U32, B.u32of, T.field(32, v), x, e), B.u32of_ub(v))

def read_word(+d: Nat, +t: Tree.Tree<U32>, +len: U32, +at: U32, +v: U32, +r: List<&2, Bool>, +hb: TB.Bal(d, t), +hd: N.lt(d, 31n), +ht: N.le(nbits(len), TB.cap(d)), +vw: T.View(t, nbits(len), nbits(at), B.app(T.field(32, v), r))) -> {Z.wrap.read(Bytes.Bytes{len, Tree.reify(U32, t)}, at, 32) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{v}) : Bytes.Bytes & Maybe<&2, U32>}:
  -src : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, t)}
  +a = B.u32of(T.field(32, v))
  Equal.trans(Bytes.Bytes & Maybe<&2, U32>, Z.wrap.read(src, at, 32), (src, Some{a}), (src, Some{v}), read_field(d, t, len, at, 32, v, r, hb, hd, ht, {==}, vw), Equal.cong(U32, Bytes.Bytes & Maybe<&2, U32>, x => (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{x}), a, v, word_field(v)))

def finish_at(+tt: Tree.Tree<U32>, +len: U32, +end: Nat, +h: N.le(end, nbits(len)), -o: Z.Out) -> {Z.inf.fin(S.brf(tt, nbits(len), end), o) == Some{Z.Inflated{Z.out.bytes(o), Bytes.Bytes{len, Tree.reify(U32, tt)}, Bits.pos.bytes(end)}} : Maybe<&1, Z.Inflated>}:
  %Equal.sym(U32, U32.from_nat(Nat.div(nbits(len), 8n)), len, finish_len(len)) : {Some{Z.Inflated{Z.out.bytes(o), Bytes.Bytes{_, Tree.reify(U32, tt)}, Bits.pos.bytes(Nat.sub(nbits(len), Nat.sub(nbits(len), end)))}} == Some{Z.Inflated{Z.out.bytes(o), Bytes.Bytes{len, Tree.reify(U32, tt)}, Bits.pos.bytes(end)}} : Maybe<&1, Z.Inflated>}
  %Equal.sym(Nat, Nat.sub(nbits(len), Nat.sub(nbits(len), end)), end, N.sub_sub_self(nbits(len), end, h)) : {Some{Z.Inflated{Z.out.bytes(o), Bytes.Bytes{len, Tree.reify(U32, tt)}, Bits.pos.bytes(_)}} == Some{Z.Inflated{Z.out.bytes(o), Bytes.Bytes{len, Tree.reify(U32, tt)}, Bits.pos.bytes(end)}} : Maybe<&1, Z.Inflated>}
  {==}

def result_at(+tt: Tree.Tree<U32>, +len: U32, +end: Nat, +h: N.le(end, nbits(len)), +f: Nat, -state: Z.Is, -out: Z.Out, -Q: Type, r: {state == Z.inf.go(f, Z.Is{S.brf(tt, nbits(len), end), out, Z.MoDone{}, True{}}) : Z.Is} & Q) -> {Z.inf.result(state) == Some{Z.Inflated{Z.out.bytes(out), Bytes.Bytes{len, Tree.reify(U32, tt)}, Bits.pos.bytes(end)}} : Maybe<&1, Z.Inflated>} & Q:
  match r:
    case Tuple{e, q}:
      -br = S.brf(tt, nbits(len), end)
      -done : Z.Is = Z.Is{br, out, Z.MoDone{}, True{}}
      ((%Equal.sym(Z.Is, state, Z.inf.go(f, done), e) : {Z.inf.result(_) == Some{Z.Inflated{Z.out.bytes(out), Bytes.Bytes{len, Tree.reify(U32, tt)}, Bits.pos.bytes(end)}} : Maybe<&1, Z.Inflated>}
        %Equal.sym(Z.Is, Z.inf.go(f, done), done, Round.go_done(f, br, out, True{})) : {Z.inf.result(_) == Some{Z.Inflated{Z.out.bytes(out), Bytes.Bytes{len, Tree.reify(U32, tt)}, Bits.pos.bytes(end)}} : Maybe<&1, Z.Inflated>}
        finish_at(tt, len, end, h, out)), q)

def fuel(+len: U32, +at: U32) -> Nat:
  Nat.add(nbits((len - at : U32)), 8n)

def out0() -> Z.Out:
  Z.Out{Array.new(U32, 0n, 0), 0, 0}

def At(+t: List<&2, S.Blk>, +b: S.Blk, +tt: Tree.Tree<U32>, +len: U32, +at: U32) -> Type:
  {Z.inflate.at(Bytes.Bytes{len, Tree.reify(U32, tt)}, at) == Some{Z.Inflated{Z.out.bytes(S.srun(t, b, out0())), Bytes.Bytes{len, Tree.reify(U32, tt)}, Bits.pos.bytes(Nat.add(nbits(at), B.len(S.sbits(t, b, Nil{}))))}} : Maybe<&1, Z.Inflated>} & O.Pre(S.srun(t, b, out0()), S.sexp(t, b, SNil{}), S.swnt(t, b, 0)) & {U32.to_nat(S.swnt(t, b, 0)) == String.length(S.sexp(t, b, SNil{})) : Nat}

# The same decoder, entered after an arbitrary byte prefix and allowed to leave a trailer unread.
def dec_at(+t: List<&2, S.Blk>, +b: S.Blk, +tt: Tree.Tree<U32>, +d: Nat, +len: U32, +at: U32, +rest: List<&2, Bool>, +hb: TB.Bal(d, tt), +hd: N.lt(d, 31n), +htc: N.le(nbits(len), TB.cap(d)), +vw: T.View(tt, nbits(len), nbits(at), S.sbits(t, b, rest)), +hat: {U32.is_le(at, len) == True{} : Bool}, +hf: N.le(RT.lfuel(Con{b, t}), fuel(len, at)), +hok: S.AllOk(t, b, SNil{}), +limit: Nat, +hn: N.lt(Nat.add(String.length(S.sexp(t, b, SNil{})), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: N.le(limit, Lemmas.pow2(n32))) -> At(t, b, tt, len, at):
  +p = nbits(at)
  +total = nbits(len)
  +end = S.spos(t, b, p)
  +ep = SP.consumed(t, b, p, SNil{}, hok)
  +er = SP.stream(t, b, p, rest, SNil{}, hok)
  +hB : N.le(Nat.add(p, B.len(S.sbits(t, b, rest))), total) = T.view_bound(tt, total, p, S.sbits(t, b, rest), vw)
  +hE : N.le(end, total) = N.le_trans(end, Nat.add(end, B.len(rest)), total, N.le_add_right(end, B.len(rest)), (%Equal.sym(Nat, Nat.add(end, B.len(rest)), Nat.add(p, B.len(S.sbits(t, b, rest))), er) : N.le(_, total); hB))
  +F = RT.lfuel(Con{b, t})
  +f = Nat.sub(fuel(len, at), F)
  +ef : {S.sfuel(t, b, f) == fuel(len, at) : Nat} = Equal.trans(Nat, S.sfuel(t, b, f), Nat.add(F, f), fuel(len, at), Round.lfuel_s(t, b, f), N.add_sub_of_le(F, fuel(len, at), hf))
  -X = out0()
  -I : Z.Is = Z.Is{R.br(tt, total, p, None{}), X, Z.MoHead{}, False{}}
  -Q : Type = O.Pre(S.srun(t, b, X), S.sexp(t, b, SNil{}), S.swnt(t, b, 0)) & {U32.to_nat(S.swnt(t, b, 0)) == String.length(S.sexp(t, b, SNil{})) : Nat}
  %Equal.sym(Bool, U32.is_le(at, len), True{}, hat) : {Z.inf.start(_, len, Tree.reify(U32, tt), at) == Some{Z.Inflated{Z.out.bytes(S.srun(t, b, X)), Bytes.Bytes{len, Tree.reify(U32, tt)}, Bits.pos.bytes(Nat.add(p, B.len(S.sbits(t, b, Nil{}))))}} : Maybe<&1, Z.Inflated>} & Q
  %ef : {Z.inf.result(Z.inf.go(_, I)) == Some{Z.Inflated{Z.out.bytes(S.srun(t, b, X)), Bytes.Bytes{len, Tree.reify(U32, tt)}, Bits.pos.bytes(Nat.add(p, B.len(S.sbits(t, b, Nil{}))))}} : Maybe<&1, Z.Inflated>} & Q
  %ep : {Z.inf.result(Z.inf.go(S.sfuel(t, b, f), I)) == Some{Z.Inflated{Z.out.bytes(S.srun(t, b, X)), Bytes.Bytes{len, Tree.reify(U32, tt)}, Bits.pos.bytes(_)}} : Maybe<&1, Z.Inflated>} & Q
  result_at(tt, len, end, hE, f, Z.inf.go(S.sfuel(t, b, f), I), S.srun(t, b, X), Q, S.str_eq(t, b, f, d, tt, total, p, None{}, rest, X, SNil{}, 0, False{}, Unit{}, hb, hd, htc, vw, hok, (O.pre_new(), {==}), limit, hn, n32, e32, hu))

type Written<-w: Bits.Writer, -x: List<&2, Bool>> is Type:
  Written{t: Tree.Tree<U32>, d: Nat, len: U32, ef: {Bits.Writer.finish(w) == Bytes.Bytes{len, Tree.reify(U32, t)} : Bytes.Bytes}, vw: T.View(t, nbits(len), 0n, x), hb: TB.Bal(d, t), hd: N.lt(d, 31n), ht: N.le(nbits(len), TB.cap(d)), et: {nbits(len) == P.rounded(B.len(x)) : Nat}}

def written_inv(-w: Bits.Writer, +x: List<&2, Bool>, +t: Tree.Tree<U32>, +dep: U32, +n35: Nat, +e35: {n35 == 35n : Nat}, +h: N.lt(Nat.add(B.len(x), 7n), Lemmas.pow2(n35)), e: {w == Bits.Writer{Tree.reify(U32, t), dep, B.len(x), False{}} : Bits.Writer}, +inv: W.WInv<t, dep, x>) -> Written<w, x>:
  match inv:
    case W.WInv{+hb, +hd, +hc, +et}:
      +d = U32.to_nat(dep)
      +c = TB.cap(d)
      +k = B.len(x)
      +len = Bits.pos.bytes(k)
      +en : {nbits(len) == P.rounded(k) : Nat} = P.finish_product(k, (%e35 : N.lt(Nat.add(k, 7n), Lemmas.pow2(_)); h))
      +hp = P.le_right_rw(k, nbits(len), P.rounded(k), en, P.rounded_lower(k))
      +hr = P.le_right_rw(P.rounded(k), c, P.rounded(c), Equal.sym(Nat, P.rounded(c), c, Round.cap_rounded(d)), Round.rounded_le(k, c, hc))
      +ht = P.le_left_rw(nbits(len), P.rounded(k), c, en, hr)
      +zs = B.zs(Nat.sub(c, k))
      +ez = Equal.trans(List<&2, Bool>, TB.tb(t), B.pad(c, x), B.app(x, zs), et, Round.pad_split(c, x, hc))
      Written{t, d, len, Equal.cong(Bits.Writer, Bytes.Bytes, Bits.Writer.finish, w, Bits.Writer{Tree.reify(U32, t), dep, k, False{}}, e), ((zs, ez), hp), hb, hd, ht, en}

def written(-w: Bits.Writer, +x: List<&2, Bool>, +n35: Nat, +e35: {n35 == 35n : Nat}, +h: N.lt(Nat.add(B.len(x), 7n), Lemmas.pow2(n35)), ws: W.WS(w, x)) -> Written<w, x>:
  match ws:
    case Tuple{+t, Tuple{+dep, Tuple{e, +inv}}}:
      written_inv(w, x, t, dep, n35, e35, h, e, inv)

def le_at(+a: U32, +z: U32, +h: N.le(nbits(a), nbits(z))) -> N.le(U32.to_nat(a), U32.to_nat(z)):
  +A = U32.to_nat(a)
  +Z0 = U32.to_nat(z)
  +lt = N.lt_of_le_of_lt(nbits(a), nbits(z), 8n+nbits(z), h, N.lt_add_of_pos_left(nbits(z), 7n))
  N.le_of_lt_succ(A, Z0, N.lt_of_mul_lt_mul_right(A, 1n+Z0, 8n, lt))

def fuel_ge(+len: U32, +at: U32, +n: Nat, +h: N.le(Nat.add(nbits(at), n), nbits(len))) -> N.le(n, fuel(len, at)):
  +p = nbits(at)
  +total = nbits(len)
  +ha = le_at(at, len, N.le_trans(p, Nat.add(p, n), total, N.le_add_right(p, n), h))
  +e1 = Lemmas.u32_sub_nat(len, at, ha)
  +sub = Nat.sub(U32.to_nat(len), U32.to_nat(at))
  +e2 = N.sub_mul(U32.to_nat(len), U32.to_nat(at), 8n)
  +eq = Equal.trans(Nat, nbits((len - at : U32)), Nat.mul(sub, 8n), Nat.sub(total, p), Equal.cong(Nat, Nat, x => Nat.mul(x, 8n), U32.to_nat((len - at : U32)), sub, e1), e2)
  N.le_trans(n, nbits((len - at : U32)), fuel(len, at), P.le_right_rw(n, nbits((len - at : U32)), Nat.sub(total, p), eq, B.le_sub_of_add_le(p, n, total, h)), N.le_add_right(nbits((len - at : U32)), 8n))

def some_bytes(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case Some{b}:
      b
    case None{}:
      Bytes.Bytes{0, Array.new(U32, 0n, 0)}

def exact_out(+n: U32, +s: Tree.Tree<U32>, +valid: {LB.canonical(LB.Bytes{n, Tree.reify(U32, s)}) == True{} : Bool}, +n32: Nat, +e32: {n32 == 32n : Nat}, +hn: N.lt(Nat.add(U32.to_nat(n), 3n), Lemmas.pow2(n32)), -out: Z.Out, +w: U32, p: Round.PackT(Some{Z.out.bytes(out)}, Input.pre(s, U32.to_nat(n)), w)) -> {Z.out.bytes(out) == Bytes.Bytes{n, Tree.reify(U32, s)} : Bytes.Bytes}:
  match p:
    case Tuple{+t, Tuple{+d, Tuple{+m, post}}}:
      Equal.cong(Maybe<&1, Bytes.Bytes>, Bytes.Bytes, some_bytes, Some{Z.out.bytes(out)}, Some{Bytes.Bytes{n, Tree.reify(U32, s)}}, Round.fin2(Some{Z.out.bytes(out)}, s, n, valid, n32, e32, hn, w, t, d, m, post))

def canonical_at(+t: List<&2, S.Blk>, +b: S.Blk, +tt: Tree.Tree<U32>, +len: U32, +off: U32, +n: U32, +s: Tree.Tree<U32>, +valid: {LB.canonical(LB.Bytes{n, Tree.reify(U32, s)}) == True{} : Bool}, +n32: Nat, +e32: {n32 == 32n : Nat}, +hn: N.lt(Nat.add(U32.to_nat(n), 3n), Lemmas.pow2(n32)), +ex: {S.sexp(t, b, SNil{}) == Input.pre(s, U32.to_nat(n)) : String}, r: At(t, b, tt, len, off)) -> {Z.inflate.at(Bytes.Bytes{len, Tree.reify(U32, tt)}, off) == Some{Z.Inflated{Bytes.Bytes{n, Tree.reify(U32, s)}, Bytes.Bytes{len, Tree.reify(U32, tt)}, Bits.pos.bytes(Nat.add(nbits(off), B.len(S.sbits(t, b, Nil{}))))}} : Maybe<&1, Z.Inflated>}:
  match r:
    case Tuple{e, p}:
      +at = Bits.pos.bytes(Nat.add(nbits(off), B.len(S.sbits(t, b, Nil{}))))
      +w = S.swnt(t, b, 0)
      -out : Z.Out = S.srun(t, b, out0())
      -in0 : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, tt)}
      -in1 : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, s)}
      -m : Maybe<&1, Bytes.Bytes> = Some{Z.out.bytes(out)}
      eo : {Z.out.bytes(out) == in1 : Bytes.Bytes} = exact_out(n, s, valid, n32, e32, hn, out, w, Round.pack2(m, m, out, S.sexp(t, b, SNil{}), Input.pre(s, U32.to_nat(n)), w, ex, {==}, {==}, p))
      Equal.trans(Maybe<&1, Z.Inflated>, Z.inflate.at(in0, off), Some{Z.Inflated{Z.out.bytes(out), in0, at}}, Some{Z.Inflated{in1, in0, at}}, e, Equal.cong(Bytes.Bytes, Maybe<&1, Z.Inflated>, x => Some{Z.Inflated{x, Bytes.Bytes{len, Tree.reify(U32, tt)}, at}}, Z.out.bytes(out), in1, eo))
