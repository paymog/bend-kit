import Base
import ./zlib.bend as Z
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./tok-proof.bend as T
import ./writer-proof.bend as W
import ./emit-proof.bend as Emit
import ./stream-proof.bend as S
import ./rt-proof.bend as RT
import ./len-proof.bend as LP
import ./roundtrip-proof.bend as Round
import ./framing-proof.bend as F
import ./match-proof.bend as Input
import ./lz-proof.bend as M
import ./distance-proof.bend as CX
import ./checksum-proof.bend as Checksum
import ../bytes/bytes.bend as LB
import ../bits/position-proof.bend as P
import ../bits/field-proof.bend as Field
import ../lemmas/array.bend as Tree
import bend-kit-hash@0.3.2.4/hash.bend as Hash
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

type Wrap is Data:
  Gzip{size: U32}
  Zlib{}

def header(f: Wrap) -> Bits.Writer:
  match f:
    case Gzip{_}:
      Bits.Writer.lsb(Bits.Writer.lsb(Bits.Writer.lsb(Bits.Writer.new(), 32, 559903), 32, 0), 16, 65280)
    case Zlib{}:
      Bits.Writer.lsb(Bits.Writer.new(), 16, 376)

def prefix(f: Wrap) -> List<&2, Bool>:
  match f:
    case Gzip{_}:
      B.app(T.field(32, 559903), B.app(T.field(32, 0), T.field(16, 65280)))
    case Zlib{}:
      T.field(16, 376)

def offset(f: Wrap) -> U32:
  match f:
    case Gzip{_}:
      10
    case Zlib{}:
      2

def prefix_len(f: Wrap) -> {B.len(prefix(f)) == F.nbits(offset(f)) : Nat}:
  match f:
    case Gzip{_}:
      {==}
    case Zlib{}:
      {==}

def footer(f: Wrap, +n: U32, +sum: U32) -> List<&2, Bool>:
  match f:
    case Gzip{+size}:
      B.app(T.field(32, sum), T.field(32, size))
    case Zlib{}:
      T.field(32, Bytes.bswap(sum))

def footer_size(f: Wrap) -> U32:
  match f:
    case Gzip{_}:
      8
    case Zlib{}:
      4

def footer_len(f: Wrap, +n: U32, +sum: U32) -> {B.len(footer(f, n, sum)) == F.nbits(footer_size(f)) : Nat}:
  match f:
    case Gzip{+size}:
      +a = T.field(32, sum)
      +b = T.field(32, size)
      Equal.trans(Nat, B.len(B.app(a, b)), Nat.add(B.len(a), B.len(b)), 64n, B.len_app(a, b), (%Equal.sym(Nat, B.len(a), 32n, T.len_field(32, sum, {==})) : {Nat.add(_, B.len(b)) == 64n : Nat}; %Equal.sym(Nat, B.len(b), 32n, T.len_field(32, size, {==})) : {Nat.add(32n, _) == 64n : Nat}; {==}))
    case Zlib{}:
      T.len_field(32, Bytes.bswap(sum), {==})

def end_write(f: Wrap, w: Bits.Writer, +n: U32, +sum: U32) -> Bits.Writer:
  match f:
    case Gzip{+size}:
      Bits.Writer.lsb(Bits.Writer.lsb(w, 32, sum), 32, size)
    case Zlib{}:
      Bits.Writer.lsb(w, 32, Bytes.bswap(sum))

def put(f: Wrap, b: Bytes.Bytes, +sum: U32) -> Bytes.Bytes:
  match f:
    case Gzip{+size}:
      Z.gz.put(b, sum, size)
    case Zlib{}:
      Z.zl.put((b, sum))

def small_room(+k: Nat, +n35: Nat, +e35: {n35 == 35n : Nat}, +h: N.lt(k, 128n)) -> N.lt(k, Lemmas.pow2(n35)):
  +eq : {Nat.add(28n, 7n) == n35 : Nat} = Equal.sym(Nat, n35, 35n, e35)
  N.lt_of_lt_of_le(k, 128n, Lemmas.pow2(n35), h, LP.le_pow(7n, n35, 28n, eq))

def header_ws(f: Wrap, +n35: Nat, +e35: {n35 == 35n : Nat}) -> W.WS(header(f), prefix(f)):
  match f:
    case Gzip{_}:
      +a = T.field(32, 559903)
      +b = T.field(32, 0)
      +c = T.field(16, 65280)
      -w0 = Bits.Writer.new()
      -w1 = Bits.Writer.lsb(w0, 32, 559903)
      -w2 = Bits.Writer.lsb(w1, 32, 0)
      h1 : W.WS(w1, a) = Emit.wput2(w0, Nil{}, 32, 559903, B.app(b, c), W.ws_new(), {==}, n35, e35, small_room(111n, n35, e35, {==}))
      h2 : W.WS(w2, B.app(a, b)) = Emit.wput2(w1, a, 32, 0, c, h1, {==}, n35, e35, small_room(111n, n35, e35, {==}))
      %B.app_assoc(a, b, c) : W.WS(Bits.Writer.lsb(w2, 16, 65280), _)
      Emit.wput2(w2, B.app(a, b), 16, 65280, Nil{}, h2, {==}, n35, e35, small_room(111n, n35, e35, {==}))
    case Zlib{}:
      Emit.wput2(Bits.Writer.new(), Nil{}, 16, 376, Nil{}, W.ws_new(), {==}, n35, e35, small_room(47n, n35, e35, {==}))

def with_tail(t: List<&2, S.Blk>, +b: S.Blk, +r: List<&2, Bool>) -> {B.app(S.sbits(t, b, Nil{}), r) == S.sbits(t, b, r) : List<&2, Bool>}:
  match t:
    case Nil{}:
      Equal.sym(List<&2, Bool>, S.bbits(b, r), B.app(S.bbits(b, Nil{}), r), LP.bbits_app(b, r))
    case Con{+b2, +t2}:
      +bb = S.bbits(b, Nil{})
      +bs = S.sbits(t2, b2, Nil{})
      %Equal.sym(List<&2, Bool>, S.bbits(b, bs), B.app(bb, bs), LP.bbits_app(b, bs)) : {B.app(_, r) == S.bbits(b, S.sbits(t2, b2, r)) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.app(B.app(bb, bs), r), B.app(bb, B.app(bs, r)), B.app_assoc(bb, bs, r)) : {_ == S.bbits(b, S.sbits(t2, b2, r)) : List<&2, Bool>}
      %with_tail(t2, b2, r) : {B.app(bb, B.app(bs, r)) == S.bbits(b, _) : List<&2, Bool>}
      Equal.sym(List<&2, Bool>, S.bbits(b, B.app(bs, r)), B.app(bb, B.app(bs, r)), LP.bbits_app(b, B.app(bs, r)))

def pad_gap(+c: Nat, +raw: List<&2, Bool>) -> List<&2, Bool>:
  B.zs(Nat.sub(c, B.len(raw)))

def group(+t: List<&2, S.Blk>, +b: S.Blk, +head: List<&2, Bool>, +foot: List<&2, Bool>, +raw: List<&2, Bool>, +eq: {raw == B.app(head, S.sbits(t, b, Nil{})) : List<&2, Bool>}) -> {B.app(B.pad(P.rounded(B.len(raw)), raw), foot) == B.app(head, S.sbits(t, b, B.app(pad_gap(P.rounded(B.len(raw)), raw), foot))) : List<&2, Bool>}:
  +c = P.rounded(B.len(raw))
  +pad = pad_gap(c, raw)
  +r = B.app(pad, foot)
  +body = S.sbits(t, b, Nil{})
  %Equal.sym(List<&2, Bool>, B.pad(c, raw), B.app(raw, pad), Round.pad_split(c, raw, P.rounded_lower(B.len(raw)))) : {B.app(_, foot) == B.app(head, S.sbits(t, b, r)) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.app(B.app(raw, pad), foot), B.app(raw, r), B.app_assoc(raw, pad, foot)) : {_ == B.app(head, S.sbits(t, b, r)) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, raw, B.app(head, body), eq) : {B.app(_, r) == B.app(head, S.sbits(t, b, r)) : List<&2, Bool>}
  +h = B.app(head, B.app(body, r))
  Equal.trans(List<&2, Bool>, B.app(B.app(head, body), r), h, B.app(head, S.sbits(t, b, r)), B.app_assoc(head, body, r), Equal.cong(List<&2, Bool>, List<&2, Bool>, x => B.app(head, x), B.app(body, r), S.sbits(t, b, r), with_tail(t, b, r)))

def view_left(+tt: Tree.Tree<U32>, +total: Nat, +p: Nat, +head: List<&2, Bool>, +rest: List<&2, Bool>, +vw: T.View(tt, total, p, B.app(head, rest))) -> T.View(tt, total, p, head):
  match vw:
    case Tuple{Tuple{+tail, +e}, +h}:
      ((B.app(rest, tail), Equal.trans(List<&2, Bool>, B.dp(p, TB.tb(tt)), B.app(B.app(head, rest), tail), B.app(head, B.app(rest, tail)), e, B.app_assoc(head, rest, tail))), T.le_app_left(head, rest, B.len(head), {==}, p, total, h))

def scaled_sum(+a: U32, +b: U32) -> {Nat.add(F.nbits(a), F.nbits(b)) == Nat.mul(Nat.add(U32.to_nat(a), U32.to_nat(b)), 8n) : Nat}:
  Equal.sym(Nat, Nat.mul(Nat.add(U32.to_nat(a), U32.to_nat(b)), 8n), Nat.add(F.nbits(a), F.nbits(b)), N.add_mul(U32.to_nat(a), U32.to_nat(b), 8n))

def div8_mul(+k: Nat) -> {Nat.div(Nat.mul(k, 8n), 8n) == k : Nat}:
  Equal.trans(Nat, Nat.div(Nat.mul(k, 8n), 8n), Nat.div(Nat.mul(8n, k), 8n), k, Equal.cong(Nat, Nat, x => Nat.div(x, 8n), Nat.mul(k, 8n), Nat.mul(8n, k), N.mul_comm(k, 8n)), N.mul_div_cancel_left(k, 7n))

def decode_len(+len: U32, +at: U32, +n: U32, +eq: {F.nbits(len) == Nat.add(F.nbits(at), F.nbits(n)) : Nat}) -> {U32.to_nat(len) == Nat.add(U32.to_nat(at), U32.to_nat(n)) : Nat}:
  +k = Nat.add(U32.to_nat(at), U32.to_nat(n))
  +e = Equal.trans(Nat, F.nbits(len), Nat.add(F.nbits(at), F.nbits(n)), Nat.mul(k, 8n), eq, scaled_sum(at, n))
  Equal.trans(Nat, U32.to_nat(len), Nat.div(F.nbits(len), 8n), k, Equal.sym(Nat, Nat.div(F.nbits(len), 8n), U32.to_nat(len), div8_mul(U32.to_nat(len))), Equal.trans(Nat, Nat.div(F.nbits(len), 8n), Nat.div(Nat.mul(k, 8n), 8n), k, Equal.cong(Nat, Nat, x => Nat.div(x, 8n), F.nbits(len), Nat.mul(k, 8n), e), div8_mul(k)))

def last_put(-w: Bits.Writer, +s: List<&2, Bool>, +v: U32, h: W.WS(w, s), +n35: Nat, +e35: {n35 == 35n : Nat}, +hr: N.lt(Nat.add(B.len(B.app(s, T.field(32, v))), 31n), Lemmas.pow2(n35))) -> W.WS(Bits.Writer.lsb(w, 32, v), B.app(s, T.field(32, v))):
  +r = T.field(32, v)
  +hb : N.lt(Nat.add(B.len(B.app(s, B.app(r, Nil{}))), 31n), Lemmas.pow2(n35)) = (%Equal.sym(List<&2, Bool>, B.app(r, Nil{}), r, B.app_nil(r)) : N.lt(Nat.add(B.len(B.app(s, _)), 31n), Lemmas.pow2(n35)); hr)
  Emit.wput2(w, s, 32, v, Nil{}, h, {==}, n35, e35, hb)

def footer_ws(f: Wrap, -w: Bits.Writer, +s: List<&2, Bool>, +n: U32, +sum: U32, h: W.WS(w, s), +n35: Nat, +e35: {n35 == 35n : Nat}, +hr: N.lt(Nat.add(B.len(B.app(s, footer(f, n, sum))), 31n), Lemmas.pow2(n35))) -> W.WS(end_write(f, w, n, sum), B.app(s, footer(f, n, sum))):
  match f:
    case Gzip{+size}:
      +a = T.field(32, sum)
      +b = T.field(32, size)
      -w1 = Bits.Writer.lsb(w, 32, sum)
      h1 : W.WS(w1, B.app(s, a)) = Emit.wput2(w, s, 32, sum, b, h, {==}, n35, e35, hr)
      %B.app_assoc(s, a, b) : W.WS(Bits.Writer.lsb(w1, 32, size), _)
      last_put(w1, B.app(s, a), size, h1, n35, e35, Emit.room_shift(s, a, b, Lemmas.pow2(n35), hr))
    case Zlib{}:
      last_put(w, s, Bytes.bswap(sum), h, n35, e35, hr)

def length_pad(+raw: List<&2, Bool>, +foot: List<&2, Bool>, +a: Nat) -> {B.len(B.app(B.pad(a, raw), foot)) == Nat.add(a, B.len(foot)) : Nat}:
  +padded = B.pad(a, raw)
  Equal.trans(Nat, B.len(B.app(padded, foot)), Nat.add(B.len(padded), B.len(foot)), Nat.add(a, B.len(foot)), B.len_app(padded, foot), Equal.cong(Nat, Nat, x => Nat.add(x, B.len(foot)), B.len(padded), a, B.len_pad(a, raw)))

def aligned_total(+raw: List<&2, Bool>, +foot: List<&2, Bool>, +at: U32, +sz: U32, +len: U32, +eh: {F.nbits(at) == P.rounded(B.len(raw)) : Nat}, +ef: {B.len(foot) == F.nbits(sz) : Nat}, +e: {F.nbits(len) == P.rounded(B.len(B.app(B.pad(P.rounded(B.len(raw)), raw), foot))) : Nat}) -> {B.len(B.app(B.pad(P.rounded(B.len(raw)), raw), foot)) == F.nbits(len) : Nat}:
  +a = P.rounded(B.len(raw))
  +x = B.len(B.app(B.pad(a, raw), foot))
  +y = Nat.mul(Nat.add(U32.to_nat(at), U32.to_nat(sz)), 8n)
  +e1 = length_pad(raw, foot, a)
  +m = Nat.add(F.nbits(at), B.len(foot))
  +e2 : {Nat.add(a, B.len(foot)) == Nat.add(F.nbits(at), F.nbits(sz)) : Nat} = Equal.trans(Nat, Nat.add(a, B.len(foot)), m, Nat.add(F.nbits(at), F.nbits(sz)), Equal.cong(Nat, Nat, y => Nat.add(y, B.len(foot)), a, F.nbits(at), Equal.sym(Nat, F.nbits(at), a, eh)), Equal.cong(Nat, Nat, y => Nat.add(F.nbits(at), y), B.len(foot), F.nbits(sz), ef))
  +ex = Equal.trans(Nat, x, Nat.add(a, B.len(foot)), y, e1, Equal.trans(Nat, Nat.add(a, B.len(foot)), Nat.add(F.nbits(at), F.nbits(sz)), y, e2, scaled_sum(at, sz)))
  +er = Equal.trans(Nat, P.rounded(x), P.rounded(y), y, Equal.cong(Nat, Nat, z => P.rounded(z), x, y, ex), Round.rounded_mul8(Nat.add(U32.to_nat(at), U32.to_nat(sz))))
  Equal.trans(Nat, x, y, F.nbits(len), ex, Equal.sym(Nat, F.nbits(len), y, Equal.trans(Nat, F.nbits(len), P.rounded(x), y, e, er)))

type Framed<-wire: Bytes.Bytes, -plain: Bytes.Bytes, -off: U32, -head: List<&2, Bool>, -tail: List<&2, Bool>, -sz: U32> is Type:
  Framed{tt: Tree.Tree<U32>, depth: Nat, len: U32, at: U32, ew: {wire == Bytes.Bytes{len, Tree.reify(U32, tt)} : Bytes.Bytes}, hd: N.lt(depth, 31n), hb: TB.Bal(depth, tt), hc: N.le(F.nbits(len), TB.cap(depth)), eLen: {U32.to_nat(len) == Nat.add(U32.to_nat(at), U32.to_nat(sz)) : Nat}, vh: T.View(tt, F.nbits(len), 0n, head), vt: T.View(tt, F.nbits(len), F.nbits(at), tail), out: {Z.inflate.at(Bytes.Bytes{len, Tree.reify(U32, tt)}, off) == Some{Z.Inflated{plain, Bytes.Bytes{len, Tree.reify(U32, tt)}, at}} : Maybe<&1, Z.Inflated>}}

def decode_frame(+t: List<&2, S.Blk>, +b: S.Blk, +tt: Tree.Tree<U32>, +d: Nat, +len: U32, +n: U32, +src: Tree.Tree<U32>, +off: U32, +head: List<&2, Bool>, +tail: List<&2, Bool>, +sz: U32, -wire: Bytes.Bytes, +n32: Nat, +e32: {n32 == 32n : Nat}, +n35: Nat, +e35: {n35 == 35n : Nat}, +v: {LB.canonical(LB.Bytes{n, Tree.reify(U32, src)}) == True{} : Bool}, +hn: N.lt(Nat.add(U32.to_nat(n), 3n), Lemmas.pow2(n32)), +eh: {B.len(head) == F.nbits(off) : Nat}, +et: {B.len(tail) == F.nbits(sz) : Nat}, +hS: N.le(RT.lfuel(Con{b, t}), B.len(S.sbits(t, b, Nil{}))), +ok: S.AllOk(t, b, SNil{}), +ex: {S.sexp(t, b, SNil{}) == Input.pre(src, U32.to_nat(n)) : String}, +hEnd: N.lt(Nat.add(B.len(B.app(head, S.sbits(t, b, Nil{}))), 7n), Lemmas.pow2(n35)), ew: {wire == Bytes.Bytes{len, Tree.reify(U32, tt)} : Bytes.Bytes}, +vw: T.View(tt, F.nbits(len), 0n, B.app(B.pad(P.rounded(B.len(B.app(head, S.sbits(t, b, Nil{})))), B.app(head, S.sbits(t, b, Nil{}))), tail)), +hb: TB.Bal(d, tt), +hd: N.lt(d, 31n), +hc: N.le(F.nbits(len), TB.cap(d)), +eTotal: {F.nbits(len) == P.rounded(B.len(B.app(B.pad(P.rounded(B.len(B.app(head, S.sbits(t, b, Nil{})))), B.app(head, S.sbits(t, b, Nil{}))), tail))) : Nat}) -> Framed<wire, Bytes.Bytes{n, Tree.reify(U32, src)}, off, head, tail, sz>:
  +body = S.sbits(t, b, Nil{})
  +raw = B.app(head, body)
  +K = B.len(raw)
  +p = F.nbits(off)
  +c = P.rounded(K)
  +pad = B.pad(c, raw)
  +at = Bits.pos.bytes(K)
  +P0 = Lemmas.pow2(n32)
  +whole = B.app(pad, tail)
  +total = F.nbits(len)
  +r = B.app(pad_gap(c, raw), tail)
  +s = S.sbits(t, b, r)
  +eAt : {F.nbits(at) == c : Nat} = P.finish_product(K, (%e35 : N.lt(Nat.add(K, 7n), Lemmas.pow2(_)); hEnd))
  +eW : {B.len(whole) == total : Nat} = aligned_total(raw, tail, at, sz, len, eAt, et, eTotal)
  +eSz : {total == Nat.add(F.nbits(at), F.nbits(sz)) : Nat} = (
    +e0 = Equal.sym(Nat, B.len(whole), total, eW)
    +e1 = length_pad(raw, tail, c)
    +e2 = Equal.cong(Nat, Nat, x => Nat.add(x, B.len(tail)), c, F.nbits(at), Equal.sym(Nat, F.nbits(at), c, eAt))
    Equal.trans(Nat, total, B.len(whole), Nat.add(F.nbits(at), F.nbits(sz)), e0, Equal.trans(Nat, B.len(whole), Nat.add(c, B.len(tail)), Nat.add(F.nbits(at), F.nbits(sz)), e1, Equal.trans(Nat, Nat.add(c, B.len(tail)), Nat.add(F.nbits(at), B.len(tail)), Nat.add(F.nbits(at), F.nbits(sz)), e2, Equal.cong(Nat, Nat, x => Nat.add(F.nbits(at), x), B.len(tail), F.nbits(sz), et)))))
  +end_le : N.le(c, total) = P.le_right_rw(c, total, Nat.add(c, B.len(tail)), Equal.trans(Nat, total, B.len(whole), Nat.add(c, B.len(tail)), Equal.sym(Nat, B.len(whole), total, eW), length_pad(raw, tail, c)), N.le_add_right(c, B.len(tail)))
  +raw_le = N.le_trans(K, c, total, P.rounded_lower(K), end_le)
  +eK : {K == Nat.add(p, B.len(body)) : Nat} = Equal.trans(Nat, K, Nat.add(B.len(head), B.len(body)), Nat.add(p, B.len(body)), B.len_app(head, body), Equal.cong(Nat, Nat, x => Nat.add(x, B.len(body)), B.len(head), p, eh))
  +hp = P.le_left_rw(Nat.add(p, B.len(body)), K, total, Equal.sym(Nat, K, Nat.add(p, B.len(body)), eK), raw_le)
  +hOff = F.le_at(off, len, N.le_trans(p, Nat.add(p, B.len(body)), total, N.le_add_right(p, B.len(body)), hp))
  +off_ok = Equal.trans(Bool, U32.is_le(off, len), Nat.is_le(U32.to_nat(off), U32.to_nat(len)), True{}, Lemmas.u32_is_le_nat(off, len), hOff)
  +ht : T.View(tt, total, 0n, B.app(head, s)) = (%group(t, b, head, tail, raw, {==}) : T.View(tt, total, 0n, _); vw)
  +hBody = T.view_skip(tt, total, 0n, head, s, p, eh, ht)
  +efuel = N.le_trans(RT.lfuel(Con{b, t}), B.len(body), F.fuel(len, off), hS, F.fuel_ge(len, off, B.len(body), hp))
  +hPlain : N.lt(Nat.add(String.length(S.sexp(t, b, SNil{})), 3n), P0) = (%Equal.sym(String, S.sexp(t, b, SNil{}), Input.pre(src, U32.to_nat(n)), ex) : N.lt(Nat.add(String.length(_), 3n), P0); %Equal.sym(Nat, String.length(Input.pre(src, U32.to_nat(n))), U32.to_nat(n), Input.len_pre(src, U32.to_nat(n))) : N.lt(Nat.add(_, 3n), P0); hn)
  +eP = Equal.trans(Nat, B.len(pad), c, F.nbits(at), B.len_pad(c, raw), Equal.sym(Nat, F.nbits(at), c, eAt))
  -m = Z.inflate.at(Bytes.Bytes{len, Tree.reify(U32, tt)}, off)
  -dst : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, src)}
  -packed : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, tt)}
  +idx = Bits.pos.bytes(Nat.add(p, B.len(body)))
  +ei = Equal.cong(Nat, U32, k => Bits.pos.bytes(k), Nat.add(p, B.len(body)), K, Equal.sym(Nat, K, Nat.add(p, B.len(body)), eK))
  out : {m == Some{Z.Inflated{dst, packed, at}} : Maybe<&1, Z.Inflated>} = Equal.trans(Maybe<&1, Z.Inflated>, m, Some{Z.Inflated{dst, packed, idx}}, Some{Z.Inflated{dst, packed, at}}, F.canonical_at(t, b, tt, len, off, n, src, v, n32, e32, hn, ex, F.dec_at(t, b, tt, d, len, off, r, hb, hd, hc, hBody, off_ok, efuel, ok, P0, hPlain, n32, e32, N.le_refl(P0))), Equal.cong(U32, Maybe<&1, Z.Inflated>, k => Some{Z.Inflated{Bytes.Bytes{n, Tree.reify(U32, src)}, Bytes.Bytes{len, Tree.reify(U32, tt)}, k}}, idx, at, ei))
  Framed{tt, d, len, at, ew, hd, hb, hc, decode_len(len, at, sz, eSz), view_left(tt, total, 0n, head, s, ht), T.view_skip(tt, total, 0n, pad, tail, F.nbits(at), eP, vw), out}

def framed_bits(+t: List<&2, S.Blk>, +b: S.Blk, +head: List<&2, Bool>, +tail: List<&2, Bool>) -> List<&2, Bool>:
  +raw = B.app(head, S.sbits(t, b, Nil{}))
  B.app(B.pad(P.rounded(B.len(raw)), raw), tail)

def finish_frame(+f: Wrap, +t: List<&2, S.Blk>, +b: S.Blk, +n: U32, +src: Tree.Tree<U32>, +sum: U32, -w: Bits.Writer, +n32: Nat, +e32: {n32 == 32n : Nat}, +n35: Nat, +e35: {n35 == 35n : Nat}, +v: {LB.canonical(LB.Bytes{n, Tree.reify(U32, src)}) == True{} : Bool}, +hn: N.lt(Nat.add(U32.to_nat(n), 3n), Lemmas.pow2(n32)), +hS: N.le(RT.lfuel(Con{b, t}), B.len(S.sbits(t, b, Nil{}))), +ok: S.AllOk(t, b, SNil{}), +ex: {S.sexp(t, b, SNil{}) == Input.pre(src, U32.to_nat(n)) : String}, +hend: N.lt(Nat.add(B.len(B.app(prefix(f), S.sbits(t, b, Nil{}))), 7n), Lemmas.pow2(n35)), e: {put(f, Bytes.Bytes{n, Tree.reify(U32, src)}, sum) == Bits.Writer.finish(w) : Bytes.Bytes}, written: F.Written<w, framed_bits(t, b, prefix(f), footer(f, n, sum))>) -> Framed<put(f, Bytes.Bytes{n, Tree.reify(U32, src)}, sum), Bytes.Bytes{n, Tree.reify(U32, src)}, offset(f), prefix(f), footer(f, n, sum), footer_size(f)>:
  match written:
    case F.Written{+tt, +d, +len, ef, +vw, +hb, +hd, +hc, +et}:
      -wire = put(f, Bytes.Bytes{n, Tree.reify(U32, src)}, sum)
      ew : {wire == Bytes.Bytes{len, Tree.reify(U32, tt)} : Bytes.Bytes} = Equal.trans(Bytes.Bytes, wire, Bits.Writer.finish(w), Bytes.Bytes{len, Tree.reify(U32, tt)}, e, ef)
      decode_frame(t, b, tt, d, len, n, src, offset(f), prefix(f), footer(f, n, sum), footer_size(f), wire, n32, e32, n35, e35, v, hn, prefix_len(f), footer_len(f, n, sum), hS, ok, ex, hend, ew, vw, hb, hd, hc, et)

def put_eq(f: Wrap, +n: U32, -buf: Array<U32>, +sum: U32) -> {put(f, Bytes.Bytes{n, buf}, sum) == Bits.Writer.finish(end_write(f, Z.deflate.into(header(f), Bytes.Bytes{n, buf}), n, sum)) : Bytes.Bytes}:
  match f:
    case Gzip{_}:
      {==}
    case Zlib{}:
      {==}

def footer_max(f: Wrap, +n: U32, +sum: U32) -> N.le(B.len(footer(f, n, sum)), 64n):
  match f:
    case Gzip{+size}:
      P.le_left_rw(B.len(footer(Gzip{size}, n, sum)), 64n, 64n, footer_len(Gzip{size}, n, sum), {==})
    case Zlib{}:
      P.le_left_rw(B.len(footer(Zlib{}, n, sum)), 32n, 64n, footer_len(Zlib{}, n, sum), {==})

def frame_room(+raw: List<&2, Bool>, +tail: List<&2, Bool>, +cap: Nat, +limit: Nat, +hh: N.le(B.len(raw), cap), +ht: N.le(B.len(tail), 64n), +hr: N.lt(Nat.add(cap, 110n), limit)) -> N.lt(Nat.add(B.len(B.app(B.pad(P.rounded(B.len(raw)), raw), tail)), 31n), limit):
  +p = P.rounded(B.len(raw))
  +X = Nat.add(p, B.len(tail))
  +E = Nat.add(Nat.add(cap, 7n), 64n)
  +ha = N.le_trans(p, Nat.add(B.len(raw), 7n), Nat.add(cap, 7n), P.rounded_upper(B.len(raw)), N.add_le_add_right(B.len(raw), cap, 7n, hh))
  +e = N.add_assoc(cap, 7n, 64n)
  +h2 = N.add_le_add_right(X, E, 31n, N.add_le_add(p, B.len(tail), Nat.add(cap, 7n), 64n, ha, ht))
  +e2 = Equal.trans(Nat, Nat.add(E, 31n), Nat.add(Nat.add(cap, 71n), 31n), Nat.add(cap, 102n), Equal.cong(Nat, Nat, x => Nat.add(x, 31n), E, Nat.add(cap, 71n), e), N.add_assoc(cap, 71n, 31n))
  +h3 : N.le(Nat.add(E, 31n), Nat.add(cap, 110n)) = P.le_left_rw(Nat.add(E, 31n), Nat.add(cap, 102n), Nat.add(cap, 110n), e2, N.add_le_add_left(102n, 110n, cap, {==}))
  +eX = Equal.cong(Nat, Nat, x => Nat.add(x, 31n), B.len(B.app(B.pad(p, raw), tail)), X, length_pad(raw, tail, p))
  N.lt_of_le_of_lt(Nat.add(B.len(B.app(B.pad(p, raw), tail)), 31n), Nat.add(cap, 110n), limit, P.le_left_rw(Nat.add(B.len(B.app(B.pad(p, raw), tail)), 31n), Nat.add(X, 31n), Nat.add(cap, 110n), eX, N.le_trans(Nat.add(X, 31n), Nat.add(E, 31n), Nat.add(cap, 110n), h2, h3)), hr)

def frame_body(+f: Wrap, +t: List<&2, S.Blk>, +b: S.Blk, +n: U32, +src: Tree.Tree<U32>, +sum: U32, +n32: Nat, +e32: {n32 == 32n : Nat}, +n35: Nat, +e35: {n35 == 35n : Nat}, +v: {LB.canonical(LB.Bytes{n, Tree.reify(U32, src)}) == True{} : Bool}, +hn: N.lt(Nat.add(U32.to_nat(n), 3n), Lemmas.pow2(n32)), +hS: N.le(RT.lfuel(Con{b, t}), B.len(S.sbits(t, b, Nil{}))), +ok: S.AllOk(t, b, SNil{}), +ex: {S.sexp(t, b, SNil{}) == Input.pre(src, U32.to_nat(n)) : String}, +cap: Nat, +hp: N.le(B.len(B.app(prefix(f), S.sbits(t, b, Nil{}))), cap), +hr: N.lt(Nat.add(cap, 110n), Lemmas.pow2(n35)), ws: W.WS(Z.deflate.into(header(f), Bytes.Bytes{n, Tree.reify(U32, src)}), B.pad(P.rounded(B.len(B.app(prefix(f), S.sbits(t, b, Nil{})))), B.app(prefix(f), S.sbits(t, b, Nil{}))))) -> Framed<put(f, Bytes.Bytes{n, Tree.reify(U32, src)}, sum), Bytes.Bytes{n, Tree.reify(U32, src)}, offset(f), prefix(f), footer(f, n, sum), footer_size(f)>:
  +raw = B.app(prefix(f), S.sbits(t, b, Nil{}))
  +padded = B.pad(P.rounded(B.len(raw)), raw)
  +tail = footer(f, n, sum)
  +X = framed_bits(t, b, prefix(f), tail)
  +L = Lemmas.pow2(n35)
  +room = frame_room(raw, tail, cap, L, hp, footer_max(f, n, sum), hr)
  +hW = N.lt_of_le_of_lt(Nat.add(B.len(X), 7n), Nat.add(B.len(X), 31n), L, N.add_le_add_left(7n, 31n, B.len(X), {==}), room)
  +hE = N.lt_of_le_of_lt(Nat.add(B.len(raw), 7n), Nat.add(cap, 110n), L, N.add_le_add(B.len(raw), 7n, cap, 110n, hp, {==}), hr)
  -w = Z.deflate.into(header(f), Bytes.Bytes{n, Tree.reify(U32, src)})
  -end = end_write(f, w, n, sum)
  finish_frame(f, t, b, n, src, sum, end, n32, e32, n35, e35, v, hn, hS, ok, ex, hE, put_eq(f, n, Tree.reify(U32, src), sum), F.written(end, X, n35, e35, hW, footer_ws(f, w, padded, n, sum, ws, n35, e35, room)))

def max_body(+f: Wrap, +n: U32, +q: Nat) -> Nat:
  Nat.add(B.len(prefix(f)), Nat.add(LP.sh(8n, U32.to_nat(n)), RT.CC(q)))

def prep_rt(+f: Wrap, +n: U32, +src: Tree.Tree<U32>, +h0: Tree.Tree<U32>, +sum: U32, +q: Nat, +n32: Nat, +e32: {n32 == 32n : Nat}, +n35: Nat, +e35: {n35 == 35n : Nat}, +v: {LB.canonical(LB.Bytes{n, Tree.reify(U32, src)}) == True{} : Bool}, +eh: {Tree.reify(U32, h0) == Array.new(U32, 15n, 0) : Array<U32>}, +hn: N.lt(Nat.add(U32.to_nat(n), 3n), Lemmas.pow2(n32)), +hr: N.lt(Nat.add(max_body(f, n, q), 110n), Lemmas.pow2(n35)), x: RT.Rt<Nat.add(Z.bits(n), 1n), True{}, src, M.Hp{h0, h0}, header(f), prefix(f), 0, n, RT.CC(q), B.len(prefix(f))>) -> Framed<put(f, Bytes.Bytes{n, Tree.reify(U32, src)}, sum), Bytes.Bytes{n, Tree.reify(U32, src)}, offset(f), prefix(f), footer(f, n, sum), footer_size(f)>:
  match x:
    case RT.Rt{+bs, ws, +en, +ok, +ex, +st, +bd}:
      match bs:
        case Nil{}:
          Empty.absurd(Framed<put(f, Bytes.Bytes{n, Tree.reify(U32, src)}, sum), Bytes.Bytes{n, Tree.reify(U32, src)}, offset(f), prefix(f), footer(f, n, sum), footer_size(f)>, N.internal_false_ne_true(Equal.sym(Bool, True{}, False{}, en)))
        case Con{+b, +t}:
          +C = max_body(f, n, q)
          +H = prefix(f)
          +F0 = Nat.add(Z.bits(n), 1n)
          +bits0 = RT.lbits(Con{b, t}, Nil{})
          +bits1 = S.sbits(t, b, Nil{})
          +eb = Round.lbits_s(t, b, Nil{})
          -z : Z.Lz = M.lzh(src, M.Hp{h0, h0})
          -st0 : Z.Blocks = Z.Blocks{z, header(f), 0, n, True{}}
          st1 : Z.Blocks = Z.Blocks{Z.Lz{Tree.reify(U32, src), Array.new(U32, 15n, 0), Array.new(U32, 15n, 0)}, header(f), 0, n, True{}}
          -w : Bits.Writer = RT.bgw(F0, st0)
          -w1 : Bits.Writer = Z.deflate.into(header(f), Bytes.Bytes{n, Tree.reify(U32, src)})
          ewr : {w1 == Bits.Writer.align(w) : Bits.Writer} = (
            %Equal.sym(Array<U32>, Tree.reify(U32, h0), Array.new(U32, 15n, 0), eh) : {w1 == Bits.Writer.align(RT.bgw(F0, Z.Blocks{Z.Lz{Tree.reify(U32, src), _, _}, header(f), 0, n, True{}})) : Bits.Writer}
            RT.bgw_eq(F0, st1))
          +hs1 : N.le(RT.lfuel(Con{b, t}), B.len(bits1)) = (%eb : N.le(RT.lfuel(Con{b, t}), B.len(_)); st)
          +hb1 : N.le(B.len(B.app(H, bits1)), C) = (%eb : N.le(B.len(B.app(H, _)), C); bd)
          +ee = Equal.trans(String, S.sexp(t, b, SNil{}), RT.lexp(Con{b, t}, SNil{}), Input.pre(src, U32.to_nat(n)), Equal.sym(String, RT.lexp(Con{b, t}, SNil{}), S.sexp(t, b, SNil{}), Round.lexp_s(t, b, SNil{})), ex)
          +raw = B.app(H, bits1)
          ws1 : W.WS(w1, B.pad(P.rounded(B.len(raw)), raw)) = (
            %Equal.sym(Bits.Writer, w1, Bits.Writer.align(w), ewr) : W.WS(_, B.pad(P.rounded(B.len(raw)), raw))
            %eb : W.WS(Bits.Writer.align(w), B.pad(P.rounded(B.len(B.app(H, _))), B.app(H, _)))
            F.align(w, B.app(H, bits0), ws))
          frame_body(f, t, b, n, src, sum, n32, e32, n35, e35, v, hn, hs1, Round.lok_all(t, b, SNil{}, ok), ee, C, hb1, hr, ws1)

def prefix_max(f: Wrap) -> N.le(B.len(prefix(f)), 80n):
  match f:
    case Gzip{_}:
      {==}
    case Zlib{}:
      {==}

def bound_wrap(+f: Wrap, +n: U32, +e26: Nat, +ee: {e26 == 26n : Nat}, +q: Nat, +eq: {q == 15n : Nat}, +n35: Nat, +e35: {n35 == 35n : Nat}, +h: N.lt(U32.to_nat(n), Lemmas.pow2(e26))) -> N.lt(Nat.add(max_body(f, n, q), 110n), Lemmas.pow2(n35)):
  +K = B.len(prefix(f))
  +C = Nat.add(LP.sh(8n, U32.to_nat(n)), RT.CC(q))
  +tail = Nat.add(K, 110n)
  +ht : N.le(tail, 256n) = N.le_trans(tail, 190n, 256n, N.add_le_add_right(K, 80n, 110n, prefix_max(f)), {==})
  +hw = Round.b35_plus(U32.to_nat(n), e26, ee, q, eq, n35, e35, tail, ht, h)
  +e = Equal.trans(Nat, Nat.add(Nat.add(K, C), 110n), Nat.add(Nat.add(C, K), 110n), Nat.add(C, tail), Equal.cong(Nat, Nat, x => Nat.add(x, 110n), Nat.add(K, C), Nat.add(C, K), N.add_comm(K, C)), N.add_assoc(C, K, 110n))
  %Equal.sym(Nat, Nat.add(Nat.add(K, C), 110n), Nat.add(C, tail), e) : N.lt(_, Lemmas.pow2(n35))
  hw

def prepare(+f: Wrap, +n: U32, +src: Tree.Tree<U32>, +h0: Tree.Tree<U32>, +sum: U32, +q: Nat, +eq: {q == 15n : Nat}, +eW: {U32.to_nat(32768) == Lemmas.pow2(q) : Nat}, +n32: Nat, +e32: {n32 == 32n : Nat}, +n35: Nat, +e35: {n35 == 35n : Nat}, +v: {LB.canonical(LB.Bytes{n, Tree.reify(U32, src)}) == True{} : Bool}, +eh: {Tree.reify(U32, h0) == Array.new(U32, 15n, 0) : Array<U32>}, +e: Nat, +ee: {e == 26n : Nat}, +bound: N.lt(U32.to_nat(n), Lemmas.pow2(e))) -> Framed<put(f, Bytes.Bytes{n, Tree.reify(U32, src)}, sum), Bytes.Bytes{n, Tree.reify(U32, src)}, offset(f), prefix(f), footer(f, n, sum), footer_size(f)>:
  +C = max_body(f, n, q)
  +hr = bound_wrap(f, n, e, ee, q, eq, n35, e35, bound)
  +hf : N.lt(Nat.add(C, 31n), Lemmas.pow2(n35)) = N.lt_of_le_of_lt(Nat.add(C, 31n), Nat.add(C, 110n), Lemmas.pow2(n35), N.add_le_add_left(31n, 110n, C, {==}), hr)
  prep_rt(f, n, src, h0, sum, q, n32, e32, n35, e35, v, eh, Round.b32(U32.to_nat(n), e, ee, n32, e32, bound), hr, Round.rt_from(n, src, M.Hp{h0, h0}, q, Equal.sym(Nat, q, 15n, eq), eW, n32, e32, n35, e35, header(f), prefix(f), header_ws(f, n35, e35), hf))

def adler(+n: U32, +t: Tree.Tree<U32>) -> U32:
  Pair.snd(Bytes.Bytes, U32, Hash.adler32(Bytes.Bytes{n, Tree.reify(U32, t)}))

def crc(+n: U32, +t: Tree.Tree<U32>) -> U32:
  Pair.snd(Bytes.Bytes, U32, Hash.crc32(Bytes.Bytes{n, Tree.reify(U32, t)}))

def zl_trailer(+n: U32, +src: Tree.Tree<U32>, +cs: U32, +tt: Tree.Tree<U32>, +len: U32, +at: U32, +d: Nat, +hb: TB.Bal(d, tt), +hd: N.lt(d, 31n), +hc: N.le(F.nbits(len), TB.cap(d)), +vt: T.View(tt, F.nbits(len), F.nbits(at), T.field(32, Bytes.bswap(cs))), -sum: Bytes.Bytes & U32, p: Checksum.Preserved(Bytes.Bytes, Bytes.Bytes{n, Tree.reify(U32, src)}, sum)) -> {Z.zl.sum(sum, Z.wrap.read(Bytes.Bytes{len, Tree.reify(U32, tt)}, at, 32)) == Z.keep(U32.is_eq(cs, Pair.snd(Bytes.Bytes, U32, sum)), Bytes.Bytes{n, Tree.reify(U32, src)}) : Maybe<&1, Bytes.Bytes>}:
  match p:
    case Checksum.Preserved{+a, ep}:
      -out : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, src)}
      -wire : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, tt)}
      +sw = Bytes.bswap(cs)
      +vr : T.View(tt, F.nbits(len), F.nbits(at), B.app(T.field(32, sw), Nil{})) = (%Equal.sym(List<&2, Bool>, B.app(T.field(32, sw), Nil{}), T.field(32, sw), B.app_nil(T.field(32, sw))) : T.View(tt, F.nbits(len), F.nbits(at), _); vt)
      +er = F.read_word(d, tt, len, at, sw, Nil{}, hb, hd, hc, vr)
      %Equal.sym(Bytes.Bytes & U32, sum, (out, a), ep) : {Z.zl.sum(_, Z.wrap.read(wire, at, 32)) == Z.keep(U32.is_eq(cs, Pair.snd(Bytes.Bytes, U32, _)), out) : Maybe<&1, Bytes.Bytes>}
      %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Z.wrap.read(wire, at, 32), (wire, Some{sw}), er) : {Z.zl.sum((out, a), _) == Z.keep(U32.is_eq(cs, a), out) : Maybe<&1, Bytes.Bytes>}
      Equal.cong(U32, Maybe<&1, Bytes.Bytes>, x => Z.keep(U32.is_eq(x, a), Bytes.Bytes{n, Tree.reify(U32, src)}), Bytes.bswap(sw), cs, Field.bswap_invol(cs))

def zl_accept(+n: U32, +src: Tree.Tree<U32>, +cs: U32, r: Framed<Z.zl.put((Bytes.Bytes{n, Tree.reify(U32, src)}, cs)), Bytes.Bytes{n, Tree.reify(U32, src)}, 2, prefix(Zlib{}), footer(Zlib{}, n, cs), 4>) -> {Z.unzlib(Z.zl.put((Bytes.Bytes{n, Tree.reify(U32, src)}, cs))) == Z.keep(U32.is_eq(cs, adler(n, src)), Bytes.Bytes{n, Tree.reify(U32, src)}) : Maybe<&1, Bytes.Bytes>}:
  match r:
    case Framed{+tt, +d, +len, +at, ew, +hd, +hb, +hc, +el, +vh, +vt, ed}:
      -out : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, src)}
      -wire : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, tt)}
      +H = T.field(16, 376)
      +v0 : T.View(tt, F.nbits(len), 0n, B.app(H, Nil{})) = (%Equal.sym(List<&2, Bool>, B.app(H, Nil{}), H, B.app_nil(H)) : T.View(tt, F.nbits(len), 0n, _); vh)
      +e0 = F.read_field(d, tt, len, 0, 16, 376, Nil{}, hb, hd, hc, {==}, v0)
      %Equal.sym(Bytes.Bytes, Z.zl.put((out, cs)), wire, ew) : {Z.unzlib(_) == Z.keep(U32.is_eq(cs, adler(n, src)), out) : Maybe<&1, Bytes.Bytes>}
      %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Z.wrap.read(wire, 0, 16), (wire, Some{376}), e0) : {Z.zl.head(_) == Z.keep(U32.is_eq(cs, adler(n, src)), out) : Maybe<&1, Bytes.Bytes>}
      %Equal.sym(Maybe<&1, Z.Inflated>, Z.inflate.at(wire, 2), Some{Z.Inflated{out, wire, at}}, ed) : {Z.zl.trail(_) == Z.keep(U32.is_eq(cs, adler(n, src)), out) : Maybe<&1, Bytes.Bytes>}
      zl_trailer(n, src, cs, tt, len, at, d, hb, hd, hc, vt, Hash.adler32(out), Checksum.adler32(n, src))

def le_true(+a: U32, +b: U32, +h: N.le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)), True{}, Lemmas.u32_is_le_nat(a, b), h)

def fits_at(+len: U32, +at: U32, +w: U32, +fit: N.le(Nat.add(U32.to_nat(at), U32.to_nat(w)), U32.to_nat(len))) -> {Bytes.fits(len, at, w) == True{} : Bool}:
  +A = U32.to_nat(at)
  +W0 = U32.to_nat(w)
  +L = U32.to_nat(len)
  +hw = N.le_trans(W0, Nat.add(A, W0), L, N.le_add_left(W0, A), fit)
  +hc : N.le(Nat.add(W0, A), L) = P.le_left_rw(Nat.add(W0, A), Nat.add(A, W0), L, N.add_comm(W0, A), fit)
  +ha = P.le_right_rw(A, U32.to_nat((len - w : U32)), Nat.sub(L, W0), Lemmas.u32_sub_nat(len, w, hw), B.le_sub_of_add_le(W0, A, L, hc))
  %Equal.sym(Bool, U32.is_le(w, len), True{}, le_true(w, len, hw)) : {Bool.and(_, U32.is_le(at, (len - w : U32))) == True{} : Bool}
  le_true(at, (len - w : U32), ha)

def advance(+at: U32, +k: U32, +len: U32, +n32: Nat, +e32: {n32 == 32n : Nat}, +h: N.le(Nat.add(U32.to_nat(at), U32.to_nat(k)), U32.to_nat(len))) -> {U32.to_nat((at + k : U32)) == Nat.add(U32.to_nat(at), U32.to_nat(k)) : Nat}:
  +L = U32.to_nat(len)
  +P32 = Lemmas.pow2(n32)
  +hc = N.lt_of_le_of_lt(Nat.add(U32.to_nat(at), U32.to_nat(k)), L, P32, h, Input.nat32(len, n32, e32))
  Lemmas.u32_add_nat(at, k, (%e32 : N.lt(Nat.add(U32.to_nat(at), U32.to_nat(k)), Lemmas.pow2(_)); hc))

def gz_trailer(+n: U32, +src: Tree.Tree<U32>, +cs: U32, +size: U32, +tt: Tree.Tree<U32>, +len: U32, +at: U32, +d: Nat, +n32: Nat, +e32: {n32 == 32n : Nat}, +hb: TB.Bal(d, tt), +hd: N.lt(d, 31n), +hc: N.le(F.nbits(len), TB.cap(d)), +el: {U32.to_nat(len) == Nat.add(U32.to_nat(at), 8n) : Nat}, +vt: T.View(tt, F.nbits(len), F.nbits(at), footer(Gzip{size}, n, cs)), p: Checksum.Preserved(Bytes.Bytes, Bytes.Bytes{n, Tree.reify(U32, src)}, Hash.crc32(Bytes.Bytes{n, Tree.reify(U32, src)}))) -> {Z.gz.trail(Some{Z.Inflated{Bytes.Bytes{n, Tree.reify(U32, src)}, Bytes.Bytes{len, Tree.reify(U32, tt)}, at}}) == Z.gz.keep(Bool.and(U32.is_eq(cs, crc(n, src)), U32.is_eq(size, n)), Bytes.Bytes{n, Tree.reify(U32, src)}, Bytes.Bytes{len, Tree.reify(U32, tt)}, len) : Maybe<&1, Z.Member>}:
  match p:
    case Checksum.Preserved{+crc0, ep}:
      -out : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, src)}
      -wire : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, tt)}
      +A = U32.to_nat(at)
      +L = U32.to_nat(len)
      +h8 = P.le_right_rw(Nat.add(A, 8n), L, Nat.add(A, 8n), el, N.le_refl(Nat.add(A, 8n)))
      +h4 = N.le_trans(Nat.add(A, 4n), Nat.add(A, 8n), L, N.add_le_add_left(4n, 8n, A, {==}), h8)
      +e8 = advance(at, 8, len, n32, e32, h8)
      +eEnd = Lemmas.u32_to_nat_inj((at + 8 : U32), len, Equal.trans(Nat, U32.to_nat((at + 8 : U32)), Nat.add(A, 8n), L, e8, Equal.sym(Nat, L, Nat.add(A, 8n), el)))
      +e4 = advance(at, 4, len, n32, e32, h4)
      +eMid : {F.nbits((at + 4 : U32)) == Nat.add(F.nbits(at), 32n) : Nat} = Equal.trans(Nat, F.nbits((at + 4 : U32)), Nat.mul(Nat.add(A, 4n), 8n), Nat.add(F.nbits(at), 32n), Equal.cong(Nat, Nat, x => Nat.mul(x, 8n), U32.to_nat((at + 4 : U32)), Nat.add(A, 4n), e4), N.add_mul(A, 4n, 8n))
      +cfield = T.field(32, cs)
      +sfield = T.field(32, size)
      +eCRC = F.read_word(d, tt, len, at, cs, sfield, hb, hd, hc, vt)
      +vt1 = T.view_skip(tt, F.nbits(len), F.nbits(at), cfield, sfield, 32n, T.len_field(32, cs, {==}), vt)
      +vs : T.View(tt, F.nbits(len), F.nbits((at + 4 : U32)), B.app(sfield, Nil{})) = (
        %Equal.sym(List<&2, Bool>, B.app(sfield, Nil{}), sfield, B.app_nil(sfield)) : T.View(tt, F.nbits(len), F.nbits((at + 4 : U32)), _)
        %Equal.sym(Nat, F.nbits((at + 4 : U32)), Nat.add(F.nbits(at), 32n), eMid) : T.View(tt, F.nbits(len), _, sfield)
        vt1)
      +eSize = F.read_word(d, tt, len, (at + 4 : U32), size, Nil{}, hb, hd, hc, vs)
      %Equal.sym(Bool, Bytes.fits(len, at, 8), True{}, fits_at(len, at, 8, h8)) : {Z.gz.trail.if(_, n, out, wire, at) == Z.gz.keep(Bool.and(U32.is_eq(cs, crc(n, src)), U32.is_eq(size, n)), out, wire, len) : Maybe<&1, Z.Member>}
      %Equal.sym(Bytes.Bytes & U32, Hash.crc32(out), (out, crc0), ep) : {Z.gz.crc(_, n, at, Z.wrap.read(wire, at, 32)) == Z.gz.keep(Bool.and(U32.is_eq(cs, Pair.snd(Bytes.Bytes, U32, _)), U32.is_eq(size, n)), out, wire, len) : Maybe<&1, Z.Member>}
      %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Z.wrap.read(wire, at, 32), (wire, Some{cs}), eCRC) : {Z.gz.crc((out, crc0), n, at, _) == Z.gz.keep(Bool.and(U32.is_eq(cs, crc0), U32.is_eq(size, n)), out, wire, len) : Maybe<&1, Z.Member>}
      %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Z.wrap.read(wire, (at + 4 : U32), 32), (wire, Some{size}), eSize) : {Z.gz.isize(U32.is_eq(cs, crc0), n, (at + 8 : U32), out, _) == Z.gz.keep(Bool.and(U32.is_eq(cs, crc0), U32.is_eq(size, n)), out, wire, len) : Maybe<&1, Z.Member>}
      Equal.cong(U32, Maybe<&1, Z.Member>, p0 => Z.gz.keep(Bool.and(U32.is_eq(cs, crc0), U32.is_eq(size, n)), Bytes.Bytes{n, Tree.reify(U32, src)}, Bytes.Bytes{len, Tree.reify(U32, tt)}, p0), (at + 8 : U32), len, eEnd)

def no_more(c: Bool, +len: U32, +e: {U32.is_lt(len, len) == c : Bool}) -> {U32.is_lt(len, len) == False{} : Bool}:
  match c:
    case False{}:
      e
    case True{}:
      +h : N.lt(U32.to_nat(len), U32.to_nat(len)) = (%Lemmas.u32_is_lt_nat(len, len) : {_ == True{} : Bool}; e)
      Empty.absurd({U32.is_lt(len, len) == False{} : Bool}, N.lt_irrefl(U32.to_nat(len))(h))

def empty_buf() -> Bytes.Bytes:
  Bytes.Bytes{0, Array.new(U32, 0n, 0)}

def finish_gz(f: Nat, ok: Bool, +len: U32, +tt: Tree.Tree<U32>, -out: Bytes.Bytes, h: N.le(1n, f)) -> {Z.gz.go(f, Z.gz.step(Z.gz.keep(ok, out, Bytes.Bytes{len, Tree.reify(U32, tt)}, len), empty_buf())) == Z.keep(ok, out) : Maybe<&1, Bytes.Bytes>}:
  match f ok:
    case 0n _:
      Empty.absurd({Z.gz.go(0n, Z.gz.step(Z.gz.keep(ok, out, Bytes.Bytes{len, Tree.reify(U32, tt)}, len), empty_buf())) == Z.keep(ok, out) : Maybe<&1, Bytes.Bytes>}, B.absurd_le(0n, h))
    case 1n+p True{}:
      %Equal.sym(Bool, U32.is_lt(len, len), False{}, no_more(U32.is_lt(len, len), len, {==})) : {Z.gz.go(1n+p, Z.gz.more(_, out, Bytes.Bytes{len, Tree.reify(U32, tt)}, len)) == Some{out} : Maybe<&1, Bytes.Bytes>}
      {==}
    case 1n+p False{}:
      {==}

def gunzip_one(+len: U32, +tt: Tree.Tree<U32>, -out: Bytes.Bytes, +ok: Bool, +h: N.le(1n, U32.to_nat(len)), em: {Z.gz.member(Bytes.Bytes{len, Tree.reify(U32, tt)}, 0) == Z.gz.keep(ok, out, Bytes.Bytes{len, Tree.reify(U32, tt)}, len) : Maybe<&1, Z.Member>}) -> {Z.gunzip(Bytes.Bytes{len, Tree.reify(U32, tt)}) == Z.keep(ok, out) : Maybe<&1, Bytes.Bytes>}:
  +k = U32.to_nat(len)
  %Equal.sym(Nat, Nat.add(k, 1n), 1n+k, N.add_comm(k, 1n)) : {Z.gz.go(_, Z.GzMore{empty_buf(), Bytes.Bytes{len, Tree.reify(U32, tt)}, 0}) == Z.keep(ok, out) : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Maybe<&1, Z.Member>, Z.gz.member(Bytes.Bytes{len, Tree.reify(U32, tt)}, 0), Z.gz.keep(ok, out, Bytes.Bytes{len, Tree.reify(U32, tt)}, len), em) : {Z.gz.go(k, Z.gz.step(_, empty_buf())) == Z.keep(ok, out) : Maybe<&1, Bytes.Bytes>}
  finish_gz(k, ok, len, tt, out, h)

def gz_accept(+n: U32, +src: Tree.Tree<U32>, +cs: U32, +size: U32, +n32: Nat, +e32: {n32 == 32n : Nat}, r: Framed<Z.gz.put(Bytes.Bytes{n, Tree.reify(U32, src)}, cs, size), Bytes.Bytes{n, Tree.reify(U32, src)}, 10, prefix(Gzip{size}), footer(Gzip{size}, n, cs), 8>) -> {Z.gunzip(Z.gz.put(Bytes.Bytes{n, Tree.reify(U32, src)}, cs, size)) == Z.keep(Bool.and(U32.is_eq(cs, crc(n, src)), U32.is_eq(size, n)), Bytes.Bytes{n, Tree.reify(U32, src)}) : Maybe<&1, Bytes.Bytes>}:
  match r:
    case Framed{+tt, +d, +len, +at, ew, +hd, +hb, +hc, +el, +vh, +vt, ed}:
      -out : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, src)}
      -wire : Bytes.Bytes = Bytes.Bytes{len, Tree.reify(U32, tt)}
      +ok = Bool.and(U32.is_eq(cs, crc(n, src)), U32.is_eq(size, n))
      +eHead = F.read_word(d, tt, len, 0, 559903, B.app(T.field(32, 0), T.field(16, 65280)), hb, hd, hc, vh)
      eMember : {Z.gz.member(wire, 0) == Z.gz.keep(ok, out, wire, len) : Maybe<&1, Z.Member>} = (
        %Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Z.wrap.read(wire, 0, 32), (wire, Some{559903}), eHead) : {Z.gz.head(0, _) == Z.gz.keep(ok, out, wire, len) : Maybe<&1, Z.Member>}
        %Equal.sym(Maybe<&1, Z.Inflated>, Z.inflate.at(wire, 10), Some{Z.Inflated{out, wire, at}}, ed) : {Z.gz.trail(_) == Z.gz.keep(ok, out, wire, len) : Maybe<&1, Z.Member>}
        gz_trailer(n, src, cs, size, tt, len, at, d, n32, e32, hb, hd, hc, el, vt, Checksum.crc32(n, src)))
      +h = N.le_trans(1n, 8n, U32.to_nat(len), {==}, P.le_right_rw(8n, U32.to_nat(len), Nat.add(U32.to_nat(at), 8n), el, N.le_add_left(8n, U32.to_nat(at))))
      %Equal.sym(Bytes.Bytes, Z.gz.put(out, cs, size), wire, ew) : {Z.gunzip(_) == Z.keep(ok, out) : Maybe<&1, Bytes.Bytes>}
      gunzip_one(len, tt, out, ok, h, eMember)

def Checked(f: Wrap, +n: U32, -buf: Array<U32>, +cs: U32) -> Type:
  match f:
    case Gzip{+size}:
      {Z.gunzip(Z.gz.put(Bytes.Bytes{n, buf}, cs, size)) == Z.keep(Bool.and(U32.is_eq(cs, Pair.snd(Bytes.Bytes, U32, Hash.crc32(Bytes.Bytes{n, buf}))), U32.is_eq(size, n)), Bytes.Bytes{n, buf}) : Maybe<&1, Bytes.Bytes>}
    case Zlib{}:
      {Z.unzlib(Z.zl.put((Bytes.Bytes{n, buf}, cs))) == Z.keep(U32.is_eq(cs, Pair.snd(Bytes.Bytes, U32, Hash.adler32(Bytes.Bytes{n, buf}))), Bytes.Bytes{n, buf}) : Maybe<&1, Bytes.Bytes>}

def accept(f: Wrap, +n: U32, +src: Tree.Tree<U32>, +cs: U32, +n32: Nat, +e32: {n32 == 32n : Nat}, r: Framed<put(f, Bytes.Bytes{n, Tree.reify(U32, src)}, cs), Bytes.Bytes{n, Tree.reify(U32, src)}, offset(f), prefix(f), footer(f, n, cs), footer_size(f)>) -> Checked(f, n, Tree.reify(U32, src), cs):
  match f:
    case Gzip{+size}:
      gz_accept(n, src, cs, size, n32, e32, r)
    case Zlib{}:
      zl_accept(n, src, cs, r)

def tree_law(+f: Wrap, +n: U32, +src: Tree.Tree<U32>, +h0: Tree.Tree<U32>, +cs: U32, +v: {LB.canonical(LB.Bytes{n, Tree.reify(U32, src)}) == True{} : Bool}, +eh: {Tree.reify(U32, h0) == Array.new(U32, 15n, 0) : Array<U32>}, +e26: Nat, +ee26: {e26 == 26n : Nat}, +bound: N.lt(U32.to_nat(n), Lemmas.pow2(e26))) -> Checked(f, n, Tree.reify(U32, src), cs):
  accept(f, n, src, cs, 32n, {==}, prepare(f, n, src, h0, cs, 15n, {==}, CX.p15(Unit{}), 32n, {==}, 35n, {==}, v, eh, e26, ee26, bound))

def law_of(+f: Wrap, +n: U32, -buf: Array<U32>, +cs: U32, +valid: {LB.canonical(LB.Bytes{n, buf}) == True{} : Bool}, +e26: Nat, +ee26: {e26 == 26n : Nat}, +bound: N.lt(U32.to_nat(n), Lemmas.pow2(e26)), ss: Tree.Snapshot(U32, buf), sh: Tree.Snapshot(U32, Array.new(U32, 15n, 0))) -> Checked(f, n, buf, cs):
  match ss sh:
    case Tuple{+src, Tuple{+es, u}} Tuple{+h0, Tuple{+eh, v}}:
      +vk : {LB.canonical(LB.Bytes{n, Tree.reify(U32, src)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, src), buf, es) : {LB.canonical(LB.Bytes{n, _}) == True{} : Bool}; valid)
      %es : Checked(f, n, _, cs)
      tree_law(f, n, src, h0, cs, vk, eh, e26, ee26, bound)

def eq_self(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(x, x), Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), Lemmas.u32_is_eq_nat(x, x)) : {_ == True{} : Bool}
  N.is_eq_refl(U32.to_nat(x))

def gz_public(+n: U32, +src: Tree.Tree<U32>, p: Checksum.Preserved(Bytes.Bytes, Bytes.Bytes{n, Tree.reify(U32, src)}, Hash.crc32(Bytes.Bytes{n, Tree.reify(U32, src)})), k: @cs:U32 -> Checked(Gzip{n}, n, Tree.reify(U32, src), cs)) -> {Z.gunzip(Z.gzip(Bytes.Bytes{n, Tree.reify(U32, src)})) == Some{Bytes.Bytes{n, Tree.reify(U32, src)}} : Maybe<&1, Bytes.Bytes>}:
  match p:
    case Checksum.Preserved{+a, +e}:
      -out : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, src)}
      +ok = Bool.and(U32.is_eq(a, crc(n, src)), U32.is_eq(n, n))
      done : {Z.keep(ok, out) == Some{out} : Maybe<&1, Bytes.Bytes>} = (
        %Equal.sym(Bytes.Bytes & U32, Hash.crc32(out), (out, a), e) : {Z.keep(Bool.and(U32.is_eq(a, Pair.snd(Bytes.Bytes, U32, _)), U32.is_eq(n, n)), out) == Some{out} : Maybe<&1, Bytes.Bytes>}
        %Equal.sym(Bool, U32.is_eq(a, a), True{}, eq_self(a)) : {Z.keep(Bool.and(_, U32.is_eq(n, n)), out) == Some{out} : Maybe<&1, Bytes.Bytes>}
        %Equal.sym(Bool, U32.is_eq(n, n), True{}, eq_self(n)) : {Z.keep(_, out) == Some{out} : Maybe<&1, Bytes.Bytes>}
        {==})
      %Equal.sym(Bytes.Bytes & U32, Hash.crc32(out), (out, a), e) : {Z.gunzip(Z.gz.hash(_)) == Some{out} : Maybe<&1, Bytes.Bytes>}
      Equal.trans(Maybe<&1, Bytes.Bytes>, Z.gunzip(Z.gz.put(out, a, n)), Z.keep(ok, out), Some{out}, k(a), done)

def zl_public(+n: U32, +src: Tree.Tree<U32>, p: Checksum.Preserved(Bytes.Bytes, Bytes.Bytes{n, Tree.reify(U32, src)}, Hash.adler32(Bytes.Bytes{n, Tree.reify(U32, src)})), k: @cs:U32 -> Checked(Zlib{}, n, Tree.reify(U32, src), cs)) -> {Z.unzlib(Z.zlib(Bytes.Bytes{n, Tree.reify(U32, src)})) == Some{Bytes.Bytes{n, Tree.reify(U32, src)}} : Maybe<&1, Bytes.Bytes>}:
  match p:
    case Checksum.Preserved{+a, +e}:
      -out : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, src)}
      +ok = U32.is_eq(a, adler(n, src))
      done : {Z.keep(ok, out) == Some{out} : Maybe<&1, Bytes.Bytes>} = (
        %Equal.sym(Bytes.Bytes & U32, Hash.adler32(out), (out, a), e) : {Z.keep(U32.is_eq(a, Pair.snd(Bytes.Bytes, U32, _)), out) == Some{out} : Maybe<&1, Bytes.Bytes>}
        %Equal.sym(Bool, U32.is_eq(a, a), True{}, eq_self(a)) : {Z.keep(_, out) == Some{out} : Maybe<&1, Bytes.Bytes>}
        {==})
      %Equal.sym(Bytes.Bytes & U32, Hash.adler32(out), (out, a), e) : {Z.unzlib(Z.zl.put(_)) == Some{out} : Maybe<&1, Bytes.Bytes>}
      Equal.trans(Maybe<&1, Bytes.Bytes>, Z.unzlib(Z.zl.put((out, a))), Z.keep(ok, out), Some{out}, k(a), done)

def Public(gz: Bool, +n: U32, -buf: Array<U32>) -> Type:
  match gz:
    case True{}:
      {Z.gunzip(Z.gzip(Bytes.Bytes{n, buf})) == Some{Bytes.Bytes{n, buf}} : Maybe<&1, Bytes.Bytes>}
    case False{}:
      {Z.unzlib(Z.zlib(Bytes.Bytes{n, buf})) == Some{Bytes.Bytes{n, buf}} : Maybe<&1, Bytes.Bytes>}

def public_law(gz: Bool, +n: U32, -buf: Array<U32>, +valid: {LB.canonical(LB.Bytes{n, buf}) == True{} : Bool}, +e26: Nat, +ee26: {e26 == 26n : Nat}, +bound: N.lt(U32.to_nat(n), Lemmas.pow2(e26)), ss: Tree.Snapshot(U32, buf), sh: Tree.Snapshot(U32, Array.new(U32, 15n, 0))) -> Public(gz, n, buf):
  match gz ss sh:
    case True{} Tuple{+src, Tuple{+es, _}} Tuple{+h0, Tuple{+eh, _}}:
      +vk : {LB.canonical(LB.Bytes{n, Tree.reify(U32, src)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, src), buf, es) : {LB.canonical(LB.Bytes{n, _}) == True{} : Bool}; valid)
      %es : Public(True{}, n, _)
      gz_public(n, src, Checksum.crc32(n, src), cs => tree_law(Gzip{n}, n, src, h0, cs, vk, eh, e26, ee26, bound))
    case False{} Tuple{+src, Tuple{+es, _}} Tuple{+h0, Tuple{+eh, _}}:
      +vk : {LB.canonical(LB.Bytes{n, Tree.reify(U32, src)}) == True{} : Bool} = (%Equal.sym(Array<U32>, Tree.reify(U32, src), buf, es) : {LB.canonical(LB.Bytes{n, _}) == True{} : Bool}; valid)
      %es : Public(False{}, n, _)
      zl_public(n, src, Checksum.adler32(n, src), cs => tree_law(Zlib{}, n, src, h0, cs, vk, eh, e26, ee26, bound))
