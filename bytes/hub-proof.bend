# Replay local proofs against the published bytes module that siblings import.
import Base
import ./bytes.bend as L
import ./append-proof.bend as Packed
import ./b64rt-proof.bend as RT
import ./b64-proof.bend as B64p
import ./put-proof.bend as Put
import ./slice-proof.bend as Slice
import ./reverse-proof.bend as Reverse
import ./buffer-proof.bend as Buffer
import ../lemmas/array.bend as Tree
import ../bits/field-proof.bend as Field
import bend-kit-bytes@0.4.3.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def hub(m: Maybe<&1, L.Bytes>) -> Maybe<&1, Bytes.Bytes>:
  match m:
    case None{}:
      None{}
    case Some{L.Bytes{len, buf}}:
      Some{Bytes.Bytes{len, buf}}

# ---- to_base64, through the bytes tree model

def peek(+t: Tree.Tree<U32>, +i: U32) -> {Bytes.peek(Tree.reify(U32, t), i) == (Tree.reify(U32, t), Packed.peek(t, i)) : Array<U32> & U32}:
  %Tree.tree_get(U32, t, U32.shrn(i, 2n)) : {Bytes.peek.of(Bytes.shift(i), _) == (Tree.reify(U32, t), Packed.peek(t, i)) : Array<U32> & U32}
  {==}

def ugo(n: Nat, +t: Tree.Tree<U32>, +j: U32, +up: Bool, +acc: U32, +v: U32) -> {Bytes.uint.go(n, (Tree.reify(U32, t), v), j, up, acc) == (Tree.reify(U32, t), RT.ugo(n, t, j, up, acc, v)) : Array<U32> & U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), Bytes.step(up, j)), (Tree.reify(U32, t), Packed.peek(t, Bytes.step(up, j))), peek(t, Bytes.step(up, j))) : {Bytes.uint.go(p, _, Bytes.step(up, j), up, ((acc << 8n) .|. v : U32)) == (Tree.reify(U32, t), RT.ugo(1n+p, t, j, up, acc, v)) : Array<U32> & U32}
      ugo(p, t, Bytes.step(up, j), up, ((acc << 8n) .|. v : U32), Packed.peek(t, Bytes.step(up, j)))

def u32le.join(+a: U32, +b: U32, +c: U32, +d: U32) -> U32:
  U32.or(U32.shln(U32.or(U32.shln(U32.or(U32.shln(U32.or(0, d), 8n), c), 8n), b), 8n), a)

# A bounded little-endian read observes exactly these four byte lanes.
def u32le.lanes(+len: U32, +t: Tree.Tree<U32>, +at: U32, +a: U32, +b: U32, +c: U32, +d: U32,
    fits: {Bytes.fits(len, at, 4) == True{} : Bool},
    ed: {Packed.peek(t, U32.sub(U32.add(at, 4), 1)) == d : U32},
    ec: {Packed.peek(t, Bytes.step(False{}, U32.sub(U32.add(at, 4), 1))) == c : U32},
    eb: {Packed.peek(t, Bytes.step(False{}, Bytes.step(False{}, U32.sub(U32.add(at, 4), 1)))) == b : U32},
    ea: {Packed.peek(t, Bytes.step(False{}, Bytes.step(False{}, Bytes.step(False{}, U32.sub(U32.add(at, 4), 1))))) == a : U32}) ->
    {Bytes.get.u32le(Bytes.Bytes{len, Tree.reify(U32, t)}, at) ==
      (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{u32le.join(a, b, c, d)}) : Bytes.Bytes & Maybe<&2, U32>}:
  +j = U32.sub(U32.add(at, 4), 1)
  +j2 = Bytes.step(False{}, j)
  +j1 = Bytes.step(False{}, j2)
  +j0 = Bytes.step(False{}, j1)
  -out : Bytes.Bytes & Maybe<&2, U32> = (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{u32le.join(a, b, c, d)})
  %Equal.sym(Bool, Bytes.fits(len, at, 4), True{}, fits) :
    {Bytes.uint.if(_, len, Tree.reify(U32, t), at, 4, False{}) == out : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), peek(t, j)) :
    {Bytes.get.some(len, Bytes.uint.go(4n, _, j, False{}, 0)) == out : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, Bytes.uint.go(4n, (Tree.reify(U32, t), Packed.peek(t, j)), j, False{}, 0),
    (Tree.reify(U32, t), RT.ugo(4n, t, j, False{}, 0, Packed.peek(t, j))), ugo(4n, t, j, False{}, 0, Packed.peek(t, j))) :
    {Bytes.get.some(len, _) == out : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(U32, Packed.peek(t, j), d, ed) :
    {(Bytes.Bytes{len, Tree.reify(U32, t)}, Some{u32le.join(Packed.peek(t, j0), Packed.peek(t, j1), Packed.peek(t, j2), _)}) == out : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(U32, Packed.peek(t, j2), c, ec) :
    {(Bytes.Bytes{len, Tree.reify(U32, t)}, Some{u32le.join(Packed.peek(t, j0), Packed.peek(t, j1), _, d)}) == out : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(U32, Packed.peek(t, j1), b, eb) :
    {(Bytes.Bytes{len, Tree.reify(U32, t)}, Some{u32le.join(Packed.peek(t, j0), _, c, d)}) == out : Bytes.Bytes & Maybe<&2, U32>}
  %Equal.sym(U32, Packed.peek(t, j0), a, ea) :
    {(Bytes.Bytes{len, Tree.reify(U32, t)}, Some{u32le.join(_, b, c, d)}) == out : Bytes.Bytes & Maybe<&2, U32>}
  {==}

def b64go(n: Nat, +t: Tree.Tree<U32>, +i: U32, +acc: String, +v: U32) -> {Bytes.b64.go(n, (Tree.reify(U32, t), v), i, acc) == RT.b64go_t(n, t, i, acc, v) : String}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +j = (i - 3 : U32)
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), peek(t, j)) : {Bytes.b64.go(p, Bytes.uint.go(3n, _, j, True{}, 0), j, RT.quad(v, acc)) == RT.b64go_t(1n+p, t, i, acc, v) : String}
      %Equal.sym(Array<U32> & U32, Bytes.uint.go(3n, (Tree.reify(U32, t), Packed.peek(t, j)), j, True{}, 0), (Tree.reify(U32, t), RT.gt(t, j)), ugo(3n, t, j, True{}, 0, Packed.peek(t, j))) : {Bytes.b64.go(p, _, j, RT.quad(v, acc)) == RT.b64go_t(1n+p, t, i, acc, v) : String}
      b64go(p, t, j, RT.quad(v, acc), RT.gt(t, j))

def model(+len: U32, +t: Tree.Tree<U32>) -> String:
  +q = (len / 3 : U32)
  +tt = (q * 3 : U32)
  +rem = (len - tt : U32)
  RT.b64go_t(U32.to_nat(q), t, (tt - 3 : U32), RT.endS(rem, RT.ugo(U32.to_nat(rem), t, tt, True{}, 0, Packed.peek(t, tt))), RT.gt(t, (tt - 3 : U32)))

def to_b64_tree(+len: U32, +t: Tree.Tree<U32>) -> {Bytes.to_base64(Bytes.Bytes{len, Tree.reify(U32, t)}) == model(len, t) : String}:
  +q = (len / 3 : U32)
  +tt = (q * 3 : U32)
  +rem = (len - tt : U32)
  +j = (tt - 3 : U32)
  +v0 = RT.ugo(U32.to_nat(rem), t, tt, True{}, 0, Packed.peek(t, tt))
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), tt), (Tree.reify(U32, t), Packed.peek(t, tt)), peek(t, tt)) : {Bytes.b64.tail(rem, tt, q, Bytes.uint.go(U32.to_nat(rem), _, tt, True{}, 0)) == model(len, t) : String}
  %Equal.sym(Array<U32> & U32, Bytes.uint.go(U32.to_nat(rem), (Tree.reify(U32, t), Packed.peek(t, tt)), tt, True{}, 0), (Tree.reify(U32, t), v0), ugo(U32.to_nat(rem), t, tt, True{}, 0, Packed.peek(t, tt))) : {Bytes.b64.tail(rem, tt, q, _) == model(len, t) : String}
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), peek(t, j)) : {Bytes.b64.go(U32.to_nat(q), Bytes.uint.go(3n, _, j, True{}, 0), j, RT.endS(rem, v0)) == model(len, t) : String}
  %Equal.sym(Array<U32> & U32, Bytes.uint.go(3n, (Tree.reify(U32, t), Packed.peek(t, j)), j, True{}, 0), (Tree.reify(U32, t), RT.gt(t, j)), ugo(3n, t, j, True{}, 0, Packed.peek(t, j))) : {Bytes.b64.go(U32.to_nat(q), _, j, RT.endS(rem, v0)) == model(len, t) : String}
  b64go(U32.to_nat(q), t, j, RT.endS(rem, v0), RT.gt(t, j))

def to_base64(+len: U32, +t: Tree.Tree<U32>) -> {L.to_base64(L.Bytes{len, Tree.reify(U32, t)}) == Bytes.to_base64(Bytes.Bytes{len, Tree.reify(U32, t)}) : String}:
  Equal.trans(String, L.to_base64(L.Bytes{len, Tree.reify(U32, t)}), model(len, t), Bytes.to_base64(Bytes.Bytes{len, Tree.reify(U32, t)}),
    RT.to_b64_tree(len, t), Equal.sym(String, Bytes.to_base64(Bytes.Bytes{len, Tree.reify(U32, t)}), model(len, t), to_b64_tree(len, t)))

# ---- from_base64, loop by loop; the arrays only ride along

def count(s: String, +n: U32) -> {L.count(s, n) == Bytes.count(s, n) : U32}:
  match s:
    case SNil{}:
      {==}
    case SCon{c, t}:
      count(t, (n + 1 : U32))

def pads(s: String, +run: U32) -> {L.b64.pads(s, run) == Bytes.b64.pads(s, run) : U32}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      pads(t, Bool.pick(U32, U32.is_eq(c, 61), (run + 1 : U32), 0))

def poke(+t: Tree.Tree<U32>, +i: U32, +v: U32) -> {Tree.reify(U32, Packed.poke(t, i, v)) == Bytes.poke(Tree.reify(U32, t), i, v) : Array<U32>}:
  %Tree.tree_get(U32, t, U32.shrn(i, 2n)) : {Tree.reify(U32, Packed.poke(t, i, v)) == Bytes.poke.of(i, v, _) : Array<U32>}
  Packed.set_bridge(t, U32.shrn(i, 2n), U32.or(U32.and(Tree.read(U32, t, U32.shrn(i, 2n)), U32.xor(U32.shln(255, Bytes.shift(i)), 4294967295)), U32.shln(Bytes.b8(v), Bytes.shift(i))))

def put(n: Nat, +t: Tree.Tree<U32>, +j: U32, +up: Bool, +v: U32) -> {Tree.reify(U32, Put.put.go(n, t, j, up, v)) == Bytes.put.go(n, Tree.reify(U32, t), j, up, v) : Array<U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %poke(t, j, v) : {Tree.reify(U32, Put.put.go(1n+p, t, j, up, v)) == Bytes.put.go(p, _, Bytes.step(up, j), up, U32.shrn(v, 8n)) : Array<U32>}
      put(p, Packed.poke(t, j, v), Bytes.step(up, j), up, U32.shrn(v, 8n))

def b64put(full: Bool, +t: Tree.Tree<U32>, +o: U32, +w: U32, +v: U32) -> {Tree.reify(U32, B64p.b64put_t(full, t, o, w, v)) == Bytes.b64.put(full, Tree.reify(U32, t), o, w, v) : Array<U32>}:
  match full:
    case True{}:
      put(U32.to_nat(w), t, (o + w - 1 : U32), False{}, U32.shrn(v, U32.to_nat(((3 - w) * 8 : U32))))
    case False{}:
      {==}

def unb64(+s: String, +t: Tree.Tree<U32>, +i: U32, +v: U32, +ok: Bool, +len: U32, +body: U32) ->
    {(Tree.reify(U32, B64p.unb64_t(s, t, i, v, len)), B64p.unb64_ok(s, i, ok, body)) == Bytes.unb64.go(s, Tree.reify(U32, t), i, v, ok, len, body) : Array<U32> & Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +rest}:
      +d = Bytes.b64.val(c)
      +v2 = ((v << 6n) .|. (d .&. 63) : U32)
      +o = ((i >> 2n) * 3 : U32)
      +full = U32.is_eq((i .&. 3 : U32), 3)
      +w = U32.min(3, (len - o : U32))
      +good = Bool.pick(Bool, U32.is_lt(i, body), U32.is_lt(d, 64), U32.is_eq(d, 64))
      %b64put(full, t, o, w, v2) : {(Tree.reify(U32, B64p.unb64_t(s, t, i, v, len)), B64p.unb64_ok(s, i, ok, body)) == Bytes.unb64.go(rest, _, (i + 1 : U32), v2, Bool.and(ok, good), len, body) : Array<U32> & Bool}
      unb64(rest, B64p.b64put_t(full, t, o, w, v2), (i + 1 : U32), v2, Bool.and(ok, good), len, body)

def depth(f: Nat, more: Bool, +w: U32, +d: Nat, +cap: U32) -> {L.depth.go(f, more, w, d, cap) == Bytes.depth.go(f, more, w, d, cap) : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      match more:
        case False{}:
          {==}
        case True{}:
          depth(p, U32.is_lt((cap * 2 : U32), w), w, 1n+d, (cap * 2 : U32))

def alloc(+n: U32) -> {L.alloc(n) == Bytes.alloc(n) : Array<U32>}:
  +w = Bytes.words(n)
  %depth(32n, U32.is_lt(1, w), w, 0n, 1) : {L.alloc(n) == Array.new(U32, _, 0) : Array<U32>}
  {==}

def decoded(+n: U32, r: Array<U32> & Bool) -> {hub(L.decoded(n, r)) == Bytes.decoded(n, r) : Maybe<&1, Bytes.Bytes>}:
  (a, ok) = r
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def unb64if(ok: Bool, +s: String, +n: U32, +pads: U32) -> {hub(L.unb64.if(ok, s, n, pads)) == Bytes.unb64.if(ok, s, n, pads) : Maybe<&1, Bytes.Bytes>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +len = ((n >> 2n) * 3 - pads : U32)
      +body = (n - pads : U32)
      +t0 = Packed.fresh(L.depth(L.words(len)))
      %alloc(len) : {hub(L.decoded(len, L.unb64.go(s, L.alloc(len), 0, 0, True{}, len, body))) == Bytes.decoded(len, Bytes.unb64.go(s, _, 0, 0, True{}, len, body)) : Maybe<&1, Bytes.Bytes>}
      %Packed.fresh_bridge(L.depth(L.words(len))) : {hub(L.decoded(len, L.unb64.go(s, _, 0, 0, True{}, len, body))) == Bytes.decoded(len, Bytes.unb64.go(s, _, 0, 0, True{}, len, body)) : Maybe<&1, Bytes.Bytes>}
      %unb64(s, t0, 0, 0, True{}, len, body) : {hub(L.decoded(len, L.unb64.go(s, Tree.reify(U32, t0), 0, 0, True{}, len, body))) == Bytes.decoded(len, _) : Maybe<&1, Bytes.Bytes>}
      %B64p.unb64_bridge(s, t0, 0, 0, True{}, len, body) : {hub(L.decoded(len, L.unb64.go(s, Tree.reify(U32, t0), 0, 0, True{}, len, body))) == Bytes.decoded(len, _) : Maybe<&1, Bytes.Bytes>}
      decoded(len, L.unb64.go(s, Tree.reify(U32, t0), 0, 0, True{}, len, body))

def from_base64(+s: String) -> {hub(L.from_base64(s)) == Bytes.from_base64(s) : Maybe<&1, Bytes.Bytes>}:
  %Equal.sym(U32 & U32, L.b64.size(s, 0, 0), (L.count(s, 0), L.b64.pads(s, 0)), B64p.size(s, 0, 0)) : {hub(L.b64.sized(s, _)) == Bytes.from_base64(s) : Maybe<&1, Bytes.Bytes>}
  %count(s, 0) : {hub(L.b64.sized(s, (L.count(s, 0), L.b64.pads(s, 0)))) == Bytes.unb64.if(Bool.and(U32.is_eq((_ .&. 3 : U32), 0), U32.is_le(Bytes.b64.pads(s, 0), 2)), s, _, Bytes.b64.pads(s, 0)) : Maybe<&1, Bytes.Bytes>}
  %pads(s, 0) : {hub(L.b64.sized(s, (L.count(s, 0), L.b64.pads(s, 0)))) == Bytes.unb64.if(Bool.and(U32.is_eq((L.count(s, 0) .&. 3 : U32), 0), U32.is_le(_, 2)), s, L.count(s, 0), _) : Maybe<&1, Bytes.Bytes>}
  unb64if(Bool.and(U32.is_eq((L.count(s, 0) .&. 3 : U32), 0), U32.is_le(L.b64.pads(s, 0), 2)), s, L.count(s, 0), L.b64.pads(s, 0))

# from_base64(to_base64(b)) == Some{b} on the hub import, from the checkout's proof.
def roundtrip.tree(+len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t), +limit: Nat, +hn4: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.from_base64(Bytes.to_base64(Bytes.Bytes{len, Tree.reify(U32, t)})) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}:
  +s = L.to_base64(L.Bytes{len, Tree.reify(U32, t)})
  %to_base64(len, t) : {Bytes.from_base64(_) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %from_base64(s) : {_ == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  Equal.cong(Maybe<&1, L.Bytes>, Maybe<&1, Bytes.Bytes>, m => hub(m), L.from_base64(s), Some{L.Bytes{len, Tree.reify(U32, t)}}, RT.roundtrip.tree(len, t, h, limit, hn4, hu))

# ---- the 64-entry sextet table: a per-char fact checked once per sextet holds for every encoder char

def table(~f: Nat -> Bool, n: Nat, +off: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(f(off), table(~f, p, 1n+off))

def table.at(~f: Nat -> Bool, n: Nat, i: Nat, +off: Nat, h: MNat.lt(i, n), e: {table(~f, n, off) == True{} : Bool}) ->
    {f(Nat.add(off, i)) == True{} : Bool}:
  match n i:
    case 0n j:
      Empty.absurd({f(Nat.add(off, j)) == True{} : Bool}, MNat.lt_zero(j)(h))
    case 1n+ +p 0n:
      %Equal.sym(Nat, Nat.add(off, 0n), off, MNat.add_zero(off)) : {f(_) == True{} : Bool}
      MBool.eq_true_of_and_left(f(off), table(~f, p, 1n+off), e)
    case 1n+ +p 1n+ +j:
      %Equal.sym(Nat, Nat.add(off, 1n+j), 1n+Nat.add(off, j), MNat.add_succ(off, j)) : {f(_) == True{} : Bool}
      table.at(~f, p, j, 1n+off, h, MBool.eq_true_of_and_right(f(off), table(~f, p, 1n+off), e))

def sextet.lt(+v: U32) -> MNat.lt(U32.to_nat(U32.and(v, 63)), 64n):
  (%Equal.sym(Nat, U32.to_nat(U32.and(v, 63)), Nat.mod(U32.to_nat(v), 64n), Field.mask_mod(v, 6, {==})) : MNat.lt(_, 64n)
   MNat.mod_lt(U32.to_nat(v), 63n))

# String packing, for codecs built on the same Bytes writer.
def flush.same(full: Bool, -a: Array<U32>, +k: U32, +w: U32) ->
    {L.flush(full, a, k, w) == Bytes.flush(full, a, k, w) : Array<U32>}:
  match full:
    case True{}:
      {==}
    case False{}:
      {==}

def from_string.go(+s: String, -a: Array<U32>, +n: U32, +w: U32) ->
    {L.from.go(s, a, n, w) == Bytes.from.go(s, a, n, w) : Array<U32>}:
  match s:
    case SNil{}:
      +r = (n .&. 3 : U32)
      flush.same(U32.is_ne(r, 0), a, (n >> 2n : U32), U32.shrn(w, U32.to_nat((((4 - r) .&. 3) * 8 : U32))))
    case SCon{Chr{+c}, +t}:
      +k = (n >> 2n : U32)
      +v = ((w >> 8n) .|. (Bytes.b8(c) << 24n) : U32)
      +f = U32.is_eq((n .&. 3 : U32), 3)
      +rem = Bool.pick(U32, f, 0, v)
      %flush.same(f, a, k, v) : {L.from.go(t, L.flush(f, a, k, v), (n + 1 : U32), rem) == Bytes.from.go(t, _, (n + 1 : U32), rem) : Array<U32>}
      from_string.go(t, L.flush(f, a, k, v), (n + 1 : U32), rem)

def from_string.tree(+s: String) ->
    {Bytes.from_string(s) == Bytes.Bytes{L.count(s, 0), Tree.reify(U32, Packed.from_string(s))} : Bytes.Bytes}:
  +n = L.count(s, 0)
  %count(s, 0) : {Bytes.Bytes{_, Bytes.from.go(s, Bytes.alloc(_), 0, 0)} == Bytes.Bytes{n, Tree.reify(U32, Packed.from_string(s))} : Bytes.Bytes}
  %alloc(n) : {Bytes.Bytes{n, Bytes.from.go(s, _, 0, 0)} == Bytes.Bytes{n, Tree.reify(U32, Packed.from_string(s))} : Bytes.Bytes}
  %from_string.go(s, L.alloc(n), 0, 0) : {Bytes.Bytes{n, _} == Bytes.Bytes{n, Tree.reify(U32, Packed.from_string(s))} : Bytes.Bytes}
  %Packed.fresh_bridge(L.depth(L.words(n))) : {Bytes.Bytes{n, L.from.go(s, _, 0, 0)} == Bytes.Bytes{n, Tree.reify(U32, Packed.from_string(s))} : Bytes.Bytes}
  Equal.cong(Array<U32>, Bytes.Bytes, a => Bytes.Bytes{n, a},
    L.from.go(s, Tree.reify(U32, Packed.alloc(n)), 0, 0), Tree.reify(U32, Packed.from_string(s)),
    Packed.from.go_bridge(s, Packed.alloc(n), 0, 0))

# ---- append and slice, through the shared packed tree model

def copy.go_bridge(n: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +d: U32, +v: U32) -> {Bytes.copy.go(n, (Tree.reify(U32, src), v), Tree.reify(U32, dst), s, d) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.go(n, src, dst, s, d, v))) : Array<U32> & Array<U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, src), U32.add(s, 1)), (Tree.reify(U32, src), Packed.peek(src, U32.add(s, 1))), peek(src, U32.add(s, 1))) : {Bytes.copy.go(p, _, Bytes.poke(Tree.reify(U32, dst), d, v), U32.add(s, 1), U32.add(d, 1)) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.go(n, src, dst, s, d, v))) : Array<U32> & Array<U32>}
      %Equal.sym(Array<U32>, Bytes.poke(Tree.reify(U32, dst), d, v), Tree.reify(U32, Packed.poke(dst, d, v)), Equal.sym(Array<U32>, Tree.reify(U32, Packed.poke(dst, d, v)), Bytes.poke(Tree.reify(U32, dst), d, v), poke(dst, d, v))) : {Bytes.copy.go(p, (Tree.reify(U32, src), Packed.peek(src, U32.add(s, 1))), _, U32.add(s, 1), U32.add(d, 1)) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.go(n, src, dst, s, d, v))) : Array<U32> & Array<U32>}
      copy.go_bridge(p, src, Packed.poke(dst, d, v), U32.add(s, 1), U32.add(d, 1), Packed.peek(src, U32.add(s, 1)))

def copy.bytes_bridge(+m: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +d: U32) -> {Bytes.copy.bytes(m, Tree.reify(U32, src), Tree.reify(U32, dst), s, d) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.bytes(m, src, dst, s, d))) : Array<U32> & Array<U32>}:
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, src), s), (Tree.reify(U32, src), Packed.peek(src, s)), peek(src, s)) : {Bytes.copy.go(U32.to_nat(m), _, Tree.reify(U32, dst), s, d) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.bytes(m, src, dst, s, d))) : Array<U32> & Array<U32>}
  copy.go_bridge(U32.to_nat(m), src, dst, s, d, Packed.peek(src, s))

def copy.words_bridge(n: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +d: U32, +w: U32) -> {Bytes.copy.words(n, (Tree.reify(U32, src), w), Tree.reify(U32, dst), s, d) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.words(n, src, dst, s, d, w))) : Array<U32> & Array<U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Tree.tree_get(U32, src, U32.add(s, 1)) : {Bytes.copy.words(p, _, Array.set(U32, Tree.reify(U32, dst), d, w), U32.add(s, 1), U32.add(d, 1)) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.words(n, src, dst, s, d, w))) : Array<U32> & Array<U32>}
      %Packed.set_bridge(dst, d, w) : {Bytes.copy.words(p, (Tree.reify(U32, src), Tree.read(U32, src, U32.add(s, 1))), _, U32.add(s, 1), U32.add(d, 1)) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.words(n, src, dst, s, d, w))) : Array<U32> & Array<U32>}
      copy.words_bridge(p, src, Packed.set(dst, d, w), U32.add(s, 1), U32.add(d, 1), Tree.read(U32, src, U32.add(s, 1)))

def copy.shift_bridge(n: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +lo: Nat, +hi: Nat, +prev: U32, +k: U32, +d: U32, +w: U32) -> {Bytes.copy.shift(n, lo, hi, prev, (Tree.reify(U32, src), w), Tree.reify(U32, dst), k, d) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.shift(n, src, dst, lo, hi, prev, k, d, w))) : Array<U32> & Array<U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Tree.tree_get(U32, src, U32.add(k, 1)) : {Bytes.copy.shift(p, lo, hi, w, _, Array.set(U32, Tree.reify(U32, dst), d, U32.or(U32.shrn(prev, lo), U32.shln(w, hi))), U32.add(k, 1), U32.add(d, 1)) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.shift(n, src, dst, lo, hi, prev, k, d, w))) : Array<U32> & Array<U32>}
      %Packed.set_bridge(dst, d, U32.or(U32.shrn(prev, lo), U32.shln(w, hi))) : {Bytes.copy.shift(p, lo, hi, w, (Tree.reify(U32, src), Tree.read(U32, src, U32.add(k, 1))), _, U32.add(k, 1), U32.add(d, 1)) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.shift(n, src, dst, lo, hi, prev, k, d, w))) : Array<U32> & Array<U32>}
      copy.shift_bridge(p, src, Packed.set(dst, d, U32.or(U32.shrn(prev, lo), U32.shln(w, hi))), lo, hi, w, U32.add(k, 1), U32.add(d, 1), Tree.read(U32, src, U32.add(k, 1)))

def copy.shift.at_bridge(+w: U32, +lo: U32, +k: U32, +d: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>) -> {Bytes.copy.shift.at(w, lo, k, d, Array.get(U32, Tree.reify(U32, src), k), Tree.reify(U32, dst)) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.shift.at(w, lo, k, d, src, dst))) : Array<U32> & Array<U32>}:
  %Tree.tree_get(U32, src, k) : {Bytes.copy.shift.at(w, lo, k, d, _, Tree.reify(U32, dst)) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.shift.at(w, lo, k, d, src, dst))) : Array<U32> & Array<U32>}
  %Tree.tree_get(U32, src, U32.add(k, 1)) : {Bytes.copy.shift(U32.to_nat(w), U32.to_nat(lo), U32.to_nat(U32.sub(32, lo)), Tree.read(U32, src, k), _, Tree.reify(U32, dst), U32.add(k, 1), d) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.shift.at(w, lo, k, d, src, dst))) : Array<U32> & Array<U32>}
  copy.shift_bridge(U32.to_nat(w), src, dst, U32.to_nat(lo), U32.to_nat(U32.sub(32, lo)), Tree.read(U32, src, k), U32.add(k, 1), d, Tree.read(U32, src, U32.add(k, 1)))

def copy.pick_bridge(aligned: Bool, +m: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +d: U32) -> {Bytes.copy.pick(aligned, m, Tree.reify(U32, src), Tree.reify(U32, dst), s, d) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.pick(aligned, m, src, dst, s, d))) : Array<U32> & Array<U32>}:
  match aligned:
    case True{}:
      +w = U32.shrn(m, 2n)
      +k = U32.mul(w, 4)
      %Tree.tree_get(U32, src, U32.shrn(s, 2n)) : {Bytes.copy.tail(U32.sub(m, k), U32.add(s, k), U32.add(d, k), Bytes.copy.words(U32.to_nat(w), _, Tree.reify(U32, dst), U32.shrn(s, 2n), U32.shrn(d, 2n))) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.pick(True{}, m, src, dst, s, d))) : Array<U32> & Array<U32>}
      %Equal.sym(Array<U32> & Array<U32>, Bytes.copy.words(U32.to_nat(w), (Tree.reify(U32, src), Tree.read(U32, src, U32.shrn(s, 2n))), Tree.reify(U32, dst), U32.shrn(s, 2n), U32.shrn(d, 2n)), (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.words(U32.to_nat(w), src, dst, U32.shrn(s, 2n), U32.shrn(d, 2n), Tree.read(U32, src, U32.shrn(s, 2n))))), copy.words_bridge(U32.to_nat(w), src, dst, U32.shrn(s, 2n), U32.shrn(d, 2n), Tree.read(U32, src, U32.shrn(s, 2n)))) : {Bytes.copy.tail(U32.sub(m, k), U32.add(s, k), U32.add(d, k), _) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.pick(True{}, m, src, dst, s, d))) : Array<U32> & Array<U32>}
      copy.bytes_bridge(U32.sub(m, k), src, Packed.copy.words(U32.to_nat(w), src, dst, U32.shrn(s, 2n), U32.shrn(d, 2n), Tree.read(U32, src, U32.shrn(s, 2n))), U32.add(s, k), U32.add(d, k))
    case False{}:
      +w = U32.shrn(m, 2n)
      +k = U32.mul(w, 4)
      +lo = U32.mul(U32.and(s, 3), 8)
      %Equal.sym(Array<U32> & Array<U32>, Bytes.copy.shift.at(w, lo, U32.shrn(s, 2n), U32.shrn(d, 2n), Array.get(U32, Tree.reify(U32, src), U32.shrn(s, 2n)), Tree.reify(U32, dst)), (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.shift.at(w, lo, U32.shrn(s, 2n), U32.shrn(d, 2n), src, dst))), copy.shift.at_bridge(w, lo, U32.shrn(s, 2n), U32.shrn(d, 2n), src, dst)) : {Bytes.copy.tail(U32.sub(m, k), U32.add(s, k), U32.add(d, k), _) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.pick(False{}, m, src, dst, s, d))) : Array<U32> & Array<U32>}
      copy.bytes_bridge(U32.sub(m, k), src, Packed.copy.shift.at(w, lo, U32.shrn(s, 2n), U32.shrn(d, 2n), src, dst), U32.add(s, k), U32.add(d, k))

def copy.lead_bridge(short: Bool, +m: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +d: U32) -> {Bytes.copy.lead(short, m, Tree.reify(U32, src), Tree.reify(U32, dst), s, d) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.lead(short, m, src, dst, s, d))) : Array<U32> & Array<U32>}:
  match short:
    case True{}:
      copy.bytes_bridge(m, src, dst, s, d)
    case False{}:
      +h = U32.sub(4, U32.and(d, 3))
      %Equal.sym(Array<U32> & Array<U32>, Bytes.copy.bytes(h, Tree.reify(U32, src), Tree.reify(U32, dst), s, d), (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.bytes(h, src, dst, s, d))), copy.bytes_bridge(h, src, dst, s, d)) : {Bytes.copy.rest(h, m, s, d, _) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.lead(False{}, m, src, dst, s, d))) : Array<U32> & Array<U32>}
      copy.pick_bridge(U32.is_eq(U32.and(U32.add(s, h), 3), 0), U32.sub(m, h), src, Packed.copy.bytes(h, src, dst, s, d), U32.add(s, h), U32.add(d, h))

def copy.dst_bridge(aligned: Bool, +m: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +d: U32) -> {Bytes.copy.dst(aligned, m, Tree.reify(U32, src), Tree.reify(U32, dst), s, d) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy.dst(aligned, m, src, dst, s, d))) : Array<U32> & Array<U32>}:
  match aligned:
    case False{}:
      copy.lead_bridge(U32.is_lt(m, 8), m, src, dst, s, d)
    case True{}:
      copy.pick_bridge(U32.is_eq(U32.and(s, 3), 0), m, src, dst, s, d)

def copy_bridge(+m: U32, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +d: U32) -> {Bytes.copy(m, Tree.reify(U32, src), Tree.reify(U32, dst), s, d) == (Tree.reify(U32, src), Tree.reify(U32, Packed.copy(m, src, dst, s, d))) : Array<U32> & Array<U32>}:
  copy.dst_bridge(U32.is_eq(U32.and(d, 3), 0), m, src, dst, s, d)
def alloc.model(+n: U32) -> {Tree.reify(U32, Packed.alloc(n)) == Bytes.alloc(n) : Array<U32>}:
  Equal.trans(Array<U32>, Tree.reify(U32, Packed.alloc(n)), L.alloc(n), Bytes.alloc(n), Packed.fresh_bridge(L.depth(L.words(n))), alloc(n))

def room(+len: U32, +n: U32) -> {Bytes.room(len, n) == L.room(len, n) : Bool}:
  %depth(32n, U32.is_lt(1, L.words(len)), L.words(len), 0n, 1) :
    {U32.is_le(L.words(n), U32.shln(1, _)) == L.room(len, n) : Bool}
  {==}

def grow.if_bridge(fits: Bool, +len: U32, +t: Tree.Tree<U32>, +n: U32) -> {Bytes.grow.if(fits, len, Tree.reify(U32, t), n) == Tree.reify(U32, Packed.grow.if(fits, len, t, n)) : Array<U32>}:
  match fits:
    case True{}:
      {==}
    case False{}:
      %alloc.model(n) : {Bytes.dst(Bytes.copy(len, Tree.reify(U32, t), _, 0, 0)) == Tree.reify(U32, Packed.grow.if(False{}, len, t, n)) : Array<U32>}
      Equal.cong(Array<U32> & Array<U32>, Array<U32>, Bytes.dst, Bytes.copy(len, Tree.reify(U32, t), Tree.reify(U32, Packed.alloc(n)), 0, 0), (Tree.reify(U32, t), Tree.reify(U32, Packed.copy(len, t, Packed.alloc(n), 0, 0))), copy_bridge(len, t, Packed.alloc(n), 0, 0))

def grow_bridge(+len: U32, +t: Tree.Tree<U32>, +n: U32) -> {Bytes.grow(len, Tree.reify(U32, t), n) == Tree.reify(U32, Packed.grow(len, t, n)) : Array<U32>}:
  %Equal.sym(Bool, Bytes.room(len, n), L.room(len, n), room(len, n)) :
    {Bytes.grow.if(_, len, Tree.reify(U32, t), n) == Tree.reify(U32, Packed.grow(len, t, n)) : Array<U32>}
  grow.if_bridge(L.room(len, n), len, t, n)

def append_bridge(+la: U32, +a: Tree.Tree<U32>, +lb: U32, +b: Tree.Tree<U32>) -> {Bytes.append(Bytes.Bytes{la, Tree.reify(U32, a)}, Bytes.Bytes{lb, Tree.reify(U32, b)}) == Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))} : Bytes.Bytes}:
  %Equal.sym(Array<U32>, Bytes.grow(la, Tree.reify(U32, a), U32.add(la, lb)), Tree.reify(U32, Packed.grow(la, a, U32.add(la, lb))), grow_bridge(la, a, U32.add(la, lb))) : {Bytes.Bytes{U32.add(la, lb), Bytes.dst(Bytes.copy(lb, Tree.reify(U32, b), _, 0, la))} == Bytes.Bytes{U32.add(la, lb), Tree.reify(U32, Packed.append(la, a, lb, b))} : Bytes.Bytes}
  Equal.cong(Array<U32> & Array<U32>, Bytes.Bytes, r => Bytes.Bytes{U32.add(la, lb), Bytes.dst(r)}, Bytes.copy(lb, Tree.reify(U32, b), Tree.reify(U32, Packed.grow(la, a, U32.add(la, lb))), 0, la), (Tree.reify(U32, b), Tree.reify(U32, Packed.append(la, a, lb, b))), copy_bridge(lb, b, Packed.grow(la, a, U32.add(la, lb)), 0, la))

def slice_bridge(+len: U32, +t: Tree.Tree<U32>, +start: U32, +n: U32) -> {Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{Slice.slice_count(start, n, len), Tree.reify(U32, Slice.slice_tree(start, n, len, t))}) : Bytes.Bytes & Bytes.Bytes}:
  +s1 = Slice.slice_start(start, len)
  +m = Slice.slice_count(start, n, len)
  +z = Packed.alloc(m)
  %alloc.model(m) : {Bytes.slice.fin(len, m, Bytes.copy(m, Tree.reify(U32, t), _, s1, 0)) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{m, Tree.reify(U32, Slice.slice_tree(start, n, len, t))}) : Bytes.Bytes & Bytes.Bytes}
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(m, Tree.reify(U32, t), Tree.reify(U32, z), s1, 0), (Tree.reify(U32, t), Tree.reify(U32, Packed.copy(m, t, z, s1, 0))), copy_bridge(m, t, z, s1, 0)) : {Bytes.slice.fin(len, m, _) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{m, Tree.reify(U32, Slice.slice_tree(start, n, len, t))}) : Bytes.Bytes & Bytes.Bytes}
  {==}

def to_hub(b: L.Bytes) -> Bytes.Bytes:
  L.Bytes{len, buf} = b
  Bytes.Bytes{len, buf}

def slice.same(+len: U32, +t: Tree.Tree<U32>, +start: U32, +n: U32) ->
    {Bytes.snd(Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n)) ==
      to_hub(L.snd(L.slice(L.Bytes{len, Tree.reify(U32, t)}, start, n))) : Bytes.Bytes}:
  +m = Slice.slice_count(start, n, len)
  +out = Slice.slice_tree(start, n, len, t)
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, t)}, start, n),
    (Bytes.Bytes{len, Tree.reify(U32, t)}, Bytes.Bytes{m, Tree.reify(U32, out)}), slice_bridge(len, t, start, n)) :
    {Bytes.snd(_) == to_hub(L.snd(L.slice(L.Bytes{len, Tree.reify(U32, t)}, start, n))) : Bytes.Bytes}
  %Equal.sym(L.Bytes & L.Bytes, L.slice(L.Bytes{len, Tree.reify(U32, t)}, start, n),
    (L.Bytes{len, Tree.reify(U32, t)}, L.Bytes{m, Tree.reify(U32, out)}), Slice.slice_bridge(len, t, start, n)) :
    {Bytes.Bytes{m, Tree.reify(U32, out)} == to_hub(L.snd(_)) : Bytes.Bytes}
  {==}

def to_string.go(n: Nat, +t: Tree.Tree<U32>, +i: U32, +acc: String, +v: U32) ->
    {Bytes.to.go(n, (Tree.reify(U32, t), v), i, acc) == Packed.to.go(n, t, i, acc, v) : String}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +j = U32.sub(i, 1)
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), peek(t, j)) :
        {Bytes.to.go(p, _, j, SCon{Chr{v}, acc}) == Packed.to.go(n, t, i, acc, v) : String}
      to_string.go(p, t, j, SCon{Chr{v}, acc}, Packed.peek(t, j))

def to_string.tree(+len: U32, +t: Tree.Tree<U32>) -> {Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}) == Packed.to_string(len, t) : String}:
  +i = U32.sub(len, 1)
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), Packed.peek(t, i)), peek(t, i)) :
    {Bytes.to.go(U32.to_nat(len), _, i, SNil{}) == Packed.to_string(len, t) : String}
  to_string.go(U32.to_nat(len), t, i, SNil{}, Packed.peek(t, i))

# Bridge the linked package's append back to the checked packed string model.
def append.string_bridge(+a: String, +b: String) ->
    {Bytes.to_string(Bytes.append(Bytes.from_string(a), Bytes.from_string(b))) ==
      L.to_string(L.append(L.from_string(a), L.from_string(b))) : String}:
  +la = L.count(a, 0)
  +lb = L.count(b, 0)
  +ta = Packed.from_string(a)
  +tb = Packed.from_string(b)
  +n = U32.add(la, lb)
  +t = Packed.append(la, ta, lb, tb)
  +model = Packed.to_string(n, t)
  %Equal.sym(String, L.to_string(L.append(L.from_string(a), L.from_string(b))), model,
      Packed.canonical_bridge(a, b)) :
    {Bytes.to_string(Bytes.append(Bytes.from_string(a), Bytes.from_string(b))) == _ : String}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(a), Bytes.Bytes{la, Tree.reify(U32, ta)}, from_string.tree(a)) :
    {Bytes.to_string(Bytes.append(_, Bytes.from_string(b))) == model : String}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(b), Bytes.Bytes{lb, Tree.reify(U32, tb)}, from_string.tree(b)) :
    {Bytes.to_string(Bytes.append(Bytes.Bytes{la, Tree.reify(U32, ta)}, _)) == model : String}
  %Equal.sym(Bytes.Bytes, Bytes.append(Bytes.Bytes{la, Tree.reify(U32, ta)}, Bytes.Bytes{lb, Tree.reify(U32, tb)}),
      Bytes.Bytes{n, Tree.reify(U32, t)}, append_bridge(la, ta, lb, tb)) :
    {Bytes.to_string(_) == model : String}
  to_string.tree(n, t)

def append.string(+a: String, +b: String, +limit: Nat,
    hn: MNat.lt(Nat.add(Nat.add(String.length(a), String.length(b)), 3n), limit),
    hu: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.to_string(Bytes.append(Bytes.from_string(a), Bytes.from_string(b))) == Packed.mask(a) ++ Packed.mask(b) : String}:
  Equal.trans(String, Bytes.to_string(Bytes.append(Bytes.from_string(a), Bytes.from_string(b))),
    L.to_string(L.append(L.from_string(a), L.from_string(b))), Packed.mask(a) ++ Packed.mask(b),
    append.string_bridge(a, b), Buffer.canonical_append(a, b, limit, hn, hu))

# Search rejects a bad first byte without reading the next one.
# On a miss the old lookahead returns the same array, regardless of the tail.
def find_tail_eq(same: Bool, +tail: String, +t: Tree.Tree<U32>, +j: U32) ->
    {Bytes.find.tail(same, Tree.reify(U32, t), tail, j) ==
      Bytes.at.go(tail, same, Bytes.peek(Tree.reify(U32, t), j), j) : Array<U32> & Bool}:
  match same tail:
    case True{} _:
      {==}
    case False{} SNil{}:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), peek(t, j)) :
        {(Tree.reify(U32, t), False{}) == Bytes.at.go("", False{}, _, j) : Array<U32> & Bool}
      {==}
    case False{} SCon{Chr{c}, rest}:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), peek(t, j)) :
        {(Tree.reify(U32, t), False{}) == Bytes.at.go(SCon{Chr{c}, rest}, False{}, _, j) : Array<U32> & Bool}
      {==}

def find_check_eq(+needle: String, +t: Tree.Tree<U32>, +i: U32) ->
    {Bytes.find.check(Tree.reify(U32, t), needle, i) == Bytes.at(Tree.reify(U32, t), needle, i) : Array<U32> & Bool}:
  match needle:
    case SNil{}:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), Packed.peek(t, i)), peek(t, i)) :
        {(Tree.reify(U32, t), True{}) == Bytes.at.go("", True{}, _, i) : Array<U32> & Bool}
      {==}
    case SCon{Chr{c}, tail}:
      +j = U32.add(i, 1)
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), Packed.peek(t, i)), peek(t, i)) :
        {Bytes.find.head(_, c, tail, j) == Bytes.at.go(SCon{Chr{c}, tail}, True{}, _, i) : Array<U32> & Bool}
      find_tail_eq(U32.is_eq(Packed.peek(t, i), c), tail, t, j)

def find_match(+needle: String, +t: Tree.Tree<U32>, +i: U32) -> Bool:
  match needle:
    case SNil{}:
      True{}
    case SCon{Chr{c}, tail}:
      Bool.and(U32.is_eq(Packed.peek(t, i), c), find_match(tail, t, U32.add(i, 1)))

def find_match_go(+needle: String, ok: Bool, +t: Tree.Tree<U32>, +i: U32) ->
    {Bytes.at.go(needle, ok, (Tree.reify(U32, t), Packed.peek(t, i)), i) ==
      (Tree.reify(U32, t), Bool.and(ok, find_match(needle, t, i))) : Array<U32> & Bool}:
  match needle ok:
    case SNil{} False{}:
      {==}
    case SNil{} True{}:
      {==}
    case SCon{Chr{c}, tail} False{}:
      {==}
    case SCon{Chr{c}, tail} True{}:
      +j = U32.add(i, 1)
      +same = U32.is_eq(Packed.peek(t, i), c)
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), peek(t, j)) :
        {Bytes.at.go(tail, same, _, j) == (Tree.reify(U32, t), Bool.and(same, find_match(tail, t, j))) : Array<U32> & Bool}
      find_match_go(tail, same, t, j)

def find_match_bridge(+needle: String, +t: Tree.Tree<U32>, +i: U32) ->
    {Bytes.at(Tree.reify(U32, t), needle, i) == (Tree.reify(U32, t), find_match(needle, t, i)) : Array<U32> & Bool}:
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), Packed.peek(t, i)), peek(t, i)) :
    {Bytes.at.go(needle, True{}, _, i) == (Tree.reify(U32, t), find_match(needle, t, i)) : Array<U32> & Bool}
  find_match_go(needle, True{}, t, i)

def find_index(f: Nat, hit: Bool, +t: Tree.Tree<U32>, +needle: String, +i: U32, +up: Bool) -> Maybe<&2, U32>:
  match f hit:
    case _ True{}:
      Some{i}
    case 0n False{}:
      None{}
    case 1n+p False{}:
      +next = Bytes.step(up, i)
      find_index(p, find_match(needle, t, next), t, needle, next, up)

def find_index_go(f: Nat, hit: Bool, +t: Tree.Tree<U32>, +needle: String, +i: U32, +up: Bool) ->
    {Bytes.find.go(f, (Tree.reify(U32, t), hit), needle, i, up) ==
      (Tree.reify(U32, t), find_index(f, hit, t, needle, i, up)) : Array<U32> & Maybe<&2, U32>}:
  match f hit:
    case 0n False{}:
      {==}
    case 0n True{}:
      {==}
    case 1n+p True{}:
      {==}
    case 1n+p False{}:
      +next = Bytes.step(up, i)
      %Equal.sym(Array<U32> & Bool, Bytes.find.check(Tree.reify(U32, t), needle, next),
          Bytes.at(Tree.reify(U32, t), needle, next), find_check_eq(needle, t, next)) :
        {Bytes.find.go(p, _, needle, next, up) ==
          (Tree.reify(U32, t), find_index(p, find_match(needle, t, next), t, needle, next, up)) : Array<U32> & Maybe<&2, U32>}
      %Equal.sym(Array<U32> & Bool, Bytes.at(Tree.reify(U32, t), needle, next),
          (Tree.reify(U32, t), find_match(needle, t, next)), find_match_bridge(needle, t, next)) :
        {Bytes.find.go(p, _, needle, next, up) ==
          (Tree.reify(U32, t), find_index(p, find_match(needle, t, next), t, needle, next, up)) : Array<U32> & Maybe<&2, U32>}
      find_index_go(p, find_match(needle, t, next), t, needle, next, up)

def find_tree_at(none: Bool, +len: U32, +t: Tree.Tree<U32>, +needle: String, +i: U32, +f: U32, +up: Bool) -> Maybe<&2, U32>:
  match none:
    case True{}:
      None{}
    case False{}:
      find_index(U32.to_nat(f), find_match(needle, t, i), t, needle, i, up)

def find_tree_at_bridge(none: Bool, +len: U32, +t: Tree.Tree<U32>, +needle: String, +i: U32, +f: U32, +up: Bool) ->
    {Bytes.find.at(none, len, Tree.reify(U32, t), needle, i, f, up) ==
      (Bytes.Bytes{len, Tree.reify(U32, t)}, find_tree_at(none, len, t, needle, i, f, up)) : Bytes.Bytes & Maybe<&2, U32>}:
  match none:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Array<U32> & Bool, Bytes.at(Tree.reify(U32, t), needle, i),
          (Tree.reify(U32, t), find_match(needle, t, i)), find_match_bridge(needle, t, i)) :
        {Bytes.find.fin(len, Bytes.find.go(U32.to_nat(f), _, needle, i, up)) ==
          (Bytes.Bytes{len, Tree.reify(U32, t)}, find_tree_at(False{}, len, t, needle, i, f, up)) : Bytes.Bytes & Maybe<&2, U32>}
      Equal.cong(Array<U32> & Maybe<&2, U32>, Bytes.Bytes & Maybe<&2, U32>, x => Bytes.find.fin(len, x),
        Bytes.find.go(U32.to_nat(f), (Tree.reify(U32, t), find_match(needle, t, i)), needle, i, up),
        (Tree.reify(U32, t), find_tree_at(False{}, len, t, needle, i, f, up)),
        find_index_go(U32.to_nat(f), find_match(needle, t, i), t, needle, i, up))

def find_from_tree(+len: U32, +t: Tree.Tree<U32>, +needle: String, +start: U32) -> Maybe<&2, U32>:
  +m = Bytes.count(needle, 0)
  +last = U32.sub(len, m)
  find_tree_at(Bool.or(U32.is_lt(len, m), U32.is_lt(last, start)), len, t, needle, start, U32.sub(last, start), True{})

def find_from_bridge(+len: U32, +t: Tree.Tree<U32>, +needle: String, +start: U32) ->
    {Bytes.find.from(Bytes.Bytes{len, Tree.reify(U32, t)}, needle, start) ==
      (Bytes.Bytes{len, Tree.reify(U32, t)}, find_from_tree(len, t, needle, start)) : Bytes.Bytes & Maybe<&2, U32>}:
  +m = Bytes.count(needle, 0)
  +last = U32.sub(len, m)
  find_tree_at_bridge(Bool.or(U32.is_lt(len, m), U32.is_lt(last, start)), len, t, needle, start, U32.sub(last, start), True{})

def to_string.same(+len: U32, +t: Tree.Tree<U32>) ->
    {Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}) == L.to_string(L.Bytes{len, Tree.reify(U32, t)}) : String}:
  +s = Packed.to_string(len, t)
  Equal.trans(String, Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), s, L.to_string(L.Bytes{len, Tree.reify(U32, t)}),
    to_string.tree(len, t), Equal.sym(String, L.to_string(L.Bytes{len, Tree.reify(U32, t)}), s, Packed.to_bridge(len, t)))

def slice.string(+len: U32, +t: Tree.Tree<U32>, +i: U32, +n: U32,
    canonical: {L.canonical(L.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}, +limit: Nat,
    +bound: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.to_string(Bytes.Bytes{Slice.slice_count(i, n, len), Tree.reify(U32, Slice.slice_tree(i, n, len, t))}) ==
      String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(i)), U32.to_nat(n)) : String}:
  +il = U32.to_nat(i)
  +nl = U32.to_nat(n)
  +m = Slice.slice_count(i, n, len)
  +out = Slice.slice_tree(i, n, len, t)
  %Equal.sym(String, Bytes.to_string(Bytes.Bytes{m, Tree.reify(U32, out)}), L.to_string(L.Bytes{m, Tree.reify(U32, out)}), to_string.same(m, out)) :
    {_ == String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), il), nl) : String}
  %Equal.sym(String, Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), L.to_string(L.Bytes{len, Tree.reify(U32, t)}), to_string.same(len, t)) :
    {L.to_string(L.Bytes{m, Tree.reify(U32, out)}) == String.take(String.drop(_, il), nl) : String}
  Slice.slice_str.tree(len, t, i, n, canonical, limit, bound, fits)

def from_string.same(+s: String) -> {Bytes.from_string(s) == to_hub(L.from_string(s)) : Bytes.Bytes}:
  %Equal.sym(L.Bytes, L.from_string(s), L.Bytes{L.count(s, 0), Tree.reify(U32, Packed.from_string(s))}, Packed.from_bridge(s)) :
    {Bytes.from_string(s) == to_hub(_) : Bytes.Bytes}
  from_string.tree(s)

def repack(+len: U32, +t: Tree.Tree<U32>, canonical: {L.canonical(L.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool},
    +limit: Nat, bound: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.from_string(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)})) == Bytes.Bytes{len, Tree.reify(U32, t)} : Bytes.Bytes}:
  +s = L.to_string(L.Bytes{len, Tree.reify(U32, t)})
  %Equal.sym(String, Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), s, to_string.same(len, t)) :
    {Bytes.from_string(_) == Bytes.Bytes{len, Tree.reify(U32, t)} : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), to_hub(L.from_string(s)), from_string.same(s)) :
    {_ == Bytes.Bytes{len, Tree.reify(U32, t)} : Bytes.Bytes}
  Equal.cong(L.Bytes, Bytes.Bytes, x => to_hub(x), L.from_string(s), L.Bytes{len, Tree.reify(U32, t)},
    Reverse.reverse.tree(len, t, canonical, limit, bound, fits))
