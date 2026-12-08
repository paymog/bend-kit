# The bytes checkout proves base64 and from_string against its own module. The hub import that
# oauth2 pins runs the same code, so these bridges replay each loop against it.
import Base
import ./LAWS.bend as Laws
import ./pure.bend as O
import ./base64-proof.bend as B64
import ../bytes/bytes.bend as L
import ../bytes/append-proof.bend as Packed
import ../bytes/b64rt-proof.bend as RT
import ../bytes/b64-proof.bend as B64p
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/put-proof.bend as Put
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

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
  %count(s, 0) : {hub(L.from_base64(s)) == Bytes.unb64.if(Bool.and(U32.is_eq((_ .&. 3 : U32), 0), U32.is_le(Bytes.b64.pads(s, 0), 2)), s, _, Bytes.b64.pads(s, 0)) : Maybe<&1, Bytes.Bytes>}
  %pads(s, 0) : {hub(L.from_base64(s)) == Bytes.unb64.if(Bool.and(U32.is_eq((L.count(s, 0) .&. 3 : U32), 0), U32.is_le(_, 2)), s, L.count(s, 0), _) : Maybe<&1, Bytes.Bytes>}
  unb64if(Bool.and(U32.is_eq((L.count(s, 0) .&. 3 : U32), 0), U32.is_le(L.b64.pads(s, 0), 2)), s, L.count(s, 0), L.b64.pads(s, 0))

# from_base64(to_base64(b)) == Some{b} on the hub import, from the checkout's proof.
def roundtrip.tree(+len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t), +limit: Nat, +hn4: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.from_base64(Bytes.to_base64(Bytes.Bytes{len, Tree.reify(U32, t)})) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}:
  +s = L.to_base64(L.Bytes{len, Tree.reify(U32, t)})
  %to_base64(len, t) : {Bytes.from_base64(_) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %from_base64(s) : {_ == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  Equal.cong(Maybe<&1, L.Bytes>, Maybe<&1, Bytes.Bytes>, m => hub(m), L.from_base64(s), Some{L.Bytes{len, Tree.reify(U32, t)}}, RT.roundtrip.tree(len, t, h, limit, hn4, hu))

def b64url.tree(+len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t), +limit: Nat, +hn4: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.from_base64(Laws.restore(O.b64url(Bytes.Bytes{len, Tree.reify(U32, t)}))) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}:
  %B64.back.encode(Bytes.Bytes{len, Tree.reify(U32, t)}) : {Bytes.from_base64(_) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  roundtrip.tree(len, t, h, limit, hn4, hu)

def b64url.snapshot(+len: U32, -a: Array<U32>, +h: {L.canonical(L.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn4: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) ->
    {Bytes.from_base64(Laws.restore(O.b64url(Bytes.Bytes{len, a}))) == Some{Bytes.Bytes{len, a}} : Maybe<&1, Bytes.Bytes>}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht : Put.Canon(len, t) = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {L.canonical(L.Bytes{len, _}) == True{} : Bool}; h)
      +proof = b64url.tree(len, t, ht, limit, hn4, hu)
      %et : {Bytes.from_base64(Laws.restore(O.b64url(Bytes.Bytes{len, _}))) == Some{Bytes.Bytes{len, _}} : Maybe<&1, Bytes.Bytes>}
      proof

# ---- from_string

def flush(full: Bool, +t: Tree.Tree<U32>, +k: U32, +w: U32) -> {Tree.reify(U32, Packed.flush(full, t, k, w)) == Bytes.flush(full, Tree.reify(U32, t), k, w) : Array<U32>}:
  match full:
    case True{}:
      Packed.set_bridge(t, k, w)
    case False{}:
      {==}

def from.go(+s: String, +t: Tree.Tree<U32>, +i: U32, +w: U32) -> {Tree.reify(U32, Packed.from.go(s, t, i, w)) == Bytes.from.go(s, Tree.reify(U32, t), i, w) : Array<U32>}:
  match s:
    case SNil{}:
      +r = U32.and(i, 3)
      flush(U32.is_ne(r, 0), t, U32.shrn(i, 2n), U32.shrn(w, U32.to_nat(U32.mul(U32.and(U32.sub(4, r), 3), 8))))
    case SCon{Chr{+c}, +tail}:
      +w2 = U32.or(U32.shrn(w, 8n), U32.shln(Bytes.b8(c), 24n))
      +full = U32.is_eq(U32.and(i, 3), 3)
      %flush(full, t, U32.shrn(i, 2n), w2) : {Tree.reify(U32, Packed.from.go(s, t, i, w)) == Bytes.from.go(tail, _, U32.add(i, 1), Bool.pick(U32, full, 0, w2)) : Array<U32>}
      from.go(tail, Packed.flush(full, t, U32.shrn(i, 2n), w2), U32.add(i, 1), Bool.pick(U32, full, 0, w2))

def from_string(+s: String) -> {Bytes.Bytes{L.count(s, 0), Tree.reify(U32, Packed.from_string(s))} == Bytes.from_string(s) : Bytes.Bytes}:
  +n = L.count(s, 0)
  %count(s, 0) : {Bytes.Bytes{n, Tree.reify(U32, Packed.from_string(s))} == Bytes.Bytes{_, Bytes.from.go(s, Bytes.alloc(_), 0, 0)} : Bytes.Bytes}
  %alloc(n) : {Bytes.Bytes{n, Tree.reify(U32, Packed.from_string(s))} == Bytes.Bytes{n, Bytes.from.go(s, _, 0, 0)} : Bytes.Bytes}
  %Packed.fresh_bridge(L.depth(L.words(n))) : {Bytes.Bytes{n, Tree.reify(U32, Packed.from_string(s))} == Bytes.Bytes{n, Bytes.from.go(s, _, 0, 0)} : Bytes.Bytes}
  %from.go(s, Packed.alloc(n), 0, 0) : {Bytes.Bytes{n, Tree.reify(U32, Packed.from_string(s))} == Bytes.Bytes{n, _} : Bytes.Bytes}
  {==}

def basic(+c: String, +limit: Nat, +bound: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(String.length(c), 2n), 3n), 4n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.from_base64(Bytes.to_base64(Bytes.from_string(c))) == Some{Bytes.from_string(c)} : Maybe<&1, Bytes.Bytes>}:
  +ln = String.length(c)
  +n = L.count(c, 0)
  +t = Packed.from_string(c)
  +hn : MNat.lt(Nat.add(ln, 3n), limit) = MNat.lt_of_le_of_lt(Nat.add(ln, 3n), Nat.add(Nat.mul(Nat.div(Nat.add(ln, 2n), 3n), 4n), 3n), limit, MNat.add_le_add_right(ln, Nat.mul(Nat.div(Nat.add(ln, 2n), 3n), 4n), 3n, RT.le4_div(ln)), bound)
  +en : {U32.to_nat(n) == ln : Nat} = Packed.canonical_length(c, limit, hn, hu)
  +hn4 : MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(n), 2n), 3n), 4n), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(n), ln, en) : MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(_, 2n), 3n), 4n), 3n), limit); bound)
  +ht : Put.Canon(n, t) = (%Packed.from_bridge(c) : {L.canonical(_) == True{} : Bool}; Reverse.canonical_from_string(c, limit, hn, hu))
  %from_string(c) : {Bytes.from_base64(Bytes.to_base64(_)) == Some{_} : Maybe<&1, Bytes.Bytes>}
  roundtrip.tree(n, t, ht, limit, hn4, hu)
