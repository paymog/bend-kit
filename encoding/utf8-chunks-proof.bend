import Base
import ./encoding.bend as Enc
import ../bytes/append-proof.bend as Packed
import ../bits/array-proof.bend as Bound
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

# An append at n leaves each earlier cell unchanged.
def index(+n: Nat, +h: N.lt(n, 256n)) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  Lemmas.u32_to_from_nat(n, N.lt_of_lt_of_le(n, Lemmas.pow2(8n), Lemmas.pow2(32n), h, Packed.pow2_le(8n, 32n, {==})))

def before(+t: Tree.Tree<U32>, +n: Nat, +i: Nat, +c: U32, hs: Bound.shape(8n, Packed.as_bits(t)), +hn: N.lt(n, 256n), +hi: N.lt(i, n)) ->
    {Tree.read(U32, Packed.set(t, U32.from_nat(n), c), U32.from_nat(i)) == Tree.read(U32, t, U32.from_nat(i)) : U32}:
  +a = U32.from_nat(n)
  +b = U32.from_nat(i)
  +ei = index(i, N.lt_trans(i, n, 256n, hi, hn))
  +en = index(n, hn)
  +ha : N.lt(U32.to_nat(a), 256n) = (%Equal.sym(Nat, U32.to_nat(a), n, en) : N.lt(_, 256n); hn)
  +hb : N.lt(U32.to_nat(b), U32.to_nat(a)) = (%Equal.sym(Nat, U32.to_nat(a), n, en) : N.lt(U32.to_nat(b), _); %Equal.sym(Nat, U32.to_nat(b), i, ei) : N.lt(_, n); hi)
  Packed.read_set_other(t, a, b, c, Packed.apart_bounded(8n, t, a, b, hs, {==}, ha, N.lt_trans(U32.to_nat(b), U32.to_nat(a), 256n, hb, ha), Packed.u32_eq_false_gt(b, a, hb)))

def load(+t: Tree.Tree<U32>, +i: U32) -> Array<U32> & U32:
  Array.get(U32, Tree.reify(U32, t), i)

def block(+t: Tree.Tree<U32>, +n: Nat, +acc: String) -> String:
  Enc.gather(n, load(t, Enc.last_index(n)), acc)

def pop(+t: Tree.Tree<U32>, +n: Nat, +acc: String) -> {block(t, 1n+n, acc) == block(t, n, SCon{Chr{Tree.read(U32, t, U32.from_nat(n))}, acc}) : String}:
  %Tree.tree_get(U32, t, U32.from_nat(n)) : {Enc.gather(1n+n, _, acc) == block(t, n, SCon{Chr{Tree.read(U32, t, U32.from_nat(n))}, acc}) : String}
  {==}

def prefix(m: Nat, +n: Nat, +t: Tree.Tree<U32>, +c: U32, +acc: String, hs: Bound.shape(8n, Packed.as_bits(t)) & Bound.shape(8n, Packed.as_bits(t)), +hn: N.lt(n, 256n), +hm: N.le(m, n)) ->
    {block(Packed.set(t, U32.from_nat(n), c), m, acc) == block(t, m, acc) : String}:
  match m:
    case 0n:
      {==}
    case 1n+ +p:
      (hs1, hs2) = hs
      +u = Packed.set(t, U32.from_nat(n), c)
      +j = U32.from_nat(p)
      +h = N.lt_of_succ_le(p, n, hm)
      %Equal.sym(String, block(u, 1n+p, acc), block(u, p, SCon{Chr{Tree.read(U32, u, j)}, acc}), pop(u, p, acc)) : {_ == block(t, 1n+p, acc) : String}
      %Equal.sym(String, block(t, 1n+p, acc), block(t, p, SCon{Chr{Tree.read(U32, t, j)}, acc}), pop(t, p, acc)) : {block(u, p, SCon{Chr{Tree.read(U32, u, j)}, acc}) == _ : String}
      %before(t, n, p, c, hs1, hn, h) : {block(u, p, SCon{Chr{Tree.read(U32, u, j)}, acc}) == block(t, p, SCon{Chr{_}, acc}) : String}
      prefix(p, n, t, c, SCon{Chr{Tree.read(U32, u, j)}, acc}, Bound.shape_copy(8n, Packed.as_bits(t), hs2), hn, N.le_of_lt(p, n, h))

def snoc(+t: Tree.Tree<U32>, +n: Nat, +c: U32, +acc: String, hs: Bound.shape(8n, Packed.as_bits(t)), +hn: N.lt(n, 256n)) ->
    {block(Packed.set(t, U32.from_nat(n), c), 1n+n, acc) == block(t, n, SCon{Chr{c}, acc}) : String}:
  +j = U32.from_nat(n)
  +u = Packed.set(t, j, c)
  %Equal.sym(String, block(u, 1n+n, acc), block(u, n, SCon{Chr{Tree.read(U32, u, j)}, acc}), pop(u, n, acc)) : {_ == block(t, n, SCon{Chr{c}, acc}) : String}
  %Equal.sym(U32, Tree.read(U32, u, j), c, Packed.read_set(t, j, c)) : {block(u, n, SCon{Chr{_}, acc}) == block(t, n, SCon{Chr{c}, acc}) : String}
  prefix(n, n, t, c, SCon{Chr{c}, acc}, Bound.shape_copy(8n, Packed.as_bits(t), hs), hn, N.le_refl(n))

# Reify the active chunk and the stack of completed chunks.
type Chunks is Data:
  Chunks{t: Tree.Tree<U32>, n: Nat, rest: List<&2, Tree.Tree<U32>>}

def stack(ts: List<&2, Tree.Tree<U32>>) -> List<&1, Array<U32>>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, tail}:
      Con{Tree.reify(U32, t), stack(tail)}

def repr(x: Chunks) -> Enc.Points:
  Chunks{t, n, ts} = x
  Enc.Points{Tree.reify(U32, t), n, stack(ts)}

def push.if(full: Bool, +t: Tree.Tree<U32>, +n: Nat, ts: List<&2, Tree.Tree<U32>>, c: U32) -> Chunks:
  match full:
    case True{}:
      Chunks{Packed.set(Packed.fresh(8n), 0, c), 1n, Con{t, ts}}
    case False{}:
      Chunks{Packed.set(t, U32.from_nat(n), c), 1n+n, ts}

def push(x: Chunks, c: U32) -> Chunks:
  Chunks{t, +n, ts} = x
  push.if(Nat.is_eq(n, 256n), t, n, ts, c)

def build(s: String) -> Chunks:
  match s:
    case SNil{}:
      Chunks{Packed.fresh(8n), 0n, Nil{}}
    case SCon{Chr{c}, t}:
      push(build(t), c)

def bridge.if(full: Bool, +t: Tree.Tree<U32>, +n: Nat, +ts: List<&2, Tree.Tree<U32>>, +c: U32) ->
    {repr(push.if(full, t, n, ts, c)) == Enc.add.if(full, Tree.reify(U32, t), n, stack(ts), c) : Enc.Points}:
  match full:
    case True{}:
      %Packed.fresh_bridge(8n) : {repr(push.if(True{}, t, n, ts, c)) == Enc.Points{Array.set(U32, _, 0, c), 1n, Con{Tree.reify(U32, t), stack(ts)}} : Enc.Points}
      %Packed.set_bridge(Packed.fresh(8n), 0, c) : {repr(push.if(True{}, t, n, ts, c)) == Enc.Points{_, 1n, Con{Tree.reify(U32, t), stack(ts)}} : Enc.Points}
      {==}
    case False{}:
      %Packed.set_bridge(t, U32.from_nat(n), c) : {repr(push.if(False{}, t, n, ts, c)) == Enc.Points{_, 1n+n, stack(ts)} : Enc.Points}
      {==}

def bridge(+x: Chunks, +c: U32) -> {repr(push(x, c)) == Enc.add(repr(x), c) : Enc.Points}:
  Chunks{t, +n, ts} = x
  bridge.if(Nat.is_eq(n, 256n), t, n, ts, c)

def points(s: String) -> Enc.Points:
  match s:
    case SNil{}:
      Enc.Points{Array.new(U32, 8n, 0), 0n, Nil{}}
    case SCon{Chr{c}, t}:
      Enc.add(points(t), c)

def builds(+s: String) -> {repr(build(s)) == points(s) : Enc.Points}:
  match s:
    case SNil{}:
      %Packed.fresh_bridge(8n) : {repr(build(SNil{})) == Enc.Points{_, 0n, Nil{}} : Enc.Points}
      {==}
    case SCon{Chr{+c}, +t}:
      %builds(t) : {repr(build(s)) == Enc.add(_, c) : Enc.Points}
      bridge(build(t), c)

def room(+n: Nat, +m: Nat, h: N.le(n, m), e: {Nat.is_eq(n, m) == False{} : Bool}) -> N.lt(n, m):
  match n m:
    case 0n 0n:
      Empty.absurd(N.lt(0n, 0n), B.false_ne_true()(Equal.sym(Bool, True{}, False{}, e)))
    case 0n 1n+p:
      {==}
    case 1n+p 0n:
      Empty.absurd(N.lt(1n+p, 0n), B.false_ne_true()(h))
    case 1n+p 1n+q:
      room(p, q, h, e)

def Valid(x: Chunks) -> Type:
  Chunks{t, n, ts} = x
  Bound.shape(8n, Packed.as_bits(t)) & N.le(n, 256n)

def valid.if(full: Bool, +t: Tree.Tree<U32>, +n: Nat, +ts: List<&2, Tree.Tree<U32>>, +c: U32, hs: Bound.shape(8n, Packed.as_bits(t)), h: N.le(n, 256n), e: {Nat.is_eq(n, 256n) == full : Bool}) -> Valid(push.if(full, t, n, ts, c)):
  match full:
    case True{}:
      (Packed.set_shape(8n, Packed.fresh(8n), 0, c, Packed.fresh_shape(8n)), {==})
    case False{}:
      (Packed.set_shape(8n, t, U32.from_nat(n), c, hs), N.succ_le_of_lt(n, 256n, room(n, 256n, h, e)))

def valid.push(+x: Chunks, +c: U32, h: Valid(x)) -> Valid(push(x, c)):
  Chunks{t, +n, ts} = x
  (hs, hn) = h
  valid.if(Nat.is_eq(n, 256n), t, n, ts, c, hs, hn, {==})

def valid(+s: String) -> Valid(build(s)):
  match s:
    case SNil{}:
      (Packed.fresh_shape(8n), {==})
    case SCon{Chr{+c}, +t}:
      valid.push(build(t), c, valid(t))

# Filling a chunk changes only the storage, not the order in which it drains.
def drain(x: Chunks, acc: String) -> String:
  Chunks{t, n, ts} = x
  Enc.finish.go(stack(ts), block(t, n, acc))

def drain.if(full: Bool, +t: Tree.Tree<U32>, +n: Nat, +ts: List<&2, Tree.Tree<U32>>, +c: U32, +acc: String, hs: Bound.shape(8n, Packed.as_bits(t)), h: N.le(n, 256n), e: {Nat.is_eq(n, 256n) == full : Bool}) ->
    {drain(push.if(full, t, n, ts, c), acc) == Enc.finish.go(stack(ts), block(t, n, SCon{Chr{c}, acc})) : String}:
  match full:
    case True{}:
      %Equal.sym(Nat, n, 256n, N.eq_of_is_eq(n, 256n, e)) : {drain(push.if(True{}, t, n, ts, c), acc) == Enc.finish.go(stack(ts), block(t, _, SCon{Chr{c}, acc})) : String}
      Equal.cong(String, String, s => Enc.finish.go(Con{Tree.reify(U32, t), stack(ts)}, s), block(Packed.set(Packed.fresh(8n), 0, c), 1n, acc), SCon{Chr{c}, acc}, snoc(Packed.fresh(8n), 0n, c, acc, Packed.fresh_shape(8n), {==}))
    case False{}:
      Equal.cong(String, String, s => Enc.finish.go(stack(ts), s), block(Packed.set(t, U32.from_nat(n), c), 1n+n, acc), block(t, n, SCon{Chr{c}, acc}), snoc(t, n, c, acc, hs, room(n, 256n, h, e)))

def drain.push(+x: Chunks, +c: U32, +acc: String, h: Valid(x)) -> {drain(push(x, c), acc) == drain(x, SCon{Chr{c}, acc}) : String}:
  Chunks{t, +n, ts} = x
  (hs, hn) = h
  drain.if(Nat.is_eq(n, 256n), t, n, ts, c, acc, hs, hn, {==})

def reverse(+s: String, +acc: String) -> {drain(build(s), acc) == String.reverse.go(s, acc) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      Equal.trans(String, drain(build(s), acc), drain(build(t), SCon{Chr{c}, acc}), String.reverse.go(s, acc), drain.push(build(t), c, acc, valid(t)), reverse(t, SCon{Chr{c}, acc}))

def finish.model(+x: Chunks) -> {Enc.finish(repr(x)) == drain(x, SNil{}) : String}:
  Chunks{t, n, ts} = x
  {==}

def finish(+s: String) -> {Enc.finish(points(s)) == String.reverse(s) : String}:
  %builds(s) : {Enc.finish(_) == String.reverse(s) : String}
  Equal.trans(String, Enc.finish(repr(build(s))), drain(build(s), SNil{}), String.reverse(s), finish.model(build(s)), reverse(s, SNil{}))
