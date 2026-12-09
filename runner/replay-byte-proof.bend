import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import ../journal/pure.bend as J
import ../journal/cursor-proof.bend as C
import ../journal/crc-proof.bend as CRC
import ../journal/next-proof.bend as Next
import ../journal/replay-tree-proof.bend as ReplayTree
import ../journal/wire-proof.bend as Wire
import ../journal/wire-replay-proof.bend as Replay
import ../journal/wire-slice-proof.bend as Slice
import ../journal/wire-packed-proof.bend as PackedWire
import ../journal/wire-prefix-model.bend as Prefix

# The journal's proof observes each payload as octets. A canonical slice can
# be reconstructed exactly, including its packed representation.
def text(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{c, rest}:
      SCon{Chr{c}, text(rest)}

def text.codes(+s: String) -> {text(Wire.codes(s)) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +rest}:
      Equal.cong(String, String, s => SCon{Chr{c}, s}, text(Wire.codes(rest)), rest, text.codes(rest))

def from.local(+s: String) -> {Bytes.from_string(s) == Hub.to_hub(Local.from_string(s)) : Bytes.Bytes}:
  %Equal.sym(Local.Bytes, Local.from_string(s), Local.Bytes{Local.count(s, 0), Tree.reify(U32, Packed.from_string(s))}, Packed.from_bridge(s)) :
    {Bytes.from_string(s) == Hub.to_hub(_) : Bytes.Bytes}
  Hub.from_string.tree(s)

def rebuild.from(+s: String, +ls: String, -b: Local.Bytes, e: {s == ls : String},
    h: {Local.from_string(ls) == b : Local.Bytes}) ->
    {Bytes.from_string(text(Wire.codes(s))) == Hub.to_hub(b) : Bytes.Bytes}:
  %Equal.sym(String, text(Wire.codes(s)), s, text.codes(s)) : {Bytes.from_string(_) == Hub.to_hub(b) : Bytes.Bytes}
  %Equal.sym(String, s, ls, e) : {Bytes.from_string(_) == Hub.to_hub(b) : Bytes.Bytes}
  %h : {Bytes.from_string(ls) == Hub.to_hub(_) : Bytes.Bytes}
  from.local(ls)

def rebuild(+len: U32, +t: Tree.Tree<U32>, +limit: Nat, h: PackedWire.Canon(len, t),
    hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n))) ->
    {Bytes.from_string(text(Wire.codes(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)})))) == Bytes.Bytes{len, Tree.reify(U32, t)} : Bytes.Bytes}:
  +s = Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)})
  +ls = Local.to_string(Local.Bytes{len, Tree.reify(U32, t)})
  rebuild.from(s, ls, Local.Bytes{len, Tree.reify(U32, t)},
    Equal.trans(String, s, Packed.to_string(len, t), ls, Hub.to_string.tree(len, t),
      Equal.sym(String, ls, Packed.to_string(len, t), Packed.to_bridge(len, t))),
    Reverse.reverse.tree(len, t, h, limit, hn, hu))

def valid(b: Bytes.Bytes, +limit: Nat) -> Type:
  Bytes.Bytes{+len, buf} = b
  {Local.canonical(Local.Bytes{len, buf}) == True{} : Bool} & N.lt(Nat.add(12n+U32.to_nat(len), 3n), limit)

def valid.dup.cons(-len: U32, -buf: Array<U32>, -rest: List<&1, Bytes.Bytes>, +limit: Nat,
    h: valid(Bytes.Bytes{len, buf}, limit),
    tail: Prefix.valid(rest, limit) & Prefix.valid(rest, limit)) ->
    Prefix.valid(Con{Bytes.Bytes{len, buf}, rest}, limit) & Prefix.valid(Con{Bytes.Bytes{len, buf}, rest}, limit):
  (+hc, +hn) = h
  (a, b) = tail
  (((hc, hn), a), ((hc, hn), b))

def valid.dup(rs: List<&1, Bytes.Bytes>, +limit: Nat, v: Prefix.valid(rs, limit)) ->
    Prefix.valid(rs, limit) & Prefix.valid(rs, limit):
  match rs:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{Bytes.Bytes{+len, buf}, rest}:
      (head, tail) = v
      valid.dup.cons(len, buf, rest, limit, head, valid.dup(rest, limit, tail))

def valid.use(b: Bytes.Bytes, -rest: List<&1, Bytes.Bytes>, +limit: Nat, v: Prefix.valid(Con{b, rest}, limit),
    -P: Type, k: valid(b, limit) -> Prefix.valid(rest, limit) -> P) -> P:
  match b:
    case Bytes.Bytes{len, buf}:
      (head, tail) = v
      k(head)(tail)

def rebuild.snapshot(+len: U32, -buf: Array<U32>, +limit: Nat, hu: N.le(limit, L.pow2(32n)),
    hc: {Local.canonical(Local.Bytes{len, buf}) == True{} : Bool}, hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit),
    snap: Tree.Snapshot(U32, buf)) ->
    {Bytes.from_string(text(Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf})))) == Bytes.Bytes{len, buf} : Bytes.Bytes}:
  match snap:
    case Tuple{+t, Tuple{+e, _}}:
      %e : {Bytes.from_string(text(Wire.codes(Bytes.to_string(Bytes.Bytes{len, _})))) == Bytes.Bytes{len, _} : Bytes.Bytes}
      rebuild(len, t, limit,
        (%Equal.sym(Array<U32>, Tree.reify(U32, t), buf, e) : {Local.canonical(Local.Bytes{len, _}) == True{} : Bool}; hc), hn, hu)

def rebuild.valid(b: Bytes.Bytes, +limit: Nat, hu: N.le(limit, L.pow2(32n)), v: valid(b, limit)) ->
    {Bytes.from_string(text(Wire.codes(Bytes.to_string(b)))) == b : Bytes.Bytes}:
  match b:
    case Bytes.Bytes{+len, buf}:
      (hc, h) = v
      +x = U32.to_nat(len)
      +n = N.lt_of_le_of_lt(Nat.add(x, 3n), Nat.add(12n+x, 3n), limit,
        N.add_le_add_right(x, 12n+x, 3n, N.le_add_left(x, 12n)), h)
      rebuild.snapshot(len, buf, limit, hu, hc, n, Tree.snapshot(U32, buf))

def octet_step(~A: Type, ~step: A -> Bytes.Bytes -> A, acc: A, xs: List<&2, U32>) -> A:
  step(acc, Bytes.from_string(text(xs)))

def payload_is(+t: Tree.Tree<U32>, +pos: U32, scan: Next.Scan) -> Type:
  match scan:
    case Next.Stop{_}:
      Unit
    case Next.Hit{n, p}:
      {p == Next.payload(t, pos, n) : Tree.Tree<U32>}

def verdict_payload(ok: Bool, +t: Tree.Tree<U32>, +pos: U32, +n: U32) ->
    payload_is(t, pos, Next.verdict(ok, n, Next.payload(t, pos, n))):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      {==}

def whole_payload(ok: Bool, +t: Tree.Tree<U32>, +pos: U32, +n: U32) -> payload_is(t, pos, Next.whole(ok, t, pos, n)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      verdict_payload(U32.is_eq(CRC.crc(n, Next.payload(t, pos, n)), Next.field(t, pos, 8)), t, pos, n)

def size_payload(over: Bool, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +n: U32) -> payload_is(t, pos, Next.size(over, len, t, pos, n)):
  match over:
    case True{}:
      Unit{}
    case False{}:
      whole_payload(Nat.is_le(Nat.add(12n, U32.to_nat(n)), Next.avail(len, pos)), t, pos, n)

def head_payload(ok: Bool, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +n: U32) -> payload_is(t, pos, Next.head(ok, max, len, t, pos, n)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      size_payload(U32.is_gt(n, max), len, t, pos, n)

def start_payload(both: Bool, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32) -> payload_is(t, pos, Next.start(both, max, len, t, pos)):
  match both:
    case False{}:
      Unit{}
    case True{}:
      +n = Next.field(t, pos, 0)
      head_payload(U32.is_eq(Next.field(t, pos, 4), U32.not(n)), max, len, t, pos, n)

def any_payload(some: Bool, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32) -> payload_is(t, pos, Next.any(some, max, len, t, pos)):
  match some:
    case False{}:
      Unit{}
    case True{}:
      start_payload(Nat.is_le(8n, Next.avail(len, pos)), max, len, t, pos)

def scan_payload(+max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32) -> payload_is(t, pos, Next.scan(max, len, t, pos)):
  any_payload(Nat.is_le(1n, Next.avail(len, pos)), max, len, t, pos)

def small(+len: U32, +k: U32, +limit: Nat, h: N.le(U32.to_nat(k), U32.to_nat(len)), hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit)) -> N.lt(Nat.add(U32.to_nat(k), 3n), limit):
  N.lt_of_le_of_lt(Nat.add(U32.to_nat(k), 3n), Nat.add(U32.to_nat(len), 3n), limit,
    N.add_le_add_right(U32.to_nat(k), U32.to_nat(len), 3n, h), hn)

type SliceValid<+len: U32, +t: Tree.Tree<U32>, +limit: Nat> is Data:
  SliceValid{canonical: PackedWire.Canon(len, t), bound: N.lt(Nat.add(U32.to_nat(len), 3n), limit)}

def slice.valid(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +k: U32, +p: Tree.Tree<U32>, +limit: Nat,
    hc: PackedWire.Canon(len, t), +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)),
    hp: N.le(U32.to_nat(pos), U32.to_nat(len)), hs: N.le(Nat.add(12n, U32.to_nat(k)), Next.avail(len, pos)),
    ep: {p == Next.payload(t, pos, k) : Tree.Tree<U32>}) ->
    SliceValid<k, p, limit>:
  +i = U32.add(pos, 12)
  +a = U32.to_nat(i)
  +b = U32.to_nat(k)
  +l = U32.to_nat(len)
  +abs = C.within(len, pos, 12, k, hp, hs)
  +inside : N.le(Nat.add(a, b), l) = (%Equal.sym(Nat, a, Nat.add(U32.to_nat(pos), 12n), C.add_at(len, pos, 12, k, abs)) : N.le(Nat.add(_, b), l); abs)
  +size = small(len, k, limit, N.le_trans(b, Nat.add(a, b), l, N.le_add_left(b, a), inside), hn)
  %Equal.sym(Tree.Tree<U32>, p, Next.payload(t, pos, k), ep) : SliceValid<k, _, limit>
  SliceValid{Slice.canonical(len, t, i, k, hc, limit, hn, hu, inside), size}

def replay.change(~A: Type, -left: J.Replay<A, J.Cur>, -right: A -> J.Replay<A, J.Cur>,
    -old: A, -new: A, e: {new == old : A}, same: {left == right(old) : J.Replay<A, J.Cur>}) ->
    {left == right(new) : J.Replay<A, J.Cur>}:
  %Equal.sym(A, new, old, e) : {left == right(_) : J.Replay<A, J.Cur>}
  same

def replay.agree(~A: Type, ~step: A -> Bytes.Bytes -> A, +k: U32, +p: Tree.Tree<U32>, +limit: Nat,
    hu: N.le(limit, L.pow2(32n)), valid: SliceValid<k, p, limit>, -acc: A) ->
    {Replay.byte_step(~A, ~octet_step(~A, ~step), acc, Bytes.Bytes{k, Tree.reify(U32, p)}) ==
     step(acc, Bytes.Bytes{k, Tree.reify(U32, p)}) : A}:
  SliceValid{hc, hn} = valid
  -b : Bytes.Bytes = Bytes.Bytes{k, Tree.reify(U32, p)}
  Equal.cong(Bytes.Bytes, A, x => step(acc, x), Bytes.from_string(text(Wire.codes(Bytes.to_string(b)))), b, rebuild(k, p, limit, hc, hn, hu))

def agreement(~A: Type, ~left: A -> Bytes.Bytes -> A, ~right: A -> Bytes.Bytes -> A) -> Type:
  @+k: U32 -> @+p: Tree.Tree<U32> -> @+limit: Nat -> N.le(limit, L.pow2(32n)) -> SliceValid<k, p, limit> -> @-acc: A ->
    {right(acc, Bytes.Bytes{k, Tree.reify(U32, p)}) == left(acc, Bytes.Bytes{k, Tree.reify(U32, p)}) : A}

# A scan's state proof is only known to be copyable after matching Hit.
# Copying it before the match can overflow the checker (bendlang/bend#1071).
def replay.same(~A: Type, ~left: A -> Bytes.Bytes -> A, ~right: A -> Bytes.Bytes -> A,
    ~agree: agreement(~A, ~left, ~right), fuel: Nat, +s: Next.Scan, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, -acc: A, +limit: Nat,
    +hc: PackedWire.Canon(len, t), +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)),
    +hp: N.le(U32.to_nat(pos), U32.to_nat(len)), hs: ReplayTree.state(len, pos, s), ep: payload_is(t, pos, s)) ->
    {ReplayTree.packed(~A, ~left, fuel, s, max, len, t, pos, acc) ==
     ReplayTree.packed(~A, ~right, fuel, s, max, len, t, pos, acc) : J.Replay<A, J.Cur>}:
  match fuel s:
    case 0n Next.Stop{tail}:
      {==}
    case 1n+m Next.Stop{tail}:
      {==}
    case 0n Next.Hit{+k, +p}:
      -b : Bytes.Bytes = Bytes.Bytes{k, Tree.reify(U32, p)}
      -old = left(acc, b)
      -new = right(acc, b)
      Equal.cong(A, J.Replay<A, J.Cur>, x => J.Replay{x, J.Corrupt{"frame budget exhausted"}, C.cur(len, t, Next.after(pos, k))},
        old, new, Equal.sym(A, new, old, agree(k, p, limit, hu, slice.valid(len, t, pos, k, p, limit, hc, hn, hu, hp, hs, ep), acc)))
    case 1n+m Next.Hit{+k, +p}:
      +h : N.le(Nat.add(12n, U32.to_nat(k)), Next.avail(len, pos)) = hs
      +j = Next.after(pos, k)
      +scan = Next.scan(max, len, t, j)
      -b : Bytes.Bytes = Bytes.Bytes{k, Tree.reify(U32, p)}
      -old = left(acc, b)
      -new = right(acc, b)
      replay.change(~A, ReplayTree.packed(~A, ~left, m, scan, max, len, t, j, old),
        a => ReplayTree.packed(~A, ~right, m, scan, max, len, t, j, a), old, new,
        agree(k, p, limit, hu, slice.valid(len, t, pos, k, p, limit, hc, hn, hu, hp, h, ep), acc),
        replay.same(~A, ~left, ~right, ~agree, m, scan, max, len, t, j, old, limit, hc, hn, hu,
          ReplayTree.after_bound(len, pos, k, hp, h), ReplayTree.scan_state(max, len, t, j), scan_payload(max, len, t, j)))

def replay.compare(~A: Type, ~left: A -> Bytes.Bytes -> A, ~right: A -> Bytes.Bytes -> A, ~agree: agreement(~A, ~left, ~right),
    +max: U32, +len: U32, +t: Tree.Tree<U32>, -acc: A, +limit: Nat,
    hc: PackedWire.Canon(len, t), hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n))) ->
    {J.replay.bytes(~A, ~left, max, Bytes.Bytes{len, Tree.reify(U32, t)}, acc) ==
     J.replay.bytes(~A, ~right, max, Bytes.Bytes{len, Tree.reify(U32, t)}, acc) : J.Replay<A, J.Cur>}:
  %ReplayTree.replay_tree(~A, ~left, max, len, t, acc) :
    {_ == J.replay.bytes(~A, ~right, max, Bytes.Bytes{len, Tree.reify(U32, t)}, acc) : J.Replay<A, J.Cur>}
  %ReplayTree.replay_tree(~A, ~right, max, len, t, acc) :
    {ReplayTree.packed(~A, ~left, J.fuel(len), Next.scan(max, len, t, 0), max, len, t, 0, acc) == _ : J.Replay<A, J.Cur>}
  replay.same(~A, ~left, ~right, ~agree, J.fuel(len), Next.scan(max, len, t, 0), max, len, t, 0, acc, limit, hc, hn, hu,
    N.zero_le(U32.to_nat(len)), ReplayTree.scan_state(max, len, t, 0), scan_payload(max, len, t, 0))

# State the dependent template's type before instantiating replay.compare.
# Inferring it from the partially applied proof can overflow (bendlang/bend#1071).
def replay.agreement(~A: Type, ~step: A -> Bytes.Bytes -> A) ->
    agreement(~A, ~step, ~Replay.byte_step(~A, ~octet_step(~A, ~step))):
  +k => +p => +limit => hu => valid => acc => replay.agree(~A, ~step, k, p, limit, hu, valid, acc)

def replay.tree(~A: Type, ~step: A -> Bytes.Bytes -> A, +max: U32, +len: U32, +t: Tree.Tree<U32>, -acc: A, +limit: Nat,
    hc: PackedWire.Canon(len, t), hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n))) ->
    {J.replay.bytes(~A, ~step, max, Bytes.Bytes{len, Tree.reify(U32, t)}, acc) ==
     J.replay.bytes(~A, ~Replay.byte_step(~A, ~octet_step(~A, ~step)), max, Bytes.Bytes{len, Tree.reify(U32, t)}, acc) : J.Replay<A, J.Cur>}:
  replay.compare(~A, ~step, ~Replay.byte_step(~A, ~octet_step(~A, ~step)), ~replay.agreement(~A, ~step), max, len, t, acc, limit, hc, hn, hu)
