import Base
import ./payload-proof.bend as P
import ./model.bend as R
import ./codec-proof.bend as Codec
import ../bytes/lane-proof.bend as Lane
import ../bits/field-proof.bend as Field
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/buffer-model.bend as Buffer
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def from(+s: String) -> Local.Bytes:
  Local.Bytes{Local.count(s, 0), Tree.reify(U32, Packed.from_string(s))}

def canon(+s: String, +limit: Nat, h: N.lt(Nat.add(String.length(s), 3n), limit), hu: N.le(limit, L.pow2(32n))) ->
    {Local.canonical(from(s)) == True{} : Bool}:
  %Packed.from_bridge(s) : {Local.canonical(_) == True{} : Bool}
  Reverse.canonical_from_string(s, limit, h, hu)

def text(+s: String, +limit: Nat, h: N.lt(Nat.add(String.length(s), 3n), limit), hu: N.le(limit, L.pow2(32n))) ->
    {Local.to_string(from(s)) == Packed.mask(s) : String}:
  %Packed.from_bridge(s) : {Local.to_string(_) == Packed.mask(s) : String}
  Packed.canonical_roundtrip(s, limit, h, hu)

def mask.concat(+a: String, +b: String) -> {Packed.mask(a ++ b) == Packed.mask(a) ++ Packed.mask(b) : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{c}, +tail}:
      Equal.cong(String, String, s => SCon{Chr{Local.b8(c)}, s}, Packed.mask(tail ++ b), Packed.mask(tail) ++ Packed.mask(b), mask.concat(tail, b))

def part(+a: Nat, +b: Nat, +limit: Nat, h: N.le(a, b), bound: N.lt(Nat.add(b, 3n), limit)) -> N.lt(Nat.add(a, 3n), limit):
  N.lt_of_le_of_lt(Nat.add(a, 3n), Nat.add(b, 3n), limit, N.add_le_add_right(a, b, 3n, h), bound)

def append.packed(+a: String, +b: String, +limit: Nat, +hu: N.le(limit, L.pow2(32n)),
    +ha: N.lt(Nat.add(String.length(a), 3n), limit), +hb: N.lt(Nat.add(String.length(b), 3n), limit),
    +hab: N.lt(Nat.add(String.length(a ++ b), 3n), limit),
    +hn: N.lt(Nat.add(Nat.add(U32.to_nat(Local.count(a, 0)), U32.to_nat(Local.count(b, 0))), 3n), limit),
    facts: P.AppendFacts(Local.count(a, 0), Packed.from_string(a), Local.count(b, 0), Packed.from_string(b))) ->
    {Bytes.append(Bytes.from_string(a), Bytes.from_string(b)) == Bytes.from_string(a ++ b) : Bytes.Bytes}:
  (es, hc) = facts
  +na = Local.count(a, 0)
  +nb = Local.count(b, 0)
  +n = U32.add(na, nb)
  +m = Local.count(a ++ b, 0)
  +ta = Packed.from_string(a)
  +tb = Packed.from_string(b)
  +t = Packed.append(na, ta, nb, tb)
  +u = Packed.from_string(a ++ b)
  +ns : N.lt(Nat.add(U32.to_nat(n), 3n), limit) =
    (%Equal.sym(Nat, U32.to_nat(n), Nat.add(U32.to_nat(na), U32.to_nat(nb)), P.append.length(na, nb, limit, hn, hu)) : N.lt(Nat.add(_, 3n), limit); hn)
  +ms : N.lt(Nat.add(U32.to_nat(m), 3n), limit) =
    (%Equal.sym(Nat, U32.to_nat(m), String.length(a ++ b), Packed.canonical_length(a ++ b, limit, hab, hu)) : N.lt(Nat.add(_, 3n), limit); hab)
  +same : {Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) == Local.to_string(from(a ++ b)) : String} =
    (%Equal.sym(String, Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}), Local.to_string(from(a)) ++ Local.to_string(from(b)), es) : {_ == Local.to_string(from(a ++ b)) : String}
     %Equal.sym(String, Local.to_string(from(a)), Packed.mask(a), text(a, limit, ha, hu)) : {_ ++ Local.to_string(from(b)) == Local.to_string(from(a ++ b)) : String}
     %Equal.sym(String, Local.to_string(from(b)), Packed.mask(b), text(b, limit, hb, hu)) : {Packed.mask(a) ++ _ == Local.to_string(from(a ++ b)) : String}
     %Equal.sym(String, Local.to_string(from(a ++ b)), Packed.mask(a ++ b), text(a ++ b, limit, hab, hu)) : {Packed.mask(a) ++ Packed.mask(b) == _ : String}
     Equal.sym(String, Packed.mask(a ++ b), Packed.mask(a) ++ Packed.mask(b), mask.concat(a, b)))
  -aa : Bytes.Bytes = Bytes.Bytes{na, Tree.reify(U32, ta)}
  -bb : Bytes.Bytes = Bytes.Bytes{nb, Tree.reify(U32, tb)}
  -ab : Bytes.Bytes = Bytes.Bytes{n, Tree.reify(U32, t)}
  -mm : Bytes.Bytes = Bytes.Bytes{m, Tree.reify(U32, u)}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(a), aa, Hub.from_string.tree(a)) : {Bytes.append(_, Bytes.from_string(b)) == Bytes.from_string(a ++ b) : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(b), bb, Hub.from_string.tree(b)) : {Bytes.append(aa, _) == Bytes.from_string(a ++ b) : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.append(aa, bb), ab, Hub.append_bridge(na, ta, nb, tb)) : {_ == Bytes.from_string(a ++ b) : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(a ++ b), mm, Hub.from_string.tree(a ++ b)) : {ab == _ : Bytes.Bytes}
  Equal.cong(Local.Bytes, Bytes.Bytes, Hub.to_hub, Local.Bytes{n, Tree.reify(U32, t)}, from(a ++ b),
    Reverse.bytes_ext(n, Tree.reify(U32, t), m, Tree.reify(U32, u), hc, canon(a ++ b, limit, hab, hu), limit, ns, ms, hu, same))

def append(+a: String, +b: String, +limit: Nat, +hu: N.le(limit, L.pow2(32n)),
    +bound: N.lt(Nat.add(Nat.add(String.length(a), String.length(b)), 3n), limit)) ->
    {Bytes.append(Bytes.from_string(a), Bytes.from_string(b)) == Bytes.from_string(a ++ b) : Bytes.Bytes}:
  +ka = String.length(a)
  +kb = String.length(b)
  +sum = Nat.add(ka, kb)
  +ha = part(ka, sum, limit, N.le_add_right(ka, kb), bound)
  +hb = part(kb, sum, limit, N.le_add_left(kb, ka), bound)
  +hab : N.lt(Nat.add(String.length(a ++ b), 3n), limit) =
    (%Equal.sym(Nat, String.length(a ++ b), sum, Packed.length_append(a, b)) : N.lt(Nat.add(_, 3n), limit); bound)
  +na = Local.count(a, 0)
  +nb = Local.count(b, 0)
  +hn : N.lt(Nat.add(Nat.add(U32.to_nat(na), U32.to_nat(nb)), 3n), limit) =
    (%Equal.sym(Nat, U32.to_nat(na), ka, Packed.canonical_length(a, limit, ha, hu)) : N.lt(Nat.add(Nat.add(_, U32.to_nat(nb)), 3n), limit)
     %Equal.sym(Nat, U32.to_nat(nb), kb, Packed.canonical_length(b, limit, hb, hu)) : N.lt(Nat.add(Nat.add(ka, _), 3n), limit)
     bound)
  append.packed(a, b, limit, hu, ha, hb, hab, hn,
    Buffer.append_tree(na, Packed.from_string(a), nb, Packed.from_string(b), canon(a, limit, ha, hu), canon(b, limit, hb, hu), limit, hn, hu))

def word(+w: U32) -> String:
  Lane.lanes(4n, w)

def lo(+v: Nat) -> U32:
  U32.from_nat(Nat.mod(v, R.W()))

def hi(+v: Nat) -> U32:
  U32.from_nat(Nat.div(v, R.W()))

def wide(+v: Nat) -> String:
  word(lo(v)) ++ word(hi(v))

def full(+w: U32) -> {U32.is_eq(U32.shrn(w, 32n), 0) == True{} : Bool}:
  %Equal.sym(U32, U32.shrn(w, 32n), 0, Field.shrn_shrn_zero(0n, 32n, w, {==})) : {U32.is_eq(_, 0) == True{} : Bool}
  {==}

def word.pack(+w: U32, +limit: Nat, +h: N.lt(7n, limit), +hu: N.le(limit, L.pow2(32n))) ->
    {Bytes.set.u32le(Bytes.new(4), 0, w) == Bytes.from_string(word(w)) : Bytes.Bytes}:
  +s = word(w)
  +n = Local.count(s, 0)
  +t = Packed.from_string(s)
  -w4 : Bytes.Bytes = Bytes.Bytes{4, ALeaf{w}}
  %Equal.sym(Bytes.Bytes, Bytes.set.u32le(Bytes.new(4), 0, w), w4,
    Equal.cong(U32, Bytes.Bytes, q => Bytes.Bytes{4, ALeaf{q}}, Codec.put.word(0, w), w, Codec.put.word.exact(0, w))) :
    {_ == Bytes.from_string(s) : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Bytes.Bytes{n, Tree.reify(U32, t)}, Hub.from_string.tree(s)) : {w4 == _ : Bytes.Bytes}
  Equal.cong(Local.Bytes, Bytes.Bytes, Hub.to_hub, Local.Bytes{4, ALeaf{w}}, from(s),
    Reverse.bytes_ext(4, ALeaf{w}, n, Tree.reify(U32, t), full(w), canon(s, limit, h, hu), limit, h,
      (%Equal.sym(Nat, U32.to_nat(n), 4n, Packed.canonical_length(s, limit, h, hu)) : N.lt(Nat.add(_, 3n), limit); h), hu,
      (%Equal.sym(String, Local.to_string(from(s)), Packed.mask(s), text(s, limit, h, hu)) : {s == _ : String}
       Equal.sym(String, Packed.mask(s), s, Lane.mask_lanes(4n, w)))))

def mask.wide(+v: Nat) -> {Packed.mask(wide(v)) == wide(v) : String}:
  +a = lo(v)
  +b = hi(v)
  %Equal.sym(String, Packed.mask(wide(v)), Packed.mask(word(a)) ++ Packed.mask(word(b)), mask.concat(word(a), word(b))) : {_ == wide(v) : String}
  %Equal.sym(String, Packed.mask(word(a)), word(a), Lane.mask_lanes(4n, a)) : {_ ++ Packed.mask(word(b)) == wide(v) : String}
  %Equal.sym(String, Packed.mask(word(b)), word(b), Lane.mask_lanes(4n, b)) : {word(a) ++ _ == wide(v) : String}
  {==}

def wide.pack(+v: Nat, +limit: Nat, +h: N.lt(11n, limit), +hu: N.le(limit, L.pow2(32n))) ->
    {R.put.u64(Bytes.new(8), 0, v) == Bytes.from_string(wide(v)) : Bytes.Bytes}:
  +a = lo(v)
  +b = hi(v)
  +s = wide(v)
  +n = Local.count(s, 0)
  +t = Packed.from_string(s)
  -raw : Bytes.Bytes = Bytes.Bytes{8, ANode{ALeaf{a}, ALeaf{b}}}
  +put : {R.put.u64(Bytes.new(8), 0, v) == raw : Bytes.Bytes} =
    (%Codec.put.word.exact(0, a) : {R.put.u64(Bytes.new(8), 0, v) == Bytes.Bytes{8, ANode{ALeaf{_}, ALeaf{b}}} : Bytes.Bytes}
     %Codec.put.word.exact(0, b) : {R.put.u64(Bytes.new(8), 0, v) == Bytes.Bytes{8, ANode{ALeaf{Codec.put.word(0, a)}, ALeaf{_}}} : Bytes.Bytes}
     {==})
  %Equal.sym(Bytes.Bytes, R.put.u64(Bytes.new(8), 0, v), raw, put) : {_ == Bytes.from_string(s) : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Bytes.Bytes{n, Tree.reify(U32, t)}, Hub.from_string.tree(s)) : {raw == _ : Bytes.Bytes}
  Equal.cong(Local.Bytes, Bytes.Bytes, Hub.to_hub, Local.Bytes{8, ANode{ALeaf{a}, ALeaf{b}}}, from(s),
    Reverse.bytes_ext(8, ANode{ALeaf{a}, ALeaf{b}}, n, Tree.reify(U32, t),
      Model.and_true(U32.is_eq(U32.shrn(a, 32n), 0), U32.is_eq(U32.shrn(b, 32n), 0), full(a), full(b)),
      canon(s, limit, h, hu), limit, h,
      (%Equal.sym(Nat, U32.to_nat(n), 8n, Packed.canonical_length(s, limit, h, hu)) : N.lt(Nat.add(_, 3n), limit); h), hu,
      (%Equal.sym(String, Local.to_string(from(s)), Packed.mask(s), text(s, limit, h, hu)) : {s == _ : String}
       Equal.sym(String, Packed.mask(s), s, mask.wide(v)))))

def plus.bound(+a: String, +b: String, +limit: Nat, h: N.lt(Nat.add(String.length(a ++ b), 3n), limit)) ->
    N.lt(Nat.add(Nat.add(String.length(a), String.length(b)), 3n), limit):
  %Packed.length_append(a, b) : N.lt(Nat.add(_, 3n), limit)
  h

def prefix.bound(+a: String, +b: String, +limit: Nat, h: N.lt(Nat.add(String.length(a ++ b), 3n), limit)) ->
    N.lt(Nat.add(String.length(a), 3n), limit):
  +ka = String.length(a)
  +kb = String.length(b)
  part(ka, Nat.add(ka, kb), limit, N.le_add_right(ka, kb), plus.bound(a, b, limit, h))

def suffix.bound(+a: String, +b: String, +limit: Nat, h: N.lt(Nat.add(String.length(a ++ b), 3n), limit)) ->
    N.lt(Nat.add(String.length(b), 3n), limit):
  +ka = String.length(a)
  +kb = String.length(b)
  part(kb, Nat.add(ka, kb), limit, N.le_add_left(kb, ka), plus.bound(a, b, limit, h))

def snap.word(+pre: String, +w: U32, +limit: Nat, +h: N.lt(Nat.add(String.length(pre ++ word(w)), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {R.snap.u32(Bytes.from_string(pre), w) == Bytes.from_string(pre ++ word(w)) : Bytes.Bytes}:
  %Equal.sym(Bytes.Bytes, Bytes.set.u32le(Bytes.new(4), 0, w), Bytes.from_string(word(w)), word.pack(w, limit, suffix.bound(pre, word(w), limit, h), hu)) :
    {Bytes.append(Bytes.from_string(pre), _) == Bytes.from_string(pre ++ word(w)) : Bytes.Bytes}
  append(pre, word(w), limit, hu, plus.bound(pre, word(w), limit, h))

def snap.wide(+pre: String, +v: Nat, +limit: Nat, +h: N.lt(Nat.add(String.length(pre ++ wide(v)), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {R.snap.u64(Bytes.from_string(pre), v) == Bytes.from_string(pre ++ wide(v)) : Bytes.Bytes}:
  %Equal.sym(Bytes.Bytes, R.put.u64(Bytes.new(8), 0, v), Bytes.from_string(wide(v)), wide.pack(v, limit, suffix.bound(pre, wide(v), limit, h), hu)) :
    {Bytes.append(Bytes.from_string(pre), _) == Bytes.from_string(pre ++ wide(v)) : Bytes.Bytes}
  append(pre, wide(v), limit, hu, plus.bound(pre, wide(v), limit, h))

def nats(xs: List<&2, Nat>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{v, rest}:
      wide(v) ++ nats(rest)

def append.nil(+s: String) -> {s ++ SNil{} == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      Equal.cong(String, String, r => SCon{c, r}, t ++ SNil{}, t, append.nil(t))

def snap.nats(+xs: List<&2, Nat>, +pre: String, +limit: Nat,
    +h: N.lt(Nat.add(String.length(pre ++ nats(xs)), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {R.snap.nats(xs, Bytes.from_string(pre)) == Bytes.from_string(pre ++ nats(xs)) : Bytes.Bytes}:
  match xs:
    case Nil{}:
      %Equal.sym(String, pre ++ SNil{}, pre, append.nil(pre)) : {Bytes.from_string(pre) == Bytes.from_string(_) : Bytes.Bytes}
      {==}
    case Con{+v, +rest}:
      +mid = pre ++ wide(v)
      +post = nats(rest)
      +e = Packed.append_assoc(pre, wide(v), post)
      +step : N.lt(Nat.add(String.length(mid ++ post), 3n), limit) =
        (%Equal.sym(String, mid ++ post, pre ++ (wide(v) ++ post), e) : N.lt(Nat.add(String.length(_), 3n), limit); h)
      %Equal.sym(Bytes.Bytes, R.snap.u64(Bytes.from_string(pre), v), Bytes.from_string(mid), snap.wide(pre, v, limit, prefix.bound(mid, post, limit, step), hu)) :
        {R.snap.nats(rest, _) == Bytes.from_string(pre ++ (wide(v) ++ post)) : Bytes.Bytes}
      %e : {R.snap.nats(rest, Bytes.from_string(mid)) == Bytes.from_string(_) : Bytes.Bytes}
      snap.nats(rest, mid, limit, step, hu)
