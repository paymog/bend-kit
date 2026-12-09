import Base
import ./pure.bend as J
import ./crc-proof.bend as CRC
import ./crc-bytes-proof.bend as CRCBytes
import ./cursor-proof.bend as C
import ./next-proof.bend as Next
import ./wire-model.bend as W
import ./wire-proof.bend as P
import ./wire-body-proof.bend as Body
import ./wire-step-proof.bend as Step
import ./wire-packed-proof.bend as PackedWire
import ./wire-slice-proof.bend as Slice
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/list.bend as ListProof

def room(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +hc: PackedWire.Canon(len, t), +limit: Nat,
    +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {W.len(PackedWire.suffix(len, t, pos)) == Next.avail(len, pos) : Nat}:
  +s = PackedWire.LocalText(len, t)
  %Equal.sym(String, Packed.to_string(len, t), s, PackedWire.text(len, t, hc, limit, hn, hu)) :
    {W.len(W.drop(P.codes(_), U32.to_nat(pos))) == Next.avail(len, pos) : Nat}
  PackedWire.suffix_length(s, U32.to_nat(len), U32.to_nat(pos), PackedWire.local_length(len, t, hc, limit, hn, hu))

def field_at(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +at: U32, hc: PackedWire.Canon(len, t), +limit: Nat,
    hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n)), hp: N.le(U32.to_nat(pos), U32.to_nat(len)),
    fit: N.le(Nat.add(U32.to_nat(at), 4n), Next.avail(len, pos))) ->
    {Next.field(t, pos, at) == W.field(W.drop(PackedWire.suffix(len, t, pos), U32.to_nat(at))) : U32}:
  +p = U32.to_nat(pos)
  +a = U32.to_nat(at)
  +i = U32.add(pos, at)
  +l = U32.to_nat(len)
  +xs = PackedWire.data(len, t)
  +bound = C.within(len, pos, at, 4, hp, fit)
  +e = C.add_at(len, pos, at, 4, bound)
  +f : N.le(4n+U32.to_nat(i), l) = (
    %Equal.sym(Nat, U32.to_nat(i), Nat.add(p, a), e) : N.le(4n+_, l)
    %N.add_comm(Nat.add(p, a), 4n) : N.le(_, l)
    bound)
  %Equal.sym(List<&2, U32>, W.drop(W.drop(xs, p), a), W.drop(xs, Nat.add(p, a)), Body.drop_add(p, a, xs)) : {Next.field(t, pos, at) == W.field(_) : U32}
  %e : {Next.field(t, pos, at) == W.field(W.drop(xs, _)) : U32}
  PackedWire.read_word(len, t, i, hc, limit, hn, hu, f)

def zero_field(+len: U32, +t: Tree.Tree<U32>, +pos: U32, hc: PackedWire.Canon(len, t), +limit: Nat,
    hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n)), hp: N.le(U32.to_nat(pos), U32.to_nat(len)),
    fit: N.le(4n, Next.avail(len, pos))) -> {Next.field(t, pos, 0) == W.field(PackedWire.suffix(len, t, pos)) : U32}:
  %ListProof.drop_zero(&2, U32, PackedWire.suffix(len, t, pos)) :
    {Next.field(t, pos, 0) == W.field(_) : U32}
  field_at(len, t, pos, 0, hc, limit, hn, hu, hp, fit)

def skipped(+xs: Step.Octets(), +n: U32) -> Step.Octets():
  W.drop(xs, Nat.add(12n, U32.to_nat(n)))

def advance(fuel: Nat, +xs: Step.Octets(), +n: U32) -> Step.Octets():
  match fuel:
    case 0n:
      skipped(xs, n)
    case 1n+m:
      W.lift(m, skipped(xs, n))

def advance_after(fuel: Nat, +xs: Step.Octets()) -> {advance(fuel, xs, W.field(xs)) == Body.after(fuel, xs) : Step.Octets()}:
  match fuel:
    case 0n:
      {==}
    case 1n+m:
      {==}

def view(s: Next.Scan, +fuel: Nat, +xs: Step.Octets()) -> Step.Step():
  match s:
    case Next.Stop{J.Clean{}}:
      J.End{W.lift(fuel, xs)}
    case Next.Stop{J.Torn{}}:
      J.Short{W.lift(fuel, xs)}
    case Next.Stop{J.Corrupt{why}}:
      J.Bad{why, W.lift(fuel, xs)}
    case Next.Hit{+n, p}:
      J.Got{PackedWire.data(n, p), advance(fuel, xs, n)}

def verdict(ok: Bool, +fuel: Nat, +xs: Step.Octets(), +p: Tree.Tree<U32>,
    e: {PackedWire.data(W.field(xs), p) == W.take(W.drop(xs, 12n), U32.to_nat(W.field(xs))) : Step.Octets()}) ->
    {view(Next.verdict(ok, W.field(xs), p), fuel, xs) == Step.verdict(ok, W.take(W.drop(xs, 12n), U32.to_nat(W.field(xs))), W.lift(fuel, xs), Body.after(fuel, xs)) : Step.Step()}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +n = W.field(xs)
      %advance_after(fuel, xs) : {J.Got{PackedWire.data(n, p), advance(fuel, xs, n)} == J.Got{W.take(W.drop(xs, 12n), U32.to_nat(n)), _} : Step.Step()}
      Equal.cong(Step.Octets(), Step.Step(), r => J.Got{r, advance(fuel, xs, n)}, PackedWire.data(n, p), W.take(W.drop(xs, 12n), U32.to_nat(n)), e)

def payload_at(+len: U32, +t: Tree.Tree<U32>, +pos: U32, +n: U32, hc: PackedWire.Canon(len, t), +limit: Nat,
    hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n)),
    +fit: N.le(Nat.add(Nat.add(U32.to_nat(pos), 12n), U32.to_nat(n)), U32.to_nat(len))) ->
    {PackedWire.data(n, Next.payload(t, pos, n)) == W.take(W.drop(PackedWire.suffix(len, t, pos), 12n), U32.to_nat(n)) : Step.Octets()}:
  +i = U32.add(pos, 12)
  +p = U32.to_nat(pos)
  +k = U32.to_nat(n)
  +xs = PackedWire.data(len, t)
  +en = C.add_at(len, pos, 12, n, fit)
  %Equal.sym(Step.Octets(), W.drop(W.drop(xs, p), 12n), W.drop(xs, Nat.add(p, 12n)), Body.drop_add(p, 12n, xs)) : {PackedWire.data(n, Next.payload(t, pos, n)) == W.take(_, k) : Step.Octets()}
  %en : {PackedWire.data(n, Next.payload(t, pos, n)) == W.take(W.drop(xs, _), k) : Step.Octets()}
  Slice.payload(len, t, i, n, hc, limit, hn, hu,
    (%Equal.sym(Nat, U32.to_nat(i), Nat.add(p, 12n), en) : N.le(Nat.add(_, k), U32.to_nat(len)); fit))

def whole(ok: Bool, +fuel: Nat, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +hc: PackedWire.Canon(len, t), +limit: Nat,
    +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)), +hp: N.le(U32.to_nat(pos), U32.to_nat(len)),
    +e: {Nat.is_le(Nat.add(12n, U32.to_nat(W.field(PackedWire.suffix(len, t, pos)))), Next.avail(len, pos)) == ok : Bool}) ->
    {view(Next.whole(ok, t, pos, W.field(PackedWire.suffix(len, t, pos))), fuel, PackedWire.suffix(len, t, pos)) == Step.whole(ok, fuel, PackedWire.suffix(len, t, pos)) : Step.Step()}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +xs = PackedWire.suffix(len, t, pos)
      +n = W.field(xs)
      +k = U32.to_nat(n)
      +i = U32.add(pos, 12)
      +j = Nat.add(U32.to_nat(pos), 12n)
      +p = Next.payload(t, pos, n)
      +field = W.field(W.drop(xs, 8n))
      +payload = W.take(W.drop(xs, 12n), k)
      +h = Next.sandwich(12n, Nat.add(12n, k), Next.avail(len, pos), N.le_add_right(12n, k), e)
      +fit = C.within(len, pos, 12, n, hp, e)
      +ei = C.add_at(len, pos, 12, n, fit)
      +pc = Slice.canonical(len, t, i, n, hc, limit, hn, hu, (%Equal.sym(Nat, U32.to_nat(i), j, ei) : N.le(Nat.add(_, k), U32.to_nat(len)); fit))
      +hl = N.le_trans(k, Nat.add(j, k), U32.to_nat(len), N.le_add_left(k, j), fit)
      +hk = N.lt_of_le_of_lt(Nat.add(k, 3n), Nat.add(U32.to_nat(len), 3n), limit, N.add_le_add_right(k, U32.to_nat(len), 3n, hl), hn)
      +ep = payload_at(len, t, pos, n, hc, limit, hn, hu, fit)
      %Equal.sym(U32, Next.field(t, pos, 8), field, field_at(len, t, pos, 8, hc, limit, hn, hu, hp, h)) : {view(Next.verdict(U32.is_eq(CRC.crc(n, p), _), n, p), fuel, xs) == Step.whole(True{}, fuel, xs) : Step.Step()}
      %Equal.sym(U32, CRC.crc(n, p), J.list.crc(PackedWire.data(n, p)), CRCBytes.checksum(n, p, limit, pc, hk, hu)) : {view(Next.verdict(U32.is_eq(_, field), n, p), fuel, xs) == Step.whole(True{}, fuel, xs) : Step.Step()}
      %Equal.sym(Step.Octets(), PackedWire.data(n, p), payload, ep) : {view(Next.verdict(U32.is_eq(J.list.crc(_), field), n, p), fuel, xs) == Step.whole(True{}, fuel, xs) : Step.Step()}
      verdict(U32.is_eq(J.list.crc(payload), field), fuel, xs, p, ep)

def size(over: Bool, +fuel: Nat, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +hc: PackedWire.Canon(len, t), +limit: Nat,
    +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)), +hp: N.le(U32.to_nat(pos), U32.to_nat(len))) ->
    {view(Next.size(over, len, t, pos, W.field(PackedWire.suffix(len, t, pos))), fuel, PackedWire.suffix(len, t, pos)) == Step.size(over, fuel, PackedWire.suffix(len, t, pos)) : Step.Step()}:
  match over:
    case True{}:
      {==}
    case False{}:
      +xs = PackedWire.suffix(len, t, pos)
      +n = W.field(xs)
      +k = Nat.add(12n, U32.to_nat(n))
      +ok = Nat.is_le(k, Next.avail(len, pos))
      %Equal.sym(Nat, W.len(xs), Next.avail(len, pos), room(len, t, pos, hc, limit, hn, hu)) : {view(Next.whole(ok, t, pos, n), fuel, xs) == Step.whole(Nat.is_le(k, _), fuel, xs) : Step.Step()}
      whole(ok, fuel, len, t, pos, hc, limit, hn, hu, hp, {==})

def head(ok: Bool, +fuel: Nat, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, hc: PackedWire.Canon(len, t), +limit: Nat,
    hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: N.le(limit, L.pow2(32n)), hp: N.le(U32.to_nat(pos), U32.to_nat(len))) ->
    {view(Next.head(ok, max, len, t, pos, W.field(PackedWire.suffix(len, t, pos))), fuel, PackedWire.suffix(len, t, pos)) == Step.head(ok, fuel, max, PackedWire.suffix(len, t, pos)) : Step.Step()}:
  match ok:
    case False{}:
      {==}
    case True{}:
      size(U32.is_gt(W.field(PackedWire.suffix(len, t, pos)), max), fuel, len, t, pos, hc, limit, hn, hu, hp)

def start(both: Bool, +fuel: Nat, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +hc: PackedWire.Canon(len, t), +limit: Nat,
    +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)), +hp: N.le(U32.to_nat(pos), U32.to_nat(len)),
    e: {Nat.is_le(8n, Next.avail(len, pos)) == both : Bool}) ->
    {view(Next.start(both, max, len, t, pos), fuel, PackedWire.suffix(len, t, pos)) == Step.start(both, fuel, max, PackedWire.suffix(len, t, pos)) : Step.Step()}:
  match both:
    case False{}:
      {==}
    case True{}:
      +xs = PackedWire.suffix(len, t, pos)
      +n = W.field(xs)
      +inv = W.field(W.drop(xs, 4n))
      +h : N.le(8n, Next.avail(len, pos)) = e
      +four = Next.sandwich(4n, 8n, Next.avail(len, pos), {==}, h)
      %Equal.sym(U32, Next.field(t, pos, 0), n, zero_field(len, t, pos, hc, limit, hn, hu, hp, four)) : {view(Next.head(U32.is_eq(Next.field(t, pos, 4), U32.not(_)), max, len, t, pos, _), fuel, xs) == Step.start(True{}, fuel, max, xs) : Step.Step()}
      %Equal.sym(U32, Next.field(t, pos, 4), inv, field_at(len, t, pos, 4, hc, limit, hn, hu, hp, h)) : {view(Next.head(U32.is_eq(_, U32.not(n)), max, len, t, pos, n), fuel, xs) == Step.start(True{}, fuel, max, xs) : Step.Step()}
      head(U32.is_eq(inv, U32.not(n)), fuel, max, len, t, pos, hc, limit, hn, hu, hp)

def any(some: Bool, +fuel: Nat, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +hc: PackedWire.Canon(len, t), +limit: Nat,
    +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)), hp: N.le(U32.to_nat(pos), U32.to_nat(len))) ->
    {view(Next.any(some, max, len, t, pos), fuel, PackedWire.suffix(len, t, pos)) == Step.any(some, fuel, max, PackedWire.suffix(len, t, pos)) : Step.Step()}:
  match some:
    case False{}:
      {==}
    case True{}:
      +xs = PackedWire.suffix(len, t, pos)
      +ok = Nat.is_le(8n, Next.avail(len, pos))
      %Equal.sym(Nat, W.len(xs), Next.avail(len, pos), room(len, t, pos, hc, limit, hn, hu)) : {view(Next.start(ok, max, len, t, pos), fuel, xs) == Step.start(Nat.is_le(8n, _), fuel, max, xs) : Step.Step()}
      start(ok, fuel, max, len, t, pos, hc, limit, hn, hu, hp, {==})

def scan(+fuel: Nat, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +hc: PackedWire.Canon(len, t), +limit: Nat,
    +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n)), hp: N.le(U32.to_nat(pos), U32.to_nat(len))) ->
    {view(Next.scan(max, len, t, pos), fuel, PackedWire.suffix(len, t, pos)) == J.list.next(max, W.lift(fuel, PackedWire.suffix(len, t, pos))) : Step.Step()}:
  +xs = PackedWire.suffix(len, t, pos)
  +ok = Nat.is_le(1n, Next.avail(len, pos))
  %Step.scan_step(fuel, max, xs) : {view(Next.scan(max, len, t, pos), fuel, xs) == _ : Step.Step()}
  %Equal.sym(Nat, W.len(xs), Next.avail(len, pos), room(len, t, pos, hc, limit, hn, hu)) : {view(Next.scan(max, len, t, pos), fuel, xs) == Step.any(Nat.is_le(1n, _), fuel, max, xs) : Step.Step()}
  any(ok, fuel, max, len, t, pos, hc, limit, hn, hu, hp)
