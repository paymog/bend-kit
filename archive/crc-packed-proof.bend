import Base
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import bend-kit-hash@0.4.6.0/hash.bend as H
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as A
import ../journal/crc-proof.bend as CRC
import ./archive.bend as Archive
import ./crc-walk-proof.bend as W
import ./crc-layout-proof.bend as Layout
import ./crc-tail-proof.bend as Tail

def ref(+len: U32, +t: A.Tree<U32>) -> U32:
  +n = U32.to_nat(U32.shrn(len, 2n))
  U32.xor(Tail.last(len, t, W.walk(n, t, 0, 4294967295)), 4294967295)

def digest(r: Bytes.Bytes & U32) -> U32:
  Archive.crc.value(H.crc.fin(r))

def complete_words(+q: U32, +t: A.Tree<U32>, +lim: Nat, +eq: {L.pow2(32n) == lim : Nat},
    skip_groups: {W.skip(U32.to_nat(U32.shrn(q, 2n)), 0) == U32.shln(U32.shrn(q, 2n), 2n) : U32},
    skip_lane: {Tail.move8(Layout.units(U32.shrn(q, 1n)), U32.shln(U32.shrn(q, 2n), 2n)) == U32.shln(U32.shrn(q, 1n), 1n) : U32}) ->
    {W.walk(Layout.units(q), t, U32.shln(U32.shrn(q, 1n), 1n),
      W.walk(Nat.double(Layout.units(U32.shrn(q, 1n))), t, U32.shln(U32.shrn(q, 2n), 2n),
        W.walk(W.group_count(U32.to_nat(U32.shrn(q, 2n))), t, 0, 4294967295))) == W.walk(U32.to_nat(q), t, 0, 4294967295) : U32}:
  +n = U32.to_nat(U32.shrn(q, 2n))
  +a = Layout.units(U32.shrn(q, 1n))
  +b = Layout.units(q)
  +r = Nat.add(Nat.double(a), b)
  +i = U32.shln(U32.shrn(q, 2n), 2n)
  +j = U32.shln(U32.shrn(q, 1n), 1n)
  +h = W.walk(W.group_count(n), t, 0, 4294967295)
  +h8 = W.walk(Nat.double(a), t, i, h)
  %Layout.count(q) : {W.walk(b, t, j, h8) == W.walk(_, t, 0, 4294967295) : U32}
  %Equal.sym(U32, W.walk(Nat.add(W.group_count(n), r), t, 0, 4294967295), W.walk(r, t, W.skip(n, 0), h), W.split(n, r, t, 0, 4294967295, lim, eq)) :
    {W.walk(b, t, j, h8) == _ : U32}
  %skip_lane : {W.walk(b, t, _, h8) == W.walk(r, t, W.skip(n, 0), h) : U32}
  %Equal.sym(U32, W.skip(n, 0), i, skip_groups) : {W.walk(b, t, Tail.move8(a, i), h8) == W.walk(r, t, _, h) : U32}
  Equal.sym(U32, W.walk(r, t, i, h), W.walk(b, t, Tail.move8(a, i), h8), Tail.split8(a, b, t, i, h, lim, eq, Layout.bit_count(U32.shrn(q, 1n))))

def short_crc(+len: U32, +t: A.Tree<U32>) -> {Archive.crc.value(H.crc.choose(True{}, len, W.array(t))) == ref(len, t) : U32}:
  +q = U32.to_nat(U32.shrn(len, 2n))
  +h = W.walk(q, t, 0, 4294967295)
  %Equal.sym(Array<U32> & U32, H.wfrom(~U32, ~H.crc.word, q, W.array(t), 0, 4294967295), (W.array(t), h), W.fold_words(q, t, 0, 4294967295)) :
    {digest(H.bytewise.rest(~U32, ~H.crc.byte, len, _)) == ref(len, t) : U32}
  %Equal.sym(Bytes.Bytes & U32, H.bytewise.rest(~U32, ~H.crc.byte, len, (W.array(t), h)), (Bytes.Bytes{len, W.array(t)}, Tail.last(len, t, h)), Tail.last_exact(len, t, h)) :
    {digest(_) == ref(len, t) : U32}
  {==}

def Indices(+len: U32) -> Type:
  {W.skip(U32.to_nat(U32.shrn(len, 4n)), 0) == U32.shln(U32.shrn(len, 4n), 2n) : U32} &
    {Tail.move8(Layout.units(U32.shrn(len, 3n)), U32.shln(U32.shrn(len, 4n), 2n)) == U32.shln(U32.shrn(len, 3n), 1n) : U32}

def long_crc(+len: U32, +t: A.Tree<U32>, +lim: Nat, +eq: {L.pow2(32n) == lim : Nat}, indices: Indices(len)) ->
    {Archive.crc.value(H.crc.choose(False{}, len, W.array(t))) == ref(len, t) : U32}:
  (ex, ex8) = indices
  +q = U32.shrn(len, 2n)
  +n = U32.to_nat(U32.shrn(len, 4n))
  +a = Layout.units(U32.shrn(len, 3n))
  +b = Layout.units(q)
  +g = W.group_count(n)
  +i = U32.shln(U32.shrn(len, 4n), 2n)
  +j = U32.shln(U32.shrn(len, 3n), 1n)
  +h = W.walk(g, t, 0, 4294967295)
  +h8 = W.walk(Nat.double(a), t, i, h)
  +h4 = W.walk(b, t, j, h8)
  +full = W.walk(U32.to_nat(q), t, 0, 4294967295)
  %CRC.braid.long(len, t) : {Archive.crc.value(_) == ref(len, t) : U32}
  %Equal.sym(Array<U32> & U32, H.crc.fold16(n, (W.array(t), 4294967295), 0), (W.array(t), h), W.fold16(n, t, 0, 4294967295, lim, eq)) :
    {digest(H.crc.rest16(len, _)) == ref(len, t) : U32}
  %Equal.sym(Array<U32> & U32, H.dfrom(~U32, ~H.crc.lane, a, W.array(t), i, h), (W.array(t), h8), Tail.rest8(a, t, i, h, Layout.bit_count(U32.shrn(len, 3n)))) :
    {digest(H.crc.rest(len, _)) == ref(len, t) : U32}
  %Equal.sym(Array<U32> & U32, H.wfrom(~U32, ~H.crc.word, b, W.array(t), j, h8), (W.array(t), h4), W.fold_words(b, t, j, h8)) :
    {digest(H.bytewise.rest(~U32, ~H.crc.byte, len, _)) == ref(len, t) : U32}
  %Equal.sym(Bytes.Bytes & U32, H.bytewise.rest(~U32, ~H.crc.byte, len, (W.array(t), h4)), (Bytes.Bytes{len, W.array(t)}, Tail.last(len, t, h4)), Tail.last_exact(len, t, h4)) :
    {digest(_) == ref(len, t) : U32}
  Equal.cong(U32, U32, x => U32.xor(Tail.last(len, t, x), 4294967295), h4, full,
    complete_words(q, t, lim, eq, ex, ex8))

def tree_proof(short: Bool, +len: U32, +t: A.Tree<U32>, +lim: Nat, eq: {L.pow2(32n) == lim : Nat}, indices: Indices(len)) ->
    {Archive.crc.value(H.crc.choose(short, len, W.array(t))) == ref(len, t) : U32}:
  match short:
    case True{}: short_crc(len, t)
    case False{}: long_crc(len, t, lim, eq, indices)

def finish_move(+q: U32, +lim: Nat, +eq: {L.pow2(32n) == lim : Nat},
    middle: {U32.to_nat(U32.shln(U32.shrn(q, 1n), 1n)) == Nat.add(W.group_count(U32.to_nat(U32.shrn(q, 2n))), Nat.double(Layout.units(U32.shrn(q, 1n)))) : Nat},
    +start: {U32.to_nat(U32.shln(U32.shrn(q, 2n), 2n)) == W.group_count(U32.to_nat(U32.shrn(q, 2n))) : Nat}) ->
    {Tail.move8(Layout.units(U32.shrn(q, 1n)), U32.shln(U32.shrn(q, 2n), 2n)) == U32.shln(U32.shrn(q, 1n), 1n) : U32}:
  +y = U32.shrn(q, 1n)
  +z = U32.shrn(q, 2n)
  +i = U32.shln(z, 2n)
  +j = U32.shln(y, 1n)
  +g = W.group_count(U32.to_nat(z))
  +a = Layout.units(y)
  +b = Layout.units(q)
  +k = Nat.double(a)
  room : N.lt(Nat.add(g, k), lim) =
    Layout.right_room(Nat.add(g, k), b, U32.to_nat(q), lim,
      Equal.trans(Nat, Nat.add(Nat.add(g, k), b), Nat.add(g, Nat.add(k, b)), U32.to_nat(q), N.add_assoc(g, k, b), Layout.count(q)), Layout.within(q, lim, eq))
  Tail.move_exact(a, i, j, lim, eq, Layout.bit_count(y),
    (%Equal.sym(Nat, U32.to_nat(i), g, start) : {U32.to_nat(j) == Nat.add(_, k) : Nat}; middle),
    (%Equal.sym(Nat, U32.to_nat(i), g, start) : N.lt(Nat.add(_, k), lim); room))
def finish_indices(+q: U32, +lim: Nat, eq: {L.pow2(32n) == lim : Nat},
    known: {W.skip(U32.to_nat(U32.shrn(q, 2n)), 0) == U32.shln(U32.shrn(q, 2n), 2n) : U32} &
      {U32.to_nat(U32.shln(U32.shrn(q, 1n), 1n)) == Nat.add(W.group_count(U32.to_nat(U32.shrn(q, 2n))), Nat.double(Layout.units(U32.shrn(q, 1n)))) : Nat} &
      {U32.to_nat(U32.shln(U32.shrn(q, 2n), 2n)) == W.group_count(U32.to_nat(U32.shrn(q, 2n))) : Nat}) ->
    {W.skip(U32.to_nat(U32.shrn(q, 2n)), 0) == U32.shln(U32.shrn(q, 2n), 2n) : U32} &
    {Tail.move8(Layout.units(U32.shrn(q, 1n)), U32.shln(U32.shrn(q, 2n), 2n)) == U32.shln(U32.shrn(q, 1n), 1n) : U32}:
  match known:
    case Tuple{first, Tuple{middle, start}}:
      (first, finish_move(q, lim, eq, middle, start))

def exact(+len: U32, +t: A.Tree<U32>) -> {Archive.crc32(Bytes.Bytes{len, W.array(t)}) == ref(len, t) : U32}:
  +lim = L.pow2(32n)
  +q = U32.shrn(len, 2n)
  tree_proof(U32.is_lt(len, 32), len, t, lim, {==}, finish_indices(q, lim, {==}, Layout.layout(q, lim, {==})))

def snapshot_ref(+len: U32, -a: Array<U32>, s: A.Snapshot(U32, a)) -> U32:
  match s:
    case Tuple{t, facts}: ref(len, t)

def reference(b: Bytes.Bytes) -> U32:
  match b:
    case Bytes.Bytes{len, a}: snapshot_ref(len, a, A.snapshot(U32, a))

def from_snapshot(+len: U32, -a: Array<U32>, s: A.Snapshot(U32, a)) ->
    {Archive.crc32(Bytes.Bytes{len, a}) == snapshot_ref(len, a, s) : U32}:
  match s:
    case Tuple{+t, Tuple{same, u}}:
      %same : {Archive.crc32(Bytes.Bytes{len, _}) == ref(len, t) : U32}
      exact(len, t)

def all_inputs(+len: U32, a: Array<U32>) -> {Archive.crc32(Bytes.Bytes{len, a}) == reference(Bytes.Bytes{len, a}) : U32}:
  from_snapshot(len, a, A.snapshot(U32, a))
