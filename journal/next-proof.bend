import Base
import ./pure.bend as J
import ./cursor-proof.bend as C
import ./crc-proof.bend as CRC
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

type Scan is Data:
  Stop{tail: J.Tail}
  Hit{size: U32, payload: Tree.Tree<U32>}

def Step() -> Type:
  J.Step<Bytes.Bytes, J.Cur>

def avail(+len: U32, +pos: U32) -> Nat:
  Nat.sub(U32.to_nat(len), U32.to_nat(pos))

def field(+t: Tree.Tree<U32>, +pos: U32, +at: U32) -> U32:
  C.word(t, U32.add(pos, at))

def payload(+t: Tree.Tree<U32>, +pos: U32, +n: U32) -> Tree.Tree<U32>:
  C.cut_tree(t, U32.add(pos, 12), n)

def after(+pos: U32, +n: U32) -> U32:
  U32.add(U32.add(pos, 12), n)

def native(+len: U32, +t: Tree.Tree<U32>, +pos: U32, scan: Scan) -> Step():
  match scan:
    case Stop{J.Clean{}}:
      J.End{C.cur(len, t, pos)}
    case Stop{J.Torn{}}:
      J.Short{C.cur(len, t, pos)}
    case Stop{J.Corrupt{why}}:
      J.Bad{why, C.cur(len, t, pos)}
    case Hit{+n, p}:
      J.Got{Bytes.Bytes{n, Tree.reify(U32, p)}, C.cur(len, t, after(pos, n))}

def verdict(ok: Bool, +n: U32, p: Tree.Tree<U32>) -> Scan:
  match ok:
    case True{}:
      Hit{n, p}
    case False{}:
      Stop{J.Corrupt{"checksum mismatch"}}

def whole(ok: Bool, +t: Tree.Tree<U32>, +pos: U32, +n: U32) -> Scan:
  match ok:
    case False{}:
      Stop{J.Torn{}}
    case True{}:
      +p = payload(t, pos, n)
      verdict(U32.is_eq(CRC.crc(n, p), field(t, pos, 8)), n, p)

def size(over: Bool, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +n: U32) -> Scan:
  match over:
    case True{}:
      Stop{J.Corrupt{"length over max"}}
    case False{}:
      whole(Nat.is_le(Nat.add(12n, U32.to_nat(n)), avail(len, pos)), t, pos, n)

def head(ok: Bool, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +n: U32) -> Scan:
  match ok:
    case False{}:
      Stop{J.Corrupt{"length check mismatch"}}
    case True{}:
      size(U32.is_gt(n, max), len, t, pos, n)

def start(both: Bool, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32) -> Scan:
  match both:
    case False{}:
      Stop{J.Torn{}}
    case True{}:
      +n = field(t, pos, 0)
      head(U32.is_eq(field(t, pos, 4), U32.not(n)), max, len, t, pos, n)

def any(some: Bool, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32) -> Scan:
  match some:
    case False{}:
      Stop{J.Clean{}}
    case True{}:
      start(Nat.is_le(8n, avail(len, pos)), max, len, t, pos)

def scan(+max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32) -> Scan:
  any(Nat.is_le(1n, avail(len, pos)), max, len, t, pos)

def next(+max: U32, c: J.Cur) -> Step():
  J.next(~Bytes.Bytes, ~J.Cur, ~J.cur.fits, ~J.cur.u32, ~J.cur.cut, ~J.cur.skip, ~J.cur.sum, max, c)

def next.any(+max: U32, r: J.Cur & Bool) -> Step():
  J.next.any(~Bytes.Bytes, ~J.Cur, ~J.cur.fits, ~J.cur.u32, ~J.cur.cut, ~J.cur.skip, ~J.cur.sum, max, r)

def next.start(+max: U32, r: J.Cur & Bool) -> Step():
  J.next.start(~Bytes.Bytes, ~J.Cur, ~J.cur.fits, ~J.cur.u32, ~J.cur.cut, ~J.cur.skip, ~J.cur.sum, max, r)

def next.len(+max: U32, r: J.Cur & U32) -> Step():
  J.next.len(~Bytes.Bytes, ~J.Cur, ~J.cur.fits, ~J.cur.u32, ~J.cur.cut, ~J.cur.skip, ~J.cur.sum, max, r)

def next.lenx(+max: U32, +n: U32, r: J.Cur & U32) -> Step():
  J.next.lenx(~Bytes.Bytes, ~J.Cur, ~J.cur.fits, ~J.cur.u32, ~J.cur.cut, ~J.cur.skip, ~J.cur.sum, max, n, r)

def next.head(ok: Bool, +max: U32, +n: U32, c: J.Cur) -> Step():
  J.next.head(~Bytes.Bytes, ~J.Cur, ~J.cur.fits, ~J.cur.u32, ~J.cur.cut, ~J.cur.skip, ~J.cur.sum, ok, max, n, c)

def next.size(over: Bool, +n: U32, c: J.Cur) -> Step():
  J.next.size(~Bytes.Bytes, ~J.Cur, ~J.cur.fits, ~J.cur.u32, ~J.cur.cut, ~J.cur.skip, ~J.cur.sum, over, n, c)

def next.body(ok: Bool, +n: U32, c: J.Cur) -> Step():
  J.next.body(~Bytes.Bytes, ~J.Cur, ~J.cur.u32, ~J.cur.cut, ~J.cur.skip, ~J.cur.sum, n, (c, ok))

def next.want(+n: U32, r: J.Cur & U32) -> Step():
  J.next.want(~Bytes.Bytes, ~J.Cur, ~J.cur.cut, ~J.cur.skip, ~J.cur.sum, n, r)

def next.cut(+n: U32, +want: U32, r: J.Cur & Bytes.Bytes) -> Step():
  J.next.cut(~Bytes.Bytes, ~J.Cur, ~J.cur.skip, ~J.cur.sum, want, n, r)

def next.summed(+n: U32, +want: U32, c: J.Cur, r: Bytes.Bytes & U32) -> Step():
  J.next.summed(~Bytes.Bytes, ~J.Cur, ~J.cur.skip, want, n, c, r)

def sandwich(+a: Nat, +b: Nat, +c: Nat, h: N.le(a, b), k: N.le(b, c)) -> N.le(a, c):
  N.le_trans(a, b, c, h, k)

def sum_step(ok: Bool, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +n: U32, +p: Tree.Tree<U32>) ->
    {native(len, t, pos, verdict(ok, n, p)) == J.next.verdict(~Bytes.Bytes, ~J.Cur, ~J.cur.skip, ok, n, C.cur(len, t, pos), Bytes.Bytes{n, Tree.reify(U32, p)}) : Step()}:
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}

def whole_step(ok: Bool, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +n: U32, +hp: N.le(U32.to_nat(pos), U32.to_nat(len)),
    e: {Nat.is_le(Nat.add(12n, U32.to_nat(n)), avail(len, pos)) == ok : Bool}) ->
    {native(len, t, pos, whole(ok, t, pos, n)) == next.body(ok, n, C.cur(len, t, pos)) : Step()}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +r = avail(len, pos)
      +p = payload(t, pos, n)
      +want = field(t, pos, 8)
      +z = CRC.crc(n, p)
      +s = whole(True{}, t, pos, n)
      +bound : N.le(Nat.add(12n, U32.to_nat(n)), r) = e
      +hh = sandwich(12n, Nat.add(12n, U32.to_nat(n)), r, N.le_add_right(12n, U32.to_nat(n)), bound)
      +hsum = C.fits_absolute(len, pos, 8, 4, C.within(len, pos, 8, 4, hp, hh))
      +hcut = C.within(len, pos, 12, n, hp, bound)
      %C.get4(len, t, pos, 8, hsum) : {native(len, t, pos, s) == next.want(n, _) : Step()}
      %C.cut_exact(len, t, pos, 12, n, hcut) : {native(len, t, pos, s) == next.cut(n, want, _) : Step()}
      %CRC.crc_tree(n, p) : {native(len, t, pos, s) == next.summed(n, want, C.cur(len, t, pos), _) : Step()}
      sum_step(U32.is_eq(z, want), len, t, pos, n, p)

def size_step(over: Bool, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +n: U32, +hp: N.le(U32.to_nat(pos), U32.to_nat(len))) ->
    {native(len, t, pos, size(over, len, t, pos, n)) == next.size(over, n, C.cur(len, t, pos)) : Step()}:
  match over:
    case True{}:
      {==}
    case False{}:
      +ok = Nat.is_le(Nat.add(12n, U32.to_nat(n)), avail(len, pos))
      %C.fits(len, t, pos, 12, n, hp) : {native(len, t, pos, size(False{}, len, t, pos, n)) == J.next.body(~Bytes.Bytes, ~J.Cur, ~J.cur.u32, ~J.cur.cut, ~J.cur.skip, ~J.cur.sum, n, _) : Step()}
      whole_step(ok, len, t, pos, n, hp, {==})

def head_step(ok: Bool, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +n: U32, hp: N.le(U32.to_nat(pos), U32.to_nat(len))) ->
    {native(len, t, pos, head(ok, max, len, t, pos, n)) == next.head(ok, max, n, C.cur(len, t, pos)) : Step()}:
  match ok:
    case False{}:
      {==}
    case True{}:
      size_step(U32.is_gt(n, max), len, t, pos, n, hp)

def start_step(both: Bool, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +hp: N.le(U32.to_nat(pos), U32.to_nat(len)),
    e: {Nat.is_le(8n, avail(len, pos)) == both : Bool}) ->
    {native(len, t, pos, start(both, max, len, t, pos)) == next.start(max, (C.cur(len, t, pos), both)) : Step()}:
  match both:
    case False{}:
      {==}
    case True{}:
      +h : N.le(8n, avail(len, pos)) = e
      +h0 = C.within(len, pos, 0, 4, hp, sandwich(4n, 8n, avail(len, pos), {==}, h))
      +h4 = C.within(len, pos, 4, 4, hp, h)
      +n = field(t, pos, 0)
      +ok = U32.is_eq(field(t, pos, 4), U32.not(n))
      +s = start(True{}, max, len, t, pos)
      %C.get4(len, t, pos, 0, C.fits_absolute(len, pos, 0, 4, h0)) : {native(len, t, pos, s) == next.len(max, _) : Step()}
      %C.get4(len, t, pos, 4, C.fits_absolute(len, pos, 4, 4, h4)) : {native(len, t, pos, s) == next.lenx(max, n, _) : Step()}
      head_step(ok, max, len, t, pos, n, hp)

def any_step(some: Bool, +max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +hp: N.le(U32.to_nat(pos), U32.to_nat(len))) ->
    {native(len, t, pos, any(some, max, len, t, pos)) == next.any(max, (C.cur(len, t, pos), some)) : Step()}:
  match some:
    case False{}:
      {==}
    case True{}:
      %C.fits(len, t, pos, 0, 8, hp) : {native(len, t, pos, any(True{}, max, len, t, pos)) == next.start(max, _) : Step()}
      start_step(Nat.is_le(8n, avail(len, pos)), max, len, t, pos, hp, {==})

def scan_step(+max: U32, +len: U32, +t: Tree.Tree<U32>, +pos: U32, +hp: N.le(U32.to_nat(pos), U32.to_nat(len))) ->
    {native(len, t, pos, scan(max, len, t, pos)) == next(max, C.cur(len, t, pos)) : Step()}:
  %C.fits(len, t, pos, 0, 1, hp) : {native(len, t, pos, scan(max, len, t, pos)) == next.any(max, _) : Step()}
  any_step(Nat.is_le(1n, avail(len, pos)), max, len, t, pos, hp)
