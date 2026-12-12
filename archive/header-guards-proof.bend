import Base
import ./archive.bend as Z
import ./header-entry-proof.bend as E
import ./header-fields-proof.bend as F
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolP

def none(x: Maybe<&2, String>) -> Bool:
  match x:
    case None{}: True{}
    case Some{m}: False{}

def some_none(+msg: String, e: {Some{msg} == None{} : Maybe<&2, String>}) -> Empty:
  BoolP.false_ne_true()(Equal.cong(Maybe<&2, String>, Bool, none, Some{msg}, None{}, e))

def guard_ok(ok: Bool, +msg: String, -next: Maybe<&2, String>, h: {Z.why(ok, msg, next) == None{} : Maybe<&2, String>}) -> {ok == True{} : Bool}:
  match ok:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool}, some_none(msg, h))

def guard_tail(ok: Bool, +msg: String, -next: Maybe<&2, String>, h: {Z.why(ok, msg, next) == None{} : Maybe<&2, String>}) -> {next == None{} : Maybe<&2, String>}:
  match ok:
    case True{}: h
    case False{}: Empty.absurd({next == None{} : Maybe<&2, String>}, some_none(msg, h))

def left(a: Bool, b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}: e
    case True{}: {==}

def right(a: Bool, b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}: Empty.absurd({b == True{} : Bool}, BoolP.false_ne_true()(e))
    case True{}: e

def le(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> N.le(U32.to_nat(a), U32.to_nat(b)):
  %L.u32_is_le_nat(a, b) : {_ == True{} : Bool}
  h

def lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> N.lt(U32.to_nat(a), U32.to_nat(b)):
  %L.u32_is_lt_nat(a, b) : {_ == True{} : Bool}
  h

def not_lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == False{} : Bool}) -> N.le(U32.to_nat(b), U32.to_nat(a)):
  N.le_of_not_lt(U32.to_nat(a), U32.to_nat(b), (%L.u32_is_lt_nat(a, b) : {_ == False{} : Bool}; h))

def fits(+len: U32, +p: U32, +n: U32, +h: {B.fits(len, p, n) == True{} : Bool}) -> N.le(Nat.add(U32.to_nat(p), U32.to_nat(n)), U32.to_nat(len)):
  +a = U32.to_nat(n)
  +b = U32.to_nat(p)
  +hi = U32.to_nat(len)
  +first = U32.is_le(n, len)
  +after = U32.is_le(p, U32.sub(len, n))
  +low = le(n, len, left(first, after, h))
  +room : N.le(b, Nat.sub(hi, a)) = (
    %L.u32_sub_nat(len, n, low) : N.le(b, _)
    le(p, U32.sub(len, n), right(first, after, h)))
  %N.add_comm(a, b) : N.le(_, hi)
  %N.add_sub_of_le(a, hi, low) : N.le(Nat.add(a, b), _)
  N.add_le_add_left(b, Nat.sub(hi, a), a, room)

def range_narrow(+p: Nat, +n: Nat, +m: Nat, +end: Nat, +cap: Nat, a: N.le(n, m), b: N.le(Nat.add(p, m), end), c: N.le(end, cap)) ->
    N.le(Nat.add(p, n), cap):
  N.le_trans(Nat.add(p, n), Nat.add(p, m), cap, N.add_le_add_left(n, m, p, a),
    N.le_trans(Nat.add(p, m), end, cap, b, c))

def offset_in(+p: Nat, +n: Nat, +len: Nat, h: N.le(Nat.add(p, n), len)) -> N.le(p, len):
  N.le_trans(p, Nat.add(p, n), len, N.le_add_right(p, n), h)

def add_in(+p: U32, +n: U32, +len: U32, h: N.le(Nat.add(U32.to_nat(p), U32.to_nat(n)), U32.to_nat(len))) ->
    {U32.to_nat(U32.add(p, n)) == Nat.add(U32.to_nat(p), U32.to_nat(n)) : Nat}:
  L.u32_add_nat(p, n, N.lt_of_le_of_lt(Nat.add(U32.to_nat(p), U32.to_nat(n)), U32.to_nat(len), L.pow2(32n), h, L.u32_to_nat_lt(len)))

def store_size(+h: List<&2, U32>) -> Bool:
  Bool.or(U32.is_eq(Z.u16(h, 10), 8), U32.is_eq(Z.u32(h, 20), Z.u32(h, 24)))

def cd_zip64(+h: List<&2, U32>) -> Bool:
  Bool.or(Bool.or(U32.is_eq(Z.u32(h, 20), 4294967295), U32.is_eq(Z.u32(h, 24), 4294967295)), U32.is_eq(Z.u32(h, 42), 4294967295))

def cd_facts(+h: List<&2, U32>, +p: U32, +end: U32, ok: {Z.cd.err(h, p, end) == None{} : Maybe<&2, String>}) ->
    {Z.supported(Z.u16(h, 10)) == True{} : Bool} &
    {B.fits(end, U32.add(p, 46), F.rest(h)) == True{} : Bool} &
    {store_size(h) == True{} : Bool}:
  +sig = U32.is_eq(Z.u32(h, 0), 33639248)
  +enc = Bool.not(Z.encrypted(Z.u16(h, 8)))
  +method = Z.u16(h, 10)
  +supported = Z.supported(method)
  +non64 = Bool.not(cd_zip64(h))
  +disk = U32.is_eq(Z.u16(h, 34), 0)
  +fits0 = B.fits(end, U32.add(p, 46), F.rest(h))
  +size = store_size(h)
  +r6 = Z.why(size, "stored entry sizes differ", None{})
  +r5 = Z.why(fits0, "central directory header runs past the directory", r6)
  +r4 = Z.why(disk, "multi-disk ZIP is unsupported", r5)
  +r3 = Z.why(non64, "ZIP64 is unsupported", r4)
  +r2 = Z.why(supported, "unsupported compression method " ++ U32.show(method), r3)
  +r1 = Z.why(enc, "encrypted entries are unsupported", r2)
  +h1 = guard_tail(sig, "bad central directory header signature", r1, ok)
  +h2 = guard_tail(enc, "encrypted entries are unsupported", r2, h1)
  +h3 = guard_tail(supported, "unsupported compression method " ++ U32.show(method), r3, h2)
  +h4 = guard_tail(non64, "ZIP64 is unsupported", r4, h3)
  +h5 = guard_tail(disk, "multi-disk ZIP is unsupported", r5, h4)
  +h6 = guard_tail(fits0, "central directory header runs past the directory", r6, h5)
  (guard_ok(supported, "unsupported compression method " ++ U32.show(method), r3, h2),
    guard_ok(fits0, "central directory header runs past the directory", r6, h5), guard_ok(size, "stored entry sizes differ", None{}, h6))

def lh_bounds(+l: List<&2, U32>, +h: List<&2, U32>, +off: U32, ok: {E.local_guard(l, h, off) == None{} : Maybe<&2, String>}) ->
    {B.fits(off, U32.add(E.local_name(h), E.local_extra(l)), Z.u32(h, 20)) == True{} : Bool}:
  +sig = U32.is_eq(Z.u32(l, 0), 67324752)
  +enc = Bool.not(Z.encrypted(Z.u16(l, 6)))
  +method = U32.is_eq(Z.u16(l, 8), Z.u16(h, 10))
  +name = U32.is_eq(Z.u16(l, 26), Z.u16(h, 28))
  +head = B.fits(off, E.local_name(h), E.local_extra(l))
  +data = B.fits(off, U32.add(E.local_name(h), E.local_extra(l)), Z.u32(h, 20))
  +r5 = Z.why(data, "entry data runs past the central directory", None{})
  +r4 = Z.why(head, "local header runs past the central directory", r5)
  +r3 = Z.why(name, "local header name differs from the central directory", r4)
  +r2 = Z.why(method, "local header method differs from the central directory", r3)
  +r1 = Z.why(enc, "encrypted entries are unsupported", r2)
  +h1 = guard_tail(sig, "bad local header signature", r1, ok)
  +h2 = guard_tail(enc, "encrypted entries are unsupported", r2, h1)
  +h3 = guard_tail(method, "local header method differs from the central directory", r3, h2)
  +h4 = guard_tail(name, "local header name differs from the central directory", r4, h3)
  +h5 = guard_tail(head, "local header runs past the central directory", r5, h4)
  guard_ok(data, "entry data runs past the central directory", None{}, h5)

def eocd_bounds(+x: List<&2, U32>, +e: U32, ok: {Z.eocd.err(x, e) == None{} : Maybe<&2, String>}) ->
    {B.fits(e, Z.u32(x, 16), Z.u32(x, 12)) == True{} : Bool}:
  +disk = Bool.and(Bool.and(U32.is_eq(Z.u16(x, 4), 0), U32.is_eq(Z.u16(x, 6), 0)), U32.is_eq(Z.u16(x, 8), Z.u16(x, 10)))
  +non64 = Bool.not(Bool.or(Bool.or(U32.is_eq(Z.u16(x, 10), 65535), U32.is_eq(Z.u32(x, 12), 4294967295)), U32.is_eq(Z.u32(x, 16), 4294967295)))
  +fits0 = B.fits(e, Z.u32(x, 16), Z.u32(x, 12))
  +r2 = Z.why(fits0, "central directory is out of bounds", None{})
  +r1 = Z.why(non64, "ZIP64 is unsupported", r2)
  +h1 = guard_tail(disk, "multi-disk ZIP is unsupported", r1, ok)
  +h2 = guard_tail(non64, "ZIP64 is unsupported", r2, h1)
  guard_ok(fits0, "central directory is out of bounds", None{}, h2)
