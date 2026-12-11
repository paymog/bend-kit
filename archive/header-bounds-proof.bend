import Base
import ./archive.bend as Z
import ./header-array-proof.bend as A
import ./header-entry-proof.bend as E
import ./header-fields-proof.bend as F
import ./header-guards-proof.bend as G
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def HeaderOk(+len: Nat, +h: Z.Header) -> Data:
  match h:
    case Z.Header{+name, +nlen, +method, crc, +packed, +size, +data}:
      +Sigma<N.le(Nat.add(U32.to_nat(name), U32.to_nat(nlen)), len), _ =>
      +Sigma<N.le(Nat.add(U32.to_nat(data), U32.to_nat(packed)), len), _ =>
      +Sigma<{Z.supported(method) == True{} : Bool}, _ =>
      {Bool.or(U32.is_eq(method, 8), U32.is_eq(packed, size)) == True{} : Bool}>>>

def All(+len: Nat, +hs: E.Headers()) -> Data:
  match hs:
    case Nil{}: Unit
    case Con{+h, +t}: +Sigma<HeaderOk(len, h), _ => All(len, t)>

def StepOk(+len: Nat, r: E.Step()) -> Data:
  match r:
    case Fail{(code, msg)}: {code == 22 : U32}
    case Done{(p, +hs)}: All(len, hs)

def ResultOk(+len: Nat, r: E.DirResult()) -> Data:
  match r:
    case Fail{(code, msg)}: {code == 22 : U32}
    case Done{+hs}: All(len, hs)

def PrefixOk(+len: Nat, +h: List<&2, U32>, +p: U32) -> Type:
  N.le(Nat.add(U32.to_nat(U32.add(p, 46)), U32.to_nat(Z.u16(h, 28))), len) &
  {Z.supported(Z.u16(h, 10)) == True{} : Bool} & {G.store_size(h) == True{} : Bool}

def make_prefix(+len: Nat, +h: List<&2, U32>, +p: U32, +end: U32, hall: F.BytesOnly(h),
    bound: N.le(U32.to_nat(end), len), facts: {Z.supported(Z.u16(h, 10)) == True{} : Bool} &
      {B.fits(end, U32.add(p, 46), F.rest(h)) == True{} : Bool} & {G.store_size(h) == True{} : Bool}) -> PrefixOk(len, h, p):
  (method, fit, stored) = facts
  (G.range_narrow(U32.to_nat(U32.add(p, 46)), U32.to_nat(Z.u16(h, 28)), U32.to_nat(F.rest(h)), U32.to_nat(end), len,
    F.name_le_rest(h, hall), G.fits(end, U32.add(p, 46), F.rest(h), fit), bound), method, stored)

def record_ok(+len: Nat, +l: List<&2, U32>, +h: List<&2, U32>, +p: U32, +off: U32, prefix: PrefixOk(len, h, p),
    off_bound: N.le(U32.to_nat(off), len), guard: {E.local_guard(l, h, off) == None{} : Maybe<&2, String>}) -> HeaderOk(len, E.record(l, h, p)):
  (name, method, stored) = prefix
  +start = U32.add(E.local_name(h), E.local_extra(l))
  +packed = Z.u32(h, 20)
  +d = Nat.add(U32.to_nat(start), U32.to_nat(packed))
  (name, N.le_trans(d, U32.to_nat(off), len, G.fits(off, start, packed, G.lh_bounds(l, h, off, guard)), off_bound), method, stored)

def push(ok: Bool, +len: Nat, +hd: Z.Header, +next: U32, +acc: E.Headers(), h: HeaderOk(len, hd), pref: All(len, acc)) ->
    StepOk(len, E.push(ok, hd, next, acc)):
  match ok:
    case True{}: (h, pref)
    case False{}: {==}

def accept(err: Maybe<&2, String>, +len: Nat, +t: Tree.Tree<U32>, +l: List<&2, U32>, +h: List<&2, U32>, +p: U32, +next: U32, +off: U32, +acc: E.Headers(),
    eq: {E.local_guard(l, h, off) == err : Maybe<&2, String>}, pref: PrefixOk(len, h, p), off_bound: N.le(U32.to_nat(off), len), tail: All(len, acc)) ->
    StepOk(len, E.lh_name(err, t, E.local_name(h), E.record(l, h, p), next, acc)):
  match err:
    case Some{m}: {==}
    case None{}:
      +n = Z.u16(h, 28)
      +name = U32.add(p, 46)
      +ok = A.same(U32.to_nat(n), True{}, t, name, E.local_name(h))
      push(ok, len, E.record(l, h, p), next, acc, record_ok(len, l, h, p, off, pref, off_bound, eq), tail)

def local(ok: Bool, +len: Nat, +t: Tree.Tree<U32>, +h: List<&2, U32>, +p: U32, +next: U32, +off: U32, +acc: E.Headers(),
    pref: PrefixOk(len, h, p), off_bound: N.le(U32.to_nat(off), len), tail: All(len, acc)) -> StepOk(len, E.lh_at(ok, t, h, p, next, off, acc)):
  match ok:
    case False{}: {==}
    case True{}:
      +l = E.at(t, Z.u32(h, 42), 30)
      accept(E.local_guard(l, h, off), len, t, l, h, p, next, off, acc, {==}, pref, off_bound, tail)

def guarded(err: Maybe<&2, String>, +len: Nat, +t: Tree.Tree<U32>, +h: List<&2, U32>, +p: U32, +end: U32, +off: U32, +acc: E.Headers(),
    eq: {Z.cd.err(h, p, end) == err : Maybe<&2, String>}, hall: F.BytesOnly(h), de: N.le(U32.to_nat(end), len), dlo: N.le(U32.to_nat(off), len), ah: All(len, acc)) ->
    StepOk(len, E.cd_guarded(err, t, h, p, off, acc)):
  match err:
    case Some{m}: {==}
    case None{}:
      local(B.fits(off, Z.u32(h, 42), 30), len, t, h, p, E.next_entry(h, p), off, acc,
        make_prefix(len, h, p, end, hall, de, G.cd_facts(h, p, end, eq)), dlo, ah)

def entry(ok: Bool, +len: Nat, +t: Tree.Tree<U32>, +p: U32, +end: U32, +off: U32, +acc: E.Headers(),
    de: N.le(U32.to_nat(end), len), dlo: N.le(U32.to_nat(off), len), ah: All(len, acc)) -> StepOk(len, E.cd_entry(ok, t, p, end, off, acc)):
  match ok:
    case False{}: {==}
    case True{}:
      +h = E.at(t, p, 46)
      guarded(Z.cd.err(h, p, end), len, t, h, p, end, off, acc, {==}, F.grabbed(t, p, 46), de, dlo, ah)

def reverse_all(+hs: E.Headers(), +out: E.Headers(), +len: Nat, c: All(len, hs), o: All(len, out)) -> All(len, List.reverse.go(&2, Z.Header, hs, out)):
  match hs:
    case Nil{}: o
    case Con{+h, +t}:
      (a, b) = c
      reverse_all(t, Con{h, out}, len, b, (a, o))

def fin_end(ok: Bool, +len: Nat, +hs: E.Headers(), good: All(len, hs)) -> ResultOk(len, Z.cd.fin.end(ok, hs)):
  match ok:
    case True{}: reverse_all(hs, Nil{}, len, good, Unit{})
    case False{}: {==}

def fin(r: E.Step(), +len: Nat, +end: U32, h: StepOk(len, r)) -> ResultOk(len, Z.cd.fin(r, end)):
  match r:
    case Fail{(code, msg)}: h
    case Done{(+p, +hs)}: fin_end(U32.is_eq(p, end), len, hs, h)

def directory(k: Nat, r: E.Step(), +len: Nat, +t: Tree.Tree<U32>, +end: U32, +off: U32,
    +de: N.le(U32.to_nat(end), len), +dlo: N.le(U32.to_nat(off), len), h: StepOk(len, r)) -> ResultOk(len, E.directory(k, r, t, end, off)):
  match k:
    case 0n: fin(r, len, end, h)
    case 1n+q:
      match r:
        case Fail{(code, msg)}: h
        case Done{(+p, +hs)}:
          +ok = B.fits(end, p, 46)
          directory(q, E.cd_entry(ok, t, p, end, off, hs), len, t, end, off, de, dlo, entry(ok, len, t, p, end, off, hs, de, dlo, h))
