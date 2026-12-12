import Base
import ./archive.bend as Z
import ./header-array-proof.bend as A
import ./header-entry-proof.bend as E
import ./header-scan-proof.bend as S
import ./header-guards-proof.bend as G
import ./header-bounds-proof.bend as K
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def min_case(small: Bool, +a: U32, +b: U32, e: {U32.is_lt(a, b) == small : Bool}) ->
    N.le(U32.to_nat(Bool.pick(U32, small, a, b)), U32.to_nat(a)):
  match small:
    case True{}: N.le_refl(U32.to_nat(a))
    case False{}: G.not_lt(a, b, e)

def min_left(+a: U32, +b: U32) -> N.le(U32.to_nat(U32.min(a, b)), U32.to_nat(a)):
  match a b:
    case U32{+u} U32{+v}: min_case(U32.is_lt(U32{u}, U32{v}), U32{u}, U32{v}, {==})

def Location(+cap: Nat, pos: Maybe<&2, U32>) -> Data:
  match pos:
    case None{}: Unit
    case Some{+p}: N.le(U32.to_nat(p), cap)

def search(f: Nat, +hit: Bool, +t: Tree.Tree<U32>, +len: U32, +p: U32, +cap: Nat,
    +room: N.le(f, U32.to_nat(p)), within: N.le(U32.to_nat(p), cap)) -> Location(cap, S.search(f, hit, t, len, p)):
  match f hit:
    case 0n True{}: within
    case 0n False{}: Unit{}
    case 1n+q True{}: within
    case 1n+ +q False{}:
      +i = U32.to_nat(p)
      +j = U32.sub(p, 1)
      +one = N.le_trans(1n, 1n+q, i, N.succ_le_succ(0n, q, N.zero_le(q)), room)
      +ej = L.u32_sub_nat(p, 1, one)
      +fuel : N.le(q, U32.to_nat(j)) = (
        %Equal.sym(Nat, U32.to_nat(j), Nat.sub(i, 1n), ej) : N.le(q, _)
        %N.sub_zero(q) : N.le(_, Nat.sub(i, 1n))
        N.sub_le_sub_right(1n+q, i, room, 1n))
      +small : N.le(U32.to_nat(j), i) = (
        %Equal.sym(Nat, U32.to_nat(j), Nat.sub(i, 1n), ej) : N.le(_, i)
        N.sub_le(i, 1n))
      search(q, S.window(t, len, j), t, len, j, cap, fuel, N.le_trans(U32.to_nat(j), i, cap, small, within))

def checked(err: Maybe<&2, String>, +t: Tree.Tree<U32>, +x: List<&2, U32>, +e: U32, +cap: Nat,
    ok: {Z.eocd.err(x, e) == err : Maybe<&2, String>}, +seen: N.le(U32.to_nat(e), cap)) ->
    K.ResultOk(cap, S.checked(err, t, x)):
  match err:
    case Some{msg}: {==}
    case None{}:
      +off = Z.u32(x, 16)
      +size = Z.u32(x, 12)
      +end = U32.add(off, size)
      +sum = Nat.add(U32.to_nat(off), U32.to_nat(size))
      +bound = G.fits(e, off, size, G.eocd_bounds(x, e, ok))
      +ed = G.add_in(off, size, e, bound)
      +dend : N.le(U32.to_nat(end), cap) = (
        %Equal.sym(Nat, U32.to_nat(end), sum, ed) : N.le(_, cap)
        N.le_trans(sum, U32.to_nat(e), cap, bound, seen))
      +dstart = N.le_trans(U32.to_nat(off), U32.to_nat(e), cap, G.offset_in(U32.to_nat(off), U32.to_nat(size), U32.to_nat(e), bound), seen)
      K.directory(U32.to_nat(Z.u16(x, 10)), Done{(off, Nil{})}, cap, t, end, off, dend, dstart, Unit{})

def found(pos: Maybe<&2, U32>, +t: Tree.Tree<U32>, +cap: Nat, safe: Location(cap, pos)) -> K.ResultOk(cap, S.found(pos, t)):
  match pos:
    case None{}: {==}
    case Some{+p}:
      +x = E.at(t, p, 22)
      checked(Z.eocd.err(x, p), t, x, p, cap, {==}, safe)

def diagnostic(short: Bool, +t: Tree.Tree<U32>, +len: U32, h: {U32.is_lt(len, 22) == short : Bool}) ->
    K.ResultOk(U32.to_nat(len), S.headers_at(short, t, len)):
  match short:
    case True{}: {==}
    case False{}:
      +cap = U32.to_nat(len)
      +p = U32.sub(len, 22)
      +rec = G.not_lt(len, 22, h)
      +pp = L.u32_sub_nat(len, 22, rec)
      +in_bounds : N.le(U32.to_nat(p), cap) = (
        %Equal.sym(Nat, U32.to_nat(p), Nat.sub(cap, 22n), pp) : N.le(_, cap)
        N.sub_le(cap, 22n))
      +hit = S.window(t, len, p)
      +f = S.fuel(p)
      found(S.search(f, hit, t, len, p), t, cap, search(f, hit, t, len, p, cap, min_left(p, 65535), in_bounds))

def Contract(+len: U32, -buf: Array<U32>) -> Type:
  &out: E.DirResult() ->
    {Z.headers(B.Bytes{len, buf}) == (B.Bytes{len, buf}, out) : B.Bytes & E.DirResult()} & K.ResultOk(U32.to_nat(len), out)

def snapshot(+len: U32, -buf: Array<U32>, snap: Tree.Snapshot(U32, buf)) -> Contract(len, buf):
  match snap:
    case Tuple{+t, Tuple{e, u}}:
      %e : Contract(len, _)
      (S.headers_model(t, len), S.headers_exact(t, len), diagnostic(U32.is_lt(len, 22), t, len, {==}))

def inspect(+len: U32, buf: Array<U32>) -> Contract(len, buf):
  snapshot(len, buf, Tree.snapshot(U32, buf))
