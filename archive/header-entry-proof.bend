import Base
import ./archive.bend as Z
import ./header-array-proof.bend as A
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as B

def Headers() -> Data:
  List<&2, Z.Header>

def Step() -> Type:
  Result<&1, &1, U32 & String, U32 & Headers()>

def DirResult() -> Type:
  Result<&1, &1, U32 & String, Headers()>

def at(+t: Tree.Tree<U32>, +p: U32, +n: U32) -> List<&2, U32>:
  A.take(U32.to_nat(n), t, U32.sub(U32.add(p, n), 1), Nil{})

def bad(s: String) -> Step():
  Fail{(22, s)}

def push(ok: Bool, hd: Z.Header, next: U32, acc: Headers()) -> Step():
  match ok:
    case True{}: Done{(next, Con{hd, acc})}
    case False{}: bad("local header name differs from the central directory")

def lh_name(err: Maybe<&2, String>, +t: Tree.Tree<U32>, +lname: U32, +hd: Z.Header, +next: U32, acc: Headers()) -> Step():
  match err:
    case Some{m}: bad(m)
    case None{}:
      Z.Header{name, nlen, method, crc, packed, size, data} = hd
      push(A.same(U32.to_nat(nlen), True{}, t, name, lname), hd, next, acc)

def push_exact(ok: Bool, +t: Tree.Tree<U32>, +hd: Z.Header, +next: U32, +acc: Headers()) ->
    {Z.lh.same((A.array(t), ok), hd, next, acc) == (A.array(t), push(ok, hd, next, acc)) : Array<U32> & Step()}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def lh_name_exact(err: Maybe<&2, String>, +t: Tree.Tree<U32>, +lname: U32, +hd: Z.Header, +next: U32, +acc: Headers()) ->
    {Z.lh.name(err, A.array(t), lname, hd, next, acc) == (A.array(t), lh_name(err, t, lname, hd, next, acc)) : Array<U32> & Step()}:
  match err hd:
    case Some{m} _: {==}
    case None{} Z.Header{+name, +nlen, +method, +crc, +packed, +size, +data}:
      +h : Z.Header = Z.Header{name, nlen, method, crc, packed, size, data}
      +n = U32.to_nat(nlen)
      +ok = A.same(n, True{}, t, name, lname)
      %Equal.sym(Array<U32> & Bool, Z.same.go(n, (A.array(t), True{}), name, lname), (A.array(t), ok), A.same_exact(n, True{}, t, name, lname)) :
        {Z.lh.same(_, h, next, acc) == (A.array(t), push(ok, h, next, acc)) : Array<U32> & Step()}
      push_exact(ok, t, h, next, acc)

def local_name(+h: List<&2, U32>) -> U32:
  U32.add(Z.u32(h, 42), 30)

def local_extra(+l: List<&2, U32>) -> U32:
  U32.add(Z.u16(l, 26), Z.u16(l, 28))

def local_guard(+l: List<&2, U32>, +h: List<&2, U32>, +off: U32) -> Maybe<&2, String>:
  Z.lh.err(l, Z.u16(h, 10), Z.u16(h, 28), Z.u32(h, 20), off, local_name(h), local_extra(l))

def record(+l: List<&2, U32>, +h: List<&2, U32>, +p: U32) -> Z.Header:
  Z.Header{U32.add(p, 46), Z.u16(h, 28), Z.u16(h, 10), Z.u32(h, 16), Z.u32(h, 20), Z.u32(h, 24), U32.add(local_name(h), local_extra(l))}

def lh_head(+t: Tree.Tree<U32>, +l: List<&2, U32>, +h: List<&2, U32>, +p: U32, +next: U32, +off: U32, acc: Headers()) -> Step():
  lh_name(local_guard(l, h, off), t, local_name(h), record(l, h, p), next, acc)

def lh_head_exact(+t: Tree.Tree<U32>, +l: List<&2, U32>, +h: List<&2, U32>, +p: U32, +next: U32, +off: U32, +acc: Headers()) ->
    {Z.lh.head((A.array(t), l), h, p, next, off, acc) == (A.array(t), lh_head(t, l, h, p, next, off, acc)) : Array<U32> & Step()}:
  lh_name_exact(local_guard(l, h, off), t, local_name(h), record(l, h, p), next, acc)

def lh_at(ok: Bool, +t: Tree.Tree<U32>, +h: List<&2, U32>, +p: U32, +next: U32, +off: U32, acc: Headers()) -> Step():
  match ok:
    case False{}: bad("local header is out of bounds")
    case True{}: lh_head(t, at(t, Z.u32(h, 42), 30), h, p, next, off, acc)

def lh_at_exact(ok: Bool, +t: Tree.Tree<U32>, +h: List<&2, U32>, +p: U32, +next: U32, +off: U32, +acc: Headers()) ->
    {Z.lh.at(ok, A.array(t), h, p, next, off, acc) == (A.array(t), lh_at(ok, t, h, p, next, off, acc)) : Array<U32> & Step()}:
  match ok:
    case False{}: {==}
    case True{}:
      +j = Z.u32(h, 42)
      +l = at(t, j, 30)
      %Equal.sym(Array<U32> & List<&2, U32>, Z.grab(A.array(t), j, 30), (A.array(t), l), A.grab_exact(t, j, 30)) :
        {Z.lh.head(_, h, p, next, off, acc) == (A.array(t), lh_head(t, l, h, p, next, off, acc)) : Array<U32> & Step()}
      lh_head_exact(t, l, h, p, next, off, acc)

def next_entry(+h: List<&2, U32>, +p: U32) -> U32:
  (p + 46 + Z.u16(h, 28) + Z.u16(h, 30) + Z.u16(h, 32) : U32)

def cd_guarded(err: Maybe<&2, String>, +t: Tree.Tree<U32>, +h: List<&2, U32>, +p: U32, +off: U32, acc: Headers()) -> Step():
  match err:
    case Some{m}: bad(m)
    case None{}: lh_at(B.fits(off, Z.u32(h, 42), 30), t, h, p, next_entry(h, p), off, acc)

def cd_guarded_exact(err: Maybe<&2, String>, +t: Tree.Tree<U32>, +h: List<&2, U32>, +p: U32, +off: U32, +acc: Headers()) ->
    {Z.cd.head.of(err, A.array(t), h, p, off, acc) == (A.array(t), cd_guarded(err, t, h, p, off, acc)) : Array<U32> & Step()}:
  match err:
    case Some{m}: {==}
    case None{}: lh_at_exact(B.fits(off, Z.u32(h, 42), 30), t, h, p, next_entry(h, p), off, acc)

def cd_entry(ok: Bool, +t: Tree.Tree<U32>, +p: U32, +end: U32, +off: U32, acc: Headers()) -> Step():
  match ok:
    case False{}: bad("central directory is truncated")
    case True{}:
      +h = at(t, p, 46)
      cd_guarded(Z.cd.err(h, p, end), t, h, p, off, acc)

def cd_entry_exact(ok: Bool, +t: Tree.Tree<U32>, +p: U32, +end: U32, +off: U32, +acc: Headers()) ->
    {Z.cd.entry(ok, A.array(t), p, end, off, acc) == (A.array(t), cd_entry(ok, t, p, end, off, acc)) : Array<U32> & Step()}:
  match ok:
    case False{}: {==}
    case True{}:
      +h = at(t, p, 46)
      %Equal.sym(Array<U32> & List<&2, U32>, Z.grab(A.array(t), p, 46), (A.array(t), h), A.grab_exact(t, p, 46)) :
        {Z.cd.head(_, p, end, off, acc) == (A.array(t), cd_guarded(Z.cd.err(h, p, end), t, h, p, off, acc)) : Array<U32> & Step()}
      cd_guarded_exact(Z.cd.err(h, p, end), t, h, p, off, acc)

def directory(k: Nat, r: Step(), +t: Tree.Tree<U32>, +end: U32, +off: U32) -> DirResult():
  match k:
    case 0n: Z.cd.fin(r, end)
    case 1n+q:
      match r:
        case Fail{e}: Fail{e}
        case Done{(+p, acc)}: directory(q, cd_entry(B.fits(end, p, 46), t, p, end, off, acc), t, end, off)

def directory_exact(k: Nat, +t: Tree.Tree<U32>, +end: U32, +off: U32, input: Step()) ->
    {Z.cd.go(k, (A.array(t), input), end, off) == (A.array(t), directory(k, input, t, end, off)) : Array<U32> & DirResult()}:
  match k:
    case 0n: {==}
    case 1n+ +q:
      match input:
        case Fail{e}: {==}
        case Done{(+p, +acc)}:
          -step = cd_entry(B.fits(end, p, 46), t, p, end, off, acc)
          %Equal.sym(Array<U32> & Step(), Z.cd.entry(B.fits(end, p, 46), A.array(t), p, end, off, acc), (A.array(t), step), cd_entry_exact(B.fits(end, p, 46), t, p, end, off, acc)) :
            {Z.cd.go(q, _, end, off) == (A.array(t), directory(q, step, t, end, off)) : Array<U32> & DirResult()}
          directory_exact(q, t, end, off, cd_entry(B.fits(end, p, 46), t, p, end, off, acc))
