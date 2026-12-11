import Base
import ./archive.bend as Z
import ./header-array-proof.bend as A
import ./header-entry-proof.bend as E
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as B

def window(+t: Tree.Tree<U32>, +len: U32, +p: U32) -> Bool:
  +x = E.at(t, p, 22)
  Bool.and(U32.is_eq(Z.u32(x, 0), 101010256), U32.is_eq(Z.u16(x, 20), (len - p - 22 : U32)))

def window_exact(+t: Tree.Tree<U32>, +len: U32, +p: U32) ->
    {Z.eocd.win(A.array(t), len, p) == (A.array(t), window(t, len, p)) : Array<U32> & Bool}:
  %Equal.sym(Array<U32> & List<&2, U32>, Z.grab(A.array(t), p, 22), (A.array(t), E.at(t, p, 22)), A.grab_exact(t, p, 22)) :
    {Z.eocd.of(_, len, p) == (A.array(t), window(t, len, p)) : Array<U32> & Bool}
  {==}

def search(f: Nat, hit: Bool, +t: Tree.Tree<U32>, +len: U32, +p: U32) -> Maybe<&2, U32>:
  match f:
    case 0n: Bool.pick(Maybe<&2, U32>, hit, Some{p}, None{})
    case 1n+q:
      match hit:
        case True{}: Some{p}
        case False{}:
          +j = U32.sub(p, 1)
          search(q, window(t, len, j), t, len, j)

def search_exact(f: Nat, +hit: Bool, +t: Tree.Tree<U32>, +len: U32, +p: U32) ->
    {Z.eocd.go(f, (A.array(t), hit), len, p) == (A.array(t), search(f, hit, t, len, p)) : Array<U32> & Maybe<&2, U32>}:
  match f:
    case 0n: {==}
    case 1n+ +q:
      match hit:
        case True{}: {==}
        case False{}:
          +j = U32.sub(p, 1)
          +w = window(t, len, j)
          %Equal.sym(Array<U32> & Bool, Z.eocd.win(A.array(t), len, j), (A.array(t), w), window_exact(t, len, j)) :
            {Z.eocd.go(q, _, len, j) == (A.array(t), search(q, w, t, len, j)) : Array<U32> & Maybe<&2, U32>}
          search_exact(q, w, t, len, j)

def checked(err: Maybe<&2, String>, +t: Tree.Tree<U32>, +x: List<&2, U32>) -> E.DirResult():
  match err:
    case Some{m}: Fail{(22, m)}
    case None{}:
      +off = Z.u32(x, 16)
      E.directory(U32.to_nat(Z.u16(x, 10)), Done{(off, Nil{})}, t, U32.add(off, Z.u32(x, 12)), off)

def checked_exact(err: Maybe<&2, String>, +t: Tree.Tree<U32>, +x: List<&2, U32>) ->
    {Z.eocd.checked(err, A.array(t), x) == (A.array(t), checked(err, t, x)) : Array<U32> & E.DirResult()}:
  match err:
    case Some{m}: {==}
    case None{}:
      +off = Z.u32(x, 16)
      E.directory_exact(U32.to_nat(Z.u16(x, 10)), t, U32.add(off, Z.u32(x, 12)), off, Done{(off, Nil{})})

def found(pos: Maybe<&2, U32>, +t: Tree.Tree<U32>) -> E.DirResult():
  match pos:
    case None{}: Fail{(22, "no end of central directory record")}
    case Some{+e}:
      +x = E.at(t, e, 22)
      checked(Z.eocd.err(x, e), t, x)

def found_exact(pos: Maybe<&2, U32>, +t: Tree.Tree<U32>) ->
    {Z.eocd.found((A.array(t), pos)) == (A.array(t), found(pos, t)) : Array<U32> & E.DirResult()}:
  match pos:
    case None{}: {==}
    case Some{+e}:
      +x = E.at(t, e, 22)
      %Equal.sym(Array<U32> & List<&2, U32>, Z.grab(A.array(t), e, 22), (A.array(t), x), A.grab_exact(t, e, 22)) :
        {Z.eocd.parse(_, e) == (A.array(t), checked(Z.eocd.err(x, e), t, x)) : Array<U32> & E.DirResult()}
      checked_exact(Z.eocd.err(x, e), t, x)

def fuel(+p: U32) -> Nat:
  U32.to_nat(U32.min(p, 65535))

def headers_at(short: Bool, +t: Tree.Tree<U32>, +len: U32) -> E.DirResult():
  match short:
    case True{}: Fail{(22, "input is shorter than an end of central directory record")}
    case False{}:
      +p = U32.sub(len, 22)
      found(search(fuel(p), window(t, len, p), t, len, p), t)

def headers_at_exact(short: Bool, +t: Tree.Tree<U32>, +len: U32) ->
    {Z.headers.at(short, A.array(t), len) == (A.array(t), headers_at(short, t, len)) : Array<U32> & E.DirResult()}:
  match short:
    case True{}: {==}
    case False{}:
      +p = U32.sub(len, 22)
      +w = window(t, len, p)
      +f = fuel(p)
      +m = search(f, w, t, len, p)
      %Equal.sym(Array<U32> & Bool, Z.eocd.win(A.array(t), len, p), (A.array(t), w), window_exact(t, len, p)) :
        {Z.eocd.found(Z.eocd.go(f, _, len, p)) == (A.array(t), found(m, t)) : Array<U32> & E.DirResult()}
      %Equal.sym(Array<U32> & Maybe<&2, U32>, Z.eocd.go(f, (A.array(t), w), len, p), (A.array(t), m), search_exact(f, w, t, len, p)) :
        {Z.eocd.found(_) == (A.array(t), found(m, t)) : Array<U32> & E.DirResult()}
      found_exact(m, t)

def headers_model(+t: Tree.Tree<U32>, +len: U32) -> E.DirResult():
  headers_at(U32.is_lt(len, 22), t, len)

def headers_exact(+t: Tree.Tree<U32>, +len: U32) ->
    {Z.headers(B.Bytes{len, A.array(t)}) == (B.Bytes{len, A.array(t)}, headers_model(t, len)) : B.Bytes & E.DirResult()}:
  %Equal.sym(Array<U32> & E.DirResult(), Z.headers.at(U32.is_lt(len, 22), A.array(t), len), (A.array(t), headers_model(t, len)), headers_at_exact(U32.is_lt(len, 22), t, len)) :
    {Z.headers.fin(len, _) == (B.Bytes{len, A.array(t)}, headers_model(t, len)) : B.Bytes & E.DirResult()}
  {==}
