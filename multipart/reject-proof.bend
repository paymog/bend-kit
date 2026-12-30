import Base
import bend-kit-bytes@0.4.4.0/bytes.bend as B
import ./multipart.bend as Mp
import ./scan-proof.bend as Scan
import ../lemmas/array.bend as Tree

type Hazard is Data:
  HeaderLine{}
  BodyDelimiter{}

def refused(~A: Type, -r: Result<&1, &1, String, A>) -> Type:
  &msg: String -> {r == Fail{msg} : Result<&1, &1, String, A>}

def match_found(r: B.Bytes & Maybe<&2, U32>) -> Type:
  (b, found) = r
  match found:
    case None{}: Empty
    case Some{i}: Unit

def hazard(kind: Hazard, +delim: String, p: Mp.Part) -> Type:
  match kind:
    case HeaderLine{}:
      Mp.Part{n, f, ct, body} = p
      {Mp.enc.ctype.ok(ct) == False{} : Bool}
    case BodyDelimiter{}:
      Mp.Part{n, f, ct, body} = p
      match_found(B.find(body, delim))

def at(index: Nat, +kind: Hazard, +delim: String, ps: List<&1, Mp.Part>) -> Type:
  match index ps:
    case _ Nil{}: Empty
    case 0n Con{p, tail}: hazard(kind, delim, p)
    case 1n+i Con{p, tail}: at(i, kind, delim, tail)

def found(r: B.Bytes & Maybe<&2, U32>, +head: String, -chunks: List<&1, B.Bytes>, h: match_found(r)) ->
    refused(~List<&1, B.Bytes>, Mp.enc.found(r, head, chunks)):
  (b, hit) = r
  match hit:
    case None{}:
      Empty.absurd(refused(~List<&1, B.Bytes>, Mp.enc.found((b, None{}), head, chunks)), h)
    case Some{i}: ("multipart: boundary occurs in a part body", {==})

def body(ok: Bool, r: B.Bytes & Maybe<&2, U32>, +head: String, -chunks: List<&1, B.Bytes>, h: match_found(r)) ->
    refused(~List<&1, B.Bytes>, Mp.enc.body(ok, r, head, chunks)):
  match ok:
    case False{}: ("multipart: Content-Type has CR or LF", {==})
    case True{}: found(r, head, chunks, h)

def delimiter(ok: Bool, +len: U32, -a: Array<U32>, +delim: String, +head: String, -chunks: List<&1, B.Bytes>,
    snap: Tree.Snapshot(U32, a), h: match_found(B.find(B.Bytes{len, a}, delim))) ->
    refused(~List<&1, B.Bytes>, Mp.enc.body(ok, Mp.search(delim, B.Bytes{len, a}), head, chunks)):
  (+t, +eq, u) = snap
  %eq : refused(~List<&1, B.Bytes>, Mp.enc.body(ok, Mp.search(delim, B.Bytes{len, _}), head, chunks))
  %Equal.sym(B.Bytes & Maybe<&2, U32>, Mp.search(delim, B.Bytes{len, Tree.reify(U32, t)}), B.find(B.Bytes{len, Tree.reify(U32, t)}, delim),
      Scan.find(delim, B.Bytes{len, Tree.reify(U32, t)})) : refused(~List<&1, B.Bytes>, Mp.enc.body(ok, _, head, chunks))
  body(ok, B.find(B.Bytes{len, Tree.reify(U32, t)}, delim), head, chunks,
    (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, eq) : match_found(B.find(B.Bytes{len, _}, delim)); h))

def part(kind: Hazard, p: Mp.Part, +boundary: String, +delim: String, acc: Result<&1, &1, String, List<&1, B.Bytes>>, h: hazard(kind, delim, p)) ->
    refused(~List<&1, B.Bytes>, Mp.enc.part(acc, p, boundary, delim)):
  match kind p acc:
    case _ _ Fail{+msg}:
      (msg, {==})
    case HeaderLine{} Mp.Part{n, f, +ct, b} Done{chunks}:
      %Equal.sym(Bool, Mp.enc.ctype.ok(ct), False{}, h) :
        refused(~List<&1, B.Bytes>, Mp.enc.body(_, Mp.search(delim, b), Mp.enc.head(boundary, n, f, ct), chunks))
      ("multipart: Content-Type has CR or LF", {==})
    case BodyDelimiter{} Mp.Part{n, f, +ct, B.Bytes{+len, a}} Done{chunks}:
      delimiter(Mp.enc.ctype.ok(ct), len, a, delim, Mp.enc.head(boundary, n, f, ct), chunks, Tree.snapshot(U32, a), h)

def failed_tail(ps: List<&1, Mp.Part>, +boundary: String, +delim: String, +msg: String) ->
    {Mp.enc.go(ps, boundary, delim, Fail{msg}) == Fail{msg} : Result<&1, &1, String, B.Bytes>}:
  match ps:
    case Nil{}: {==}
    case Con{p, tail}: failed_tail(tail, boundary, delim, msg)

def reject_tail(ps: List<&1, Mp.Part>, +boundary: String, +delim: String, -acc: Result<&1, &1, String, List<&1, B.Bytes>>,
    h: refused(~List<&1, B.Bytes>, acc)) -> refused(~B.Bytes, Mp.enc.go(ps, boundary, delim, acc)):
  (+msg, eq) = h
  %Equal.sym(Result<&1, &1, String, List<&1, B.Bytes>>, acc, Fail{msg}, eq) : refused(~B.Bytes, Mp.enc.go(ps, boundary, delim, _))
  (msg, failed_tail(ps, boundary, delim, msg))

def go(index: Nat, +kind: Hazard, ps: List<&1, Mp.Part>, +boundary: String, +delim: String, acc: Result<&1, &1, String, List<&1, B.Bytes>>,
    h: at(index, kind, delim, ps)) -> refused(~B.Bytes, Mp.enc.go(ps, boundary, delim, acc)):
  match index ps:
    case _ Nil{}: Empty.absurd(refused(~B.Bytes, Mp.enc.go(Nil{}, boundary, delim, acc)), h)
    case 0n Con{p, tail}:
      reject_tail(tail, boundary, delim, Mp.enc.part(acc, p, boundary, delim), part(kind, p, boundary, delim, acc, h))
    case 1n+i Con{p, tail}:
      go(i, kind, tail, boundary, delim, Mp.enc.part(acc, p, boundary, delim), h)

def invalid(ok: Bool, +index: Nat, +kind: Hazard, +boundary: String, ps: List<&1, Mp.Part>, h: at(index, kind, "\r\n--" ++ boundary, ps)) ->
    refused(~B.Bytes, Mp.encode.if(ok, boundary, ps)):
  match ok:
    case False{}: ("multipart: boundary must be 1 to 70 RFC 2046 bchars, not ending in a space", {==})
    case True{}: go(index, kind, ps, boundary, "\r\n--" ++ boundary, Done{Nil{}}, h)

def encode(+index: Nat, +kind: Hazard, +boundary: String, ps: List<&1, Mp.Part>, h: at(index, kind, "\r\n--" ++ boundary, ps)) ->
    refused(~B.Bytes, Mp.encode(boundary, ps)):
  invalid(Mp.boundary.ok(boundary), index, kind, boundary, ps, h)
