import Base
import bend-kit-bytes@0.4.6.0/bytes.bend as B
import ./multipart.bend as Mp
import ../lemmas/array.bend as Tree
import ../bytes/find-proof.bend as Block

def second(r: Array<U32> & U32, +d: U32, +t: String, +j: U32) ->
    {Mp.scan.second(r, d, t, j) == B.at.go(SCon{Chr{d}, t}, True{}, r, j) : Array<U32> & Bool}:
  (a, v) = r
  {==}

def tail(ok: Bool, a: Array<U32>, +d: U32, +t: String, +j: U32) ->
    {Mp.scan.tail(ok, a, d, t, j) == B.find.tail(ok, a, SCon{Chr{d}, t}, j) : Array<U32> & Bool}:
  match ok:
    case False{}: {==}
    case True{}: second(B.peek(a, j), d, t, j)

def head(r: Array<U32> & U32, +c: U32, +d: U32, +t: String, +j: U32) ->
    {Mp.scan.head(r, c, d, t, j) == B.find.head(r, c, SCon{Chr{d}, t}, j) : Array<U32> & Bool}:
  (a, v) = r
  tail(U32.is_eq(v, c), a, d, t, j)

def advance(+p: Nat, -a: Array<U32>, +c: U32, +d: U32, +t: String, +j: U32,
    snap: Tree.Snapshot(U32, a),
    ih: @r:(Array<U32> & Bool) -> {Mp.scan(p, r, c, d, t, j) == B.find.go(p, r, SCon{Chr{c}, SCon{Chr{d}, t}}, j, True{}) : Array<U32> & Maybe<&2, U32>}) ->
    {Mp.scan(p, Mp.scan.head(B.peek(a, j), c, d, t, (j + 1 : U32)), c, d, t, j) ==
      B.find.go(p, B.find.check(a, SCon{Chr{c}, SCon{Chr{d}, t}}, j), SCon{Chr{c}, SCon{Chr{d}, t}}, j, True{}) : Array<U32> & Maybe<&2, U32>}:
  (+tree, +eq, u) = snap
  +k = (j + 1 : U32)
  +needle : String = SCon{Chr{c}, SCon{Chr{d}, t}}
  -r = B.peek(Tree.reify(U32, tree), j)
  %eq : {Mp.scan(p, Mp.scan.head(B.peek(_, j), c, d, t, k), c, d, t, j) == B.find.go(p, B.find.check(_, needle, j), needle, j, True{}) : Array<U32> & Maybe<&2, U32>}
  %head(B.peek(Tree.reify(U32, tree), j), c, d, t, k) : {Mp.scan(p, Mp.scan.head(r, c, d, t, k), c, d, t, j) == B.find.go(p, _, needle, j, True{}) : Array<U32> & Maybe<&2, U32>}
  ih(Mp.scan.head(B.peek(Tree.reify(U32, tree), j), c, d, t, k))

def scan(+f: Nat, r: Array<U32> & Bool, +c: U32, +d: U32, +t: String, +i: U32) ->
    {Mp.scan(f, r, c, d, t, i) == B.find.go(f, r, SCon{Chr{c}, SCon{Chr{d}, t}}, i, True{}) : Array<U32> & Maybe<&2, U32>}:
  match f r:
    case 0n Tuple{a, hit}: {==}
    case 1n+p Tuple{a, True{}}: {==}
    case 1n+p Tuple{a, False{}}:
      +j = (i + 1 : U32)
      advance(p, a, c, d, t, j, Tree.snapshot(U32, a), r => scan(p, r, c, d, t, j))

def start(none: Bool, +len: U32, a: Array<U32>, +c: U32, +d: U32, +t: String, +f: U32) ->
    {Mp.search.at(none, len, a, c, d, t, f) == B.find.at(none, len, a, SCon{Chr{c}, SCon{Chr{d}, t}}, 0, f, True{}) : B.Bytes & Maybe<&2, U32>}:
  match none:
    case True{}: {==}
    case False{}:
      +needle : String = SCon{Chr{c}, SCon{Chr{d}, t}}
      -r = B.at(a, needle, 0)
      Equal.cong(Array<U32> & Maybe<&2, U32>, B.Bytes & Maybe<&2, U32>, x => B.find.fin(len, x),
        Mp.scan(U32.to_nat(f), r, c, d, t, 0), B.find.go(U32.to_nat(f), r, needle, 0, True{}), scan(U32.to_nat(f), B.at(a, needle, 0), c, d, t, 0))

def find_at(+c: U32, +d: U32, +t: String, +len: U32, -a: Array<U32>, snap: Tree.Snapshot(U32, a)) ->
    {Mp.search(SCon{Chr{c}, SCon{Chr{d}, t}}, B.Bytes{len, a}) == B.find(B.Bytes{len, a}, SCon{Chr{c}, SCon{Chr{d}, t}}) : B.Bytes & Maybe<&2, U32>}:
  (+tree, +eq, u) = snap
  +needle : String = SCon{Chr{c}, SCon{Chr{d}, t}}
  +m = B.count(needle, 0)
  %eq : {Mp.search(needle, B.Bytes{len, _}) == B.find(B.Bytes{len, _}, needle) : B.Bytes & Maybe<&2, U32>}
  %Block.from_zero(len, tree, needle) : {Mp.search(needle, B.Bytes{len, Tree.reify(U32, tree)}) == _ : B.Bytes & Maybe<&2, U32>}
  start(Bool.or(U32.is_lt(len, m), U32.is_lt((len - m : U32), 0)), len, Tree.reify(U32, tree), c, d, t, (len - m - 0 : U32))

def find(+needle: String, b: B.Bytes) ->
    {Mp.search(needle, b) == B.find(b, needle) : B.Bytes & Maybe<&2, U32>}:
  match needle b:
    case SNil{} _: {==}
    case SCon{c, SNil{}} _: {==}
    case SCon{Chr{+c}, SCon{Chr{+d}, +t}} B.Bytes{+len, a}:
      find_at(c, d, t, len, a, Tree.snapshot(U32, a))
