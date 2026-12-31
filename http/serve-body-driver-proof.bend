import Base
import ./pure.bend as Http
import ./head-model.bend as Rules
import ./chunk-proof.bend as Chunk
import ./chunk-server-next-proof.bend as Wire
import ./chunk-server-proof.bend as Server
import ./chunk-server-run-proof.bend as Chunks
import ./chunk-size-proof.bend as Size
import ./close-driver-proof.bend as Close
import ./fixed-body-proof.bend as FixedModel
import ./fixed-server-proof.bend as Fixed
import ./head-resume-proof.bend as Head
import ./packed-input-proof.bend as Input
import ./serve-proof.bend as Serve
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Join(+s: String, +xs: Serve.Pieces()) -> String:
  Close.flatten(Con{s, xs})

def wire_one(+s: String) -> {Wire.wire(Con{s, Nil{}}) == Packed.mask(s) : String}:
  Equal.cong(String, String, Packed.mask, s ++ "", s, Chunk.append_nil(s))

def zero_budget(+s: String, +limit: Nat, h: Input.TextBound(s, limit)) -> Size.Budget(String.length(s), 0n, limit):
  %Equal.sym(Nat, Nat.add(String.length(s), 0n), String.length(s), MNat.add_zero(String.length(s))) : MNat.lt(Nat.add(_, 3n), limit)
  h

def one_bound(+s: String, +limit: Nat, h: Input.TextBound(s, limit)) -> Input.TextBound(Join(s, Nil{}), limit):
  %Equal.sym(String, s ++ "", s, Chunk.append_nil(s)) : Input.TextBound(_, limit)
  h

type TreeView<-a: Array<U32>> is Type:
  Seen{tree: Tree.Tree<U32>, eq: {Tree.reify(U32, tree) == a : Array<U32>}}

def node_view(-l: Array<U32>, -r: Array<U32>, lv: TreeView<l>, rv: TreeView<r>) -> TreeView<ANode{l, r}>:
  match lv rv:
    case Seen{+x, +ex} Seen{+y, +ey}:
      Seen{Tree.Node{x, y}, (%ex : {ANode{Tree.reify(U32, x), Tree.reify(U32, y)} == ANode{_, r} : Array<U32>}
        %ey : {ANode{Tree.reify(U32, x), Tree.reify(U32, y)} == ANode{Tree.reify(U32, x), _} : Array<U32>}; {==})}

def tree_view(a: Array<U32>) -> TreeView<a>:
  match a:
    case ALeaf{v}:
      Seen{Tree.Leaf{v}, {==}}
    case ANode{l, r}:
      node_view(l, r, tree_view(l), tree_view(r))

def Fields() -> Data:
  Http.Headers

def req(+method: String, +path: String, +headers: Fields(), +n: U32, +t: Tree.Tree<U32>) -> Http.Req:
  Http.Req{method, path, headers, Head.Buf(n, t)}

def chunk_one(+s: String, +max: Nat, +cap: U32, +v11: Bool, r: Http.Req, +limit: Nat,
    fits: MNat.le(limit, Lemmas.pow2(32n)), bound: Input.TextBound(s, limit)) ->
    {Http.sv.frame.go(Nil{}, max, cap, Http.sv.chunk(max, r, v11, 0, Http.dc.start(), Nil{}, Bytes.from_string(s))) ==
      Server.result(max, Http.dc.feed(Packed.mask(s), Http.dc.start(), "")) : Serve.Answer()}:
  %wire_one(s) :
    {Http.sv.frame.go(Nil{}, max, cap, Http.sv.chunk(max, r, v11, 0, Http.dc.start(), Nil{}, Bytes.from_string(s))) ==
      Server.result(max, Http.dc.feed(_, Http.dc.start(), "")) : Serve.Answer()}
  Chunks.first(s, Nil{}, max, cap, r, v11, limit, fits, zero_budget(Join(s, Nil{}), limit, one_bound(s, limit, bound)))

def chunked(+s: String, +xs: Serve.Pieces(), +max: Nat, +cap: U32, +v11: Bool, +method: String, +path: String, +headers: Fields(), +n: U32,
    +t: Tree.Tree<U32>, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), +bound: Input.TextBound(Join(s, xs), limit)) ->
    {Http.sv.frame.go(xs, max, cap, Http.sv.chunk(max, req(method, path, headers, n, t), v11, 0, Http.dc.start(), Nil{}, Bytes.from_string(s))) ==
      Http.sv.frame.go(Nil{}, max, cap, Http.sv.chunk(max, req(method, path, headers, n, t), v11, 0, Http.dc.start(), Nil{}, Bytes.from_string(Join(s, xs)))) : Serve.Answer()}:
  +all = Join(s, xs)
  -r = req(method, path, headers, n, t)
  -l = Http.sv.frame.go(xs, max, cap, Http.sv.chunk(max, r, v11, 0, Http.dc.start(), Nil{}, Bytes.from_string(s)))
  -right = Http.sv.frame.go(Nil{}, max, cap, Http.sv.chunk(max, r, v11, 0, Http.dc.start(), Nil{}, Bytes.from_string(all)))
  -q = Server.result(max, Http.dc.feed(Packed.mask(all), Http.dc.start(), ""))
  Equal.trans(Serve.Answer(), l, q, right,
    Chunks.first(s, xs, max, cap, req(method, path, headers, n, t), v11, limit, fits, zero_budget(all, limit, bound)),
    Equal.sym(Serve.Answer(), right, q, chunk_one(all, max, cap, v11, req(method, path, headers, n, t), limit, fits, bound)))

def fixed(+s: String, +xs: Serve.Pieces(), +max: Nat, +cap: U32, +v11: Bool, +method: String, +path: String, +headers: Fields(), +n: U32,
    +t: Tree.Tree<U32>, +length: U32, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)), +bound: Input.TextBound(Join(s, xs), limit)) ->
    {Http.sv.frame.go(xs, max, cap, Http.sv.len(req(method, path, headers, n, t), v11, length, Nil{}, Bytes.from_string(s))) ==
      Http.sv.frame.go(Nil{}, max, cap, Http.sv.len(req(method, path, headers, n, t), v11, length, Nil{}, Bytes.from_string(Join(s, xs)))) : Serve.Answer()}:
  +all = Join(s, xs)
  -r = req(method, path, headers, n, t)
  -l = Http.sv.frame.go(xs, max, cap, Http.sv.len(r, v11, length, Nil{}, Bytes.from_string(s)))
  -right = Http.sv.frame.go(Nil{}, max, cap, Http.sv.len(r, v11, length, Nil{}, Bytes.from_string(all)))
  -q = Fixed.result(Some{FixedModel.feed(Packed.mask(all), U32.to_nat(length), "")})
  Equal.trans(Serve.Answer(), l, q, right,
    Fixed.start(s, xs, max, cap, req(method, path, headers, n, t), v11, length, limit, fits, zero_budget(all, limit, bound)),
    Equal.sym(Serve.Answer(), right, q,
      (%wire_one(all) :
        {right == Fixed.result(Some{FixedModel.feed(_, U32.to_nat(length), "")}) : Serve.Answer()};
        Fixed.start(all, Nil{}, max, cap, req(method, path, headers, n, t), v11, length, limit, fits, zero_budget(Join(all, Nil{}), limit, one_bound(all, limit, bound))))))

def checked_len(over: Bool, +s: String, +xs: Serve.Pieces(), +max: Nat, +cap: U32, +v11: Bool, +method: String, +path: String, +h: Fields(),
    +n: U32, +t: Tree.Tree<U32>, +length: U32, +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)), bound: Input.TextBound(Join(s, xs), limit)) ->
    {Http.sv.frame.go(xs, max, cap, Http.sv.cl.k(over, req(method, path, h, n, t), v11, length, Bytes.from_string(s))) ==
      Http.sv.frame.go(Nil{}, max, cap, Http.sv.cl.k(over, req(method, path, h, n, t), v11, length, Bytes.from_string(Join(s, xs)))) : Serve.Answer()}:
  match over:
    case True{}:
      Server.fail(xs, max, cap, 413)
    case False{}:
      fixed(s, xs, max, cap, v11, method, path, h, n, t, length, limit, fits, bound)

def content_length(length: Maybe<&2, U32>, +s: String, +xs: Serve.Pieces(), +max: Nat, +cap: U32, +v11: Bool, +method: String, +path: String,
    +h: Fields(), +n: U32, +t: Tree.Tree<U32>, +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)), bound: Input.TextBound(Join(s, xs), limit)) ->
    {Http.sv.frame.go(xs, max, cap, Http.sv.cl(max, req(method, path, h, n, t), v11, Bytes.from_string(s), length)) ==
      Http.sv.frame.go(Nil{}, max, cap, Http.sv.cl(max, req(method, path, h, n, t), v11, Bytes.from_string(Join(s, xs)), length)) : Serve.Answer()}:
  match length:
    case None{}:
      Server.fail(xs, max, cap, 400)
    case Some{+k}:
      checked_len(Nat.is_lt(max, U32.to_nat(k)), s, xs, max, cap, v11, method, path, h, n, t, k, limit, fits, bound)

def framed(+te: Bool, +s: String, +xs: Serve.Pieces(), +max: Nat, +cap: U32, +v11: Bool, +method: String, +path: String, +h: Fields(),
    +n: U32, +t: Tree.Tree<U32>, +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)), bound: Input.TextBound(Join(s, xs), limit)) ->
    {Http.sv.frame.go(xs, max, cap, Rules.frame(max, req(method, path, h, n, t), v11, Bytes.from_string(s), te)) ==
      Http.sv.frame.go(Nil{}, max, cap, Rules.frame(max, req(method, path, h, n, t), v11, Bytes.from_string(Join(s, xs)), te)) : Serve.Answer()}:
  match te:
    case True{}:
      chunked(s, xs, max, cap, v11, method, path, h, n, t, limit, fits, bound)
    case False{}:
      content_length(Http.parse_u32(Http.header(h, "content-length")), s, xs, max, cap, v11, method, path, h, n, t, limit, fits, bound)

def Parsed(+s: String, +xs: Serve.Pieces(), +max: Nat, +cap: U32, +v11: Bool, -g: Http.Got) -> Type:
  {Http.sv.frame.go(xs, max, cap, Rules.parsed(max, v11, Bytes.from_string(s), g)) ==
    Http.sv.frame.go(Nil{}, max, cap, Rules.parsed(max, v11, Bytes.from_string(Join(s, xs)), g)) : Serve.Answer()}

def head(+s: String, +xs: Serve.Pieces(), +max: Nat, +cap: U32, +v11: Bool, +method: String, +path: String, +h: Fields(),
    +n: U32, +t: Tree.Tree<U32>, +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)), bound: Input.TextBound(Join(s, xs), limit)) ->
    Parsed(s, xs, max, cap, v11, Http.GotHead{req(method, path, h, n, t)}):
  +expect = Rules.expects(v11, h)
  +te = Http.has_header(h, "transfer-encoding")
  -r = req(method, path, h, n, t)
  -l = Rules.frame(max, r, v11, Bytes.from_string(s), te)
  -r0 = Rules.frame(max, r, v11, Bytes.from_string(Join(s, xs)), te)
  %Equal.sym(Serve.Answer(), Http.sv.frame.go(xs, max, cap, Http.sv.cont(expect, l)), Http.sv.frame.go(xs, max, cap, l),
      Serve.cont(xs, max, cap, expect, Rules.frame(max, req(method, path, h, n, t), v11, Bytes.from_string(s), te))) :
    {_ == Http.sv.frame.go(Nil{}, max, cap, Http.sv.cont(expect, r0)) : Serve.Answer()}
  %Equal.sym(Serve.Answer(), Http.sv.frame.go(Nil{}, max, cap, Http.sv.cont(expect, r0)), Http.sv.frame.go(Nil{}, max, cap, r0),
      Serve.cont(Nil{}, max, cap, expect, Rules.frame(max, req(method, path, h, n, t), v11, Bytes.from_string(Join(s, xs)), te))) :
    {Http.sv.frame.go(xs, max, cap, l) == _ : Serve.Answer()}
  framed(te, s, xs, max, cap, v11, method, path, h, n, t, limit, fits, bound)

def head_view(+s: String, +xs: Serve.Pieces(), +max: Nat, +cap: U32, +v11: Bool, +method: String, +path: String, +h: Fields(),
    +n: U32, -buf: Array<U32>, +limit: Nat, fits: MNat.le(limit, Lemmas.pow2(32n)), bound: Input.TextBound(Join(s, xs), limit),
    view: TreeView<buf>) -> Parsed(s, xs, max, cap, v11, Http.GotHead{Http.Req{method, path, h, Bytes.Bytes{n, buf}}}):
  match view:
    case Seen{+t, e}:
      %e : Parsed(s, xs, max, cap, v11, Http.GotHead{Http.Req{method, path, h, Bytes.Bytes{n, _}}})
      head(s, xs, max, cap, v11, method, path, h, n, t, limit, fits, bound)

def packed_text(+s: String, +limit: Nat, bound: Input.TextBound(s, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.to_string(Bytes.from_string(s)) == Packed.mask(s) : String}:
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Input.pack(s), Input.from_pack(s)) : {Bytes.to_string(_) == Packed.mask(s) : String}
  Input.from_octets(s, limit, bound, fits)

def complete_tail(+s: String, +xs: Serve.Pieces(), +body: String, +limit: Nat, +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +bound: Input.TextBound(Join(s, xs), limit)) ->
    {Http.sv.frame.extend(xs, Some{(body, Bytes.to_string(Bytes.from_string(s)))}) ==
      Some{(body, Bytes.to_string(Bytes.from_string(Join(s, xs))))} : Serve.Answer()}:
  +all = Join(s, xs)
  +tail = Close.flatten(xs)
  +a = Bytes.to_string(Bytes.from_string(s))
  %Equal.sym(Serve.Answer(), Http.sv.frame.extend(xs, Some{(body, a)}), Some{(body, a ++ Http.sv.frame.unread(xs))},
      Serve.extend_some(xs, body, a)) : {_ == Some{(body, Bytes.to_string(Bytes.from_string(all)))} : Serve.Answer()}
  %Equal.sym(String, a, Packed.mask(s), packed_text(s, limit, Input.prefix_bound(s, tail, limit, bound), fits)) :
    {Some{(body, _ ++ Http.sv.frame.unread(xs))} == Some{(body, Bytes.to_string(Bytes.from_string(all)))} : Serve.Answer()}
  %Equal.sym(String, Bytes.to_string(Bytes.from_string(all)), Packed.mask(all), packed_text(all, limit, bound, fits)) :
    {Some{(body, Packed.mask(s) ++ Http.sv.frame.unread(xs))} == Some{(body, _)} : Serve.Answer()}
  %Equal.sym(String, Http.sv.frame.unread(xs), Packed.mask(tail), Server.unread(xs)) :
    {Some{(body, Packed.mask(s) ++ _)} == Some{(body, Packed.mask(all))} : Serve.Answer()}
  Equal.cong(String, Serve.Answer(), g => Some{(body, g)}, Packed.mask(s) ++ Packed.mask(tail), Packed.mask(all),
    Equal.sym(String, Packed.mask(all), Packed.mask(s) ++ Packed.mask(tail), Model.mask_append(s, tail)))

def complete_req(+xs: Serve.Pieces(), +max: Nat, +cap: U32, +v11: Bool,
    -r: Http.Req, -a: Bytes.Bytes, -b: Bytes.Bytes, -x: Serve.Answer(), -y: Serve.Answer(),
    left: {Http.sv.frame.req(Http.TurnReq{r, a, v11}) == x : Serve.Answer()},
    right: {Http.sv.frame.req(Http.TurnReq{r, b, v11}) == y : Serve.Answer()},
    tail: {Http.sv.frame.extend(xs, x) == y : Serve.Answer()}) ->
    {Http.sv.frame.go(xs, max, cap, Http.TurnReq{r, a, v11}) ==
      Http.sv.frame.go(Nil{}, max, cap, Http.TurnReq{r, b, v11}) : Serve.Answer()}:
  -p = Http.sv.frame.req(Http.TurnReq{r, a, v11})
  -q = Http.sv.frame.req(Http.TurnReq{r, b, v11})
  -start = Http.sv.frame.go(xs, max, cap, Http.TurnReq{r, a, v11})
  %Equal.sym(Serve.Answer(), start, Http.sv.frame.extend(xs, p), Serve.done(xs, max, cap, r, a, v11)) :
    {_ == q : Serve.Answer()}
  %Equal.sym(Serve.Answer(), p, x, left) : {Http.sv.frame.extend(xs, _) == q : Serve.Answer()}
  %Equal.sym(Serve.Answer(), q, y, right) : {Http.sv.frame.extend(xs, x) == _ : Serve.Answer()}
  tail

def complete(+s: String, +xs: Serve.Pieces(), +max: Nat, +cap: U32, +v11: Bool, r: Http.Req, +limit: Nat,
    fits: MNat.le(limit, Lemmas.pow2(32n)), bound: Input.TextBound(Join(s, xs), limit)) -> Parsed(s, xs, max, cap, v11, Http.GotReq{r}):
  match r:
    case Http.Req{m, p, h, b}:
      +a = Bytes.to_string(Bytes.from_string(s))
      +z = Bytes.to_string(Bytes.from_string(Join(s, xs)))
      +body = Bytes.to_string(b)
      complete_req(xs, max, cap, v11, Http.Req{m, p, h, b}, Bytes.from_string(s), Bytes.from_string(Join(s, xs)),
        Some{(body, a)}, Some{(body, z)}, {==}, {==}, complete_tail(s, xs, body, limit, fits, bound))

def parsed(g: Http.Got, +s: String, +xs: Serve.Pieces(), +max: Nat, +cap: U32, +v11: Bool, +limit: Nat,
    fits: MNat.le(limit, Lemmas.pow2(32n)), bound: Input.TextBound(Join(s, xs), limit)) -> Parsed(s, xs, max, cap, v11, g):
  match g:
    case Http.GotBad{}:
      Server.fail(xs, max, cap, 400)
    case Http.GotMore{}:
      Server.fail(xs, max, cap, 400)
    case Http.GotReq{r}:
      complete(s, xs, max, cap, v11, r, limit, fits, bound)
    case Http.GotHead{Http.Req{m, p, h, Bytes.Bytes{n, a}}}:
      head_view(s, xs, max, cap, v11, m, p, h, n, a, limit, fits, bound, tree_view(a))
