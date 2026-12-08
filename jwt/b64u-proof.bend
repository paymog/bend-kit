import Base
import ./pure.bend as Jwt
import ./LAWS.bend as Laws
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/string.bend as MStr

def none_only(m: Maybe<&1, Bytes.Bytes>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{x}:
      Empty

def none_some(-b: Bytes.Bytes, e: {None{} == Some{b} : Maybe<&1, Bytes.Bytes>}) -> Empty:
  %e : none_only(_)
  Unit{}

# ---- Array.clone copies the tree. The proof hands the array back, since it consumes it.

def CloneOf(-a: Array<U32>, -r: Array<U32>) -> Type:
  {r == a : Array<U32>} & {Array.clone(U32, a) == (a, a) : Array<U32> & Array<U32>}

def node.eq(-xs: Array<U32>, -ys: Array<U32>, -rx: Array<U32>, -ry: Array<U32>, ex: {rx == xs : Array<U32>}, ey: {ry == ys : Array<U32>}) ->
    {ANode{rx, ry} == ANode{xs, ys} : Array<U32>}:
  %Equal.sym(Array<U32>, rx, xs, ex) : {ANode{_, ry} == ANode{xs, ys} : Array<U32>}
  %Equal.sym(Array<U32>, ry, ys, ey) : {ANode{xs, _} == ANode{xs, ys} : Array<U32>}
  {==}

def node.clone(-xs: Array<U32>, -ys: Array<U32>,
    cx: {Array.clone(U32, xs) == (xs, xs) : Array<U32> & Array<U32>}, cy: {Array.clone(U32, ys) == (ys, ys) : Array<U32> & Array<U32>}) ->
    {Array.clone.node(U32, Array.clone(U32, xs), Array.clone(U32, ys)) == (ANode{xs, ys}, ANode{xs, ys}) : Array<U32> & Array<U32>}:
  %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, xs), (xs, xs), cx) :
    {Array.clone.node(U32, _, Array.clone(U32, ys)) == (ANode{xs, ys}, ANode{xs, ys}) : Array<U32> & Array<U32>}
  %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, ys), (ys, ys), cy) :
    {Array.clone.node(U32, (xs, xs), _) == (ANode{xs, ys}, ANode{xs, ys}) : Array<U32> & Array<U32>}
  {==}

def node.back.y(-xs: Array<U32>, -ys: Array<U32>, rx: Array<U32>, ex: {rx == xs : Array<U32>},
    cx: {Array.clone(U32, xs) == (xs, xs) : Array<U32> & Array<U32>}, py: &r: Array<U32> -> CloneOf(ys, r)) ->
    &r: Array<U32> -> CloneOf(ANode{xs, ys}, r):
  (ry, qy) = py
  (ey, cy) = qy
  (ANode{rx, ry}, (node.eq(xs, ys, rx, ry, ex, ey), node.clone(xs, ys, cx, cy)))

def node.back(-xs: Array<U32>, -ys: Array<U32>, px: &r: Array<U32> -> CloneOf(xs, r), py: &r: Array<U32> -> CloneOf(ys, r)) ->
    &r: Array<U32> -> CloneOf(ANode{xs, ys}, r):
  (rx, qx) = px
  (ex, cx) = qx
  node.back.y(xs, ys, rx, ex, cx, py)

def clone.back(a: Array<U32>) -> &r: Array<U32> -> CloneOf(a, r):
  match a:
    case ALeaf{+x}:
      (ALeaf{x}, ({==}, {==}))
    case ANode{xs, ys}:
      node.back(xs, ys, clone.back(xs), clone.back(ys))

# ---- a decoded buffer re-encodes to the text it came from

def sel(q: Bool, +s: String, +u: String, -c: Bytes.Bytes, -b: Bytes.Bytes, eu: {Jwt.b64u(c) == u : String}, eq: {String.eq(u, s) == q : Bool},
    h: {Bool.pick(Maybe<&1, Bytes.Bytes>, q, Some{c}, None{}) == Some{b} : Maybe<&1, Bytes.Bytes>}) -> {Jwt.b64u(b) == s : String}:
  match q:
    case False{}:
      Empty.absurd({Jwt.b64u(b) == s : String}, none_some(b, h))
    case True{}:
      %Equal.cong(Maybe<&1, Bytes.Bytes>, Bytes.Bytes, m => Maybe.default(&1, Bytes.Bytes, m, c), Some{c}, Some{b}, h) :
        {Jwt.b64u(_) == s : String}
      Equal.trans(String, Jwt.b64u(c), u, s, eu, MStr.eq_of_eq_true(u, s, eq))

def sel.at(+s: String, +u: String, -c: Bytes.Bytes, -b: Bytes.Bytes, +eu: {Jwt.b64u(c) == u : String},
    h: {Bool.pick(Maybe<&1, Bytes.Bytes>, String.eq(Jwt.b64u(c), s), Some{c}, None{}) == Some{b} : Maybe<&1, Bytes.Bytes>}) ->
    {Jwt.b64u(b) == s : String}:
  sel(String.eq(u, s), s, u, c, b, eu, {==},
    Equal.trans(Maybe<&1, Bytes.Bytes>, Bool.pick(Maybe<&1, Bytes.Bytes>, String.eq(u, s), Some{c}, None{}),
      Bool.pick(Maybe<&1, Bytes.Bytes>, String.eq(Jwt.b64u(c), s), Some{c}, None{}), Some{b},
      Equal.cong(String, Maybe<&1, Bytes.Bytes>, x => Bool.pick(Maybe<&1, Bytes.Bytes>, String.eq(x, s), Some{c}, None{}),
        u, Jwt.b64u(c), Equal.sym(String, Jwt.b64u(c), u, eu)),
      h))

def canon.back(+s: String, +len: U32, -a: Array<U32>, -b: Bytes.Bytes,
    h: {Jwt.unb64u.same(s, Bytes.clone.of(len, Array.clone(U32, a))) == Some{b} : Maybe<&1, Bytes.Bytes>},
    p: &r: Array<U32> -> CloneOf(a, r)) -> {Jwt.b64u(b) == s : String}:
  (r, q) = p
  (er, ec) = q
  sel.at(s, Jwt.b64u(Bytes.Bytes{len, r}), Bytes.Bytes{len, a}, b,
    Equal.cong(Array<U32>, String, x => Jwt.b64u(Bytes.Bytes{len, x}), a, r, Equal.sym(Array<U32>, r, a, er)),
    Equal.trans(Maybe<&1, Bytes.Bytes>, Jwt.unb64u.same(s, Bytes.clone.of(len, (a, a))),
      Jwt.unb64u.same(s, Bytes.clone.of(len, Array.clone(U32, a))), Some{b},
      Equal.cong(Array<U32> & Array<U32>, Maybe<&1, Bytes.Bytes>, y => Jwt.unb64u.same(s, Bytes.clone.of(len, y)),
        (a, a), Array.clone(U32, a), Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, a), (a, a), ec)),
      h))

def canon(+s: String, m: Maybe<&1, Bytes.Bytes>, -b: Bytes.Bytes, h: {Jwt.unb64u.canon(s, m) == Some{b} : Maybe<&1, Bytes.Bytes>}) ->
    {Jwt.b64u(b) == s : String}:
  match m:
    case None{}:
      Empty.absurd({Jwt.b64u(b) == s : String}, none_some(b, h))
    case Some{Bytes.Bytes{+len, a}}:
      canon.back(s, len, a, b, h, clone.back(a))

def Laws.b64u_canonical(s, b, h):
  canon(s, Bytes.from_base64(Jwt.unb64u.go(s)), b, h)
