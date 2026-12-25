import Base
import ./pure.bend as Jwt
import ./LAWS.bend as Laws
import ../bytes/bytes.bend as L
import ../bytes/hub-proof.bend as Hub
import ../bytes/put-proof.bend as Put
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/string.bend as MStr
import bend-mathlib@0.8.0.0/bool.bend as MBool
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/u32.bend as MU32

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

# ---- the direct comparison equals String.eq on the url text

def Same(+u: String, +s: String) -> Data:
  {Jwt.unb64u.eq.go(u, (s, True{})) == String.eq(Jwt.b64u.go(u), s) : Bool}

def same.stop(+u: String, +s: String) -> {Jwt.unb64u.eq.go(u, (s, False{})) == False{} : Bool}:
  match u:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      {==}

def order.lt(+a: String, +b: String) -> {String.order.go(a, b, LT{}) == LT{} : Cmp}:
  match a b:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{y, t}:
      {==}
    case SCon{x, s} SNil{}:
      {==}
    case SCon{Chr{x}, s} SCon{Chr{y}, t}:
      {==}

def order.gt(+a: String, +b: String) -> {String.order.go(a, b, GT{}) == GT{} : Cmp}:
  match a b:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{y, t}:
      {==}
    case SCon{x, s} SNil{}:
      {==}
    case SCon{Chr{x}, s} SCon{Chr{y}, t}:
      {==}

def same.next(k: Cmp, +t: String, +r: String, ih: @z: String -> Same(t, z)) ->
    {Jwt.unb64u.eq.go(t, (r, Cmp.is_eq(k))) == Cmp.is_eq(String.order.go(Jwt.b64u.go(t), r, k)) : Bool}:
  match k:
    case LT{}:
      %Equal.sym(Cmp, String.order.go(Jwt.b64u.go(t), r, LT{}), LT{}, order.lt(Jwt.b64u.go(t), r)) :
        {Jwt.unb64u.eq.go(t, (r, False{})) == Cmp.is_eq(_) : Bool}
      same.stop(t, r)
    case EQ{}:
      ih(r)
    case GT{}:
      %Equal.sym(Cmp, String.order.go(Jwt.b64u.go(t), r, GT{}), GT{}, order.gt(Jwt.b64u.go(t), r)) :
        {Jwt.unb64u.eq.go(t, (r, False{})) == Cmp.is_eq(_) : Bool}
      same.stop(t, r)

def same.char(pad: Bool, +c: U32, +t: String, +s: String, ih: @z: String -> Same(t, z)) ->
    {Jwt.unb64u.eq.go(t, Jwt.unb64u.eq.ch(pad, c, s)) == String.eq(Jwt.b64u.ch(pad, c, Jwt.b64u.go(t)), s) : Bool}:
  match pad:
    case True{}:
      ih(s)
    case False{}:
      match s:
        case SNil{}:
          same.stop(t, SNil{})
        case SCon{Chr{+d}, +r}:
          same.next(U32.cmp(Jwt.b64u.code(c), d), t, r, ih)

def same.eq(+u: String, +s: String) -> Same(u, s):
  match u:
    case SNil{}:
      match s:
        case SNil{}:
          {==}
        case SCon{d, r}:
          {==}
    case SCon{Chr{+c}, +t}:
      same.char(U32.is_eq(c, 61), c, t, s, z => same.eq(t, z))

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

def sel.at(+s: String, +w: String, -c: Bytes.Bytes, -b: Bytes.Bytes, +ew: {Bytes.to_base64(c) == w : String},
    h: {Bool.pick(Maybe<&1, Bytes.Bytes>, Jwt.unb64u.eq.go(Bytes.to_base64(c), (s, True{})), Some{c}, None{}) == Some{b} : Maybe<&1, Bytes.Bytes>}) ->
    {Jwt.b64u(b) == s : String}:
  sel(String.eq(Jwt.b64u.go(w), s), s, Jwt.b64u.go(w), c, b, Equal.cong(String, String, Jwt.b64u.go, Bytes.to_base64(c), w, ew), {==},
    Equal.trans(Maybe<&1, Bytes.Bytes>, Bool.pick(Maybe<&1, Bytes.Bytes>, String.eq(Jwt.b64u.go(w), s), Some{c}, None{}),
      Bool.pick(Maybe<&1, Bytes.Bytes>, Jwt.unb64u.eq.go(Bytes.to_base64(c), (s, True{})), Some{c}, None{}), Some{b},
      Equal.cong(Bool, Maybe<&1, Bytes.Bytes>, x => Bool.pick(Maybe<&1, Bytes.Bytes>, x, Some{c}, None{}), String.eq(Jwt.b64u.go(w), s), Jwt.unb64u.eq.go(Bytes.to_base64(c), (s, True{})),
        Equal.trans(Bool, String.eq(Jwt.b64u.go(w), s), Jwt.unb64u.eq.go(w, (s, True{})), Jwt.unb64u.eq.go(Bytes.to_base64(c), (s, True{})),
          Equal.sym(Bool, Jwt.unb64u.eq.go(w, (s, True{})), String.eq(Jwt.b64u.go(w), s), same.eq(w, s)),
          Equal.cong(String, Bool, x => Jwt.unb64u.eq.go(x, (s, True{})), w, Bytes.to_base64(c), Equal.sym(String, Bytes.to_base64(c), w, ew)))),
      h))

def canon.back(+s: String, +len: U32, -a: Array<U32>, -b: Bytes.Bytes,
    h: {Jwt.unb64u.same(s, Bytes.clone.of(len, Array.clone(U32, a))) == Some{b} : Maybe<&1, Bytes.Bytes>},
    p: &r: Array<U32> -> CloneOf(a, r)) -> {Jwt.b64u(b) == s : String}:
  (r, q) = p
  (er, ec) = q
  sel.at(s, Bytes.to_base64(Bytes.Bytes{len, r}), Bytes.Bytes{len, a}, b,
    Equal.cong(Array<U32>, String, x => Bytes.to_base64(Bytes.Bytes{len, x}), a, r, Equal.sym(Array<U32>, r, a, er)),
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

# ---- unb64u.go undoes b64u.go on every text the base64 encoder makes

def u32_equal(+a: U32, +b: U32, e: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  MU32.u32_to_nat_inj(a, b, MNat.eq_of_is_eq(U32.to_nat(a), U32.to_nat(b),
    (%MU32.u32_is_eq_to_nat(a, b) : {_ == True{} : Bool}
     e)))

# An encoder char is never '=', and unb64u.c maps its url form back to it.
def back(+c: U32) -> Bool:
  Bool.and(Bool.not(U32.is_eq(c, 61)), U32.is_eq(Jwt.unb64u.c(Jwt.b64u.code(c)), c))

def back.sextet(i: Nat) -> Bool:
  back(Bytes.b64.char(U32.from_nat(i)))

def back.of(+v: U32) -> {back(Bytes.b64.char(U32.and(v, 63))) == True{} : Bool}:
  +i = U32.and(v, 63)
  %Lemmas.u32_from_to_nat(i) : {back(Bytes.b64.char(_)) == True{} : Bool}
  Hub.table.at(~back.sextet, 64n, U32.to_nat(i), 0n, Hub.sextet.lt(v), {==})

def keep(+c: U32, +rest: String, h: {back(c) == True{} : Bool}) ->
    {SCon{Chr{Jwt.b64u.code(c)}, Jwt.b64u.go(rest)} == Jwt.b64u.go(SCon{Chr{c}, rest}) : String}:
  +inv = U32.is_eq(Jwt.unb64u.c(Jwt.b64u.code(c)), c)
  %Equal.sym(Bool, U32.is_eq(c, 61), False{}, MBool.eq_false_of_not_eq_true(U32.is_eq(c, 61), MBool.eq_true_of_and_left(Bool.not(U32.is_eq(c, 61)), inv, h))) :
    {SCon{Chr{Jwt.b64u.code(c)}, Jwt.b64u.go(rest)} == Jwt.b64u.ch(_, c, Jwt.b64u.go(rest)) : String}
  {==}

def inv(+c: U32, h: {back(c) == True{} : Bool}) -> {c == Jwt.unb64u.c(Jwt.b64u.code(c)) : U32}:
  +u = Jwt.unb64u.c(Jwt.b64u.code(c))
  Equal.sym(U32, u, c, u32_equal(u, c, MBool.eq_true_of_and_right(Bool.not(U32.is_eq(c, 61)), U32.is_eq(u, c), h)))

def Back(+s: String) -> Data:
  {s == Jwt.unb64u.go(Jwt.b64u.go(s)) : String}

def quad(+a: U32, +b: U32, +c: U32, +d: U32, +acc: String,
    +ha: {back(a) == True{} : Bool}, +hb: {back(b) == True{} : Bool}, +hc: {back(c) == True{} : Bool}, +hd: {back(d) == True{} : Bool},
    h: Back(acc)) -> Back(SCon{Chr{a}, SCon{Chr{b}, SCon{Chr{c}, SCon{Chr{d}, acc}}}}):
  +s : String = SCon{Chr{a}, SCon{Chr{b}, SCon{Chr{c}, SCon{Chr{d}, acc}}}}
  +ua = Jwt.b64u.code(a)
  +ub = Jwt.b64u.code(b)
  +uc = Jwt.b64u.code(c)
  +ud = Jwt.b64u.code(d)
  %keep(a, SCon{Chr{b}, SCon{Chr{c}, SCon{Chr{d}, acc}}}, ha) : {s == Jwt.unb64u.go(_) : String}
  %keep(b, SCon{Chr{c}, SCon{Chr{d}, acc}}, hb) : {s == Jwt.unb64u.go(SCon{Chr{ua}, _}) : String}
  %keep(c, SCon{Chr{d}, acc}, hc) : {s == Jwt.unb64u.go(SCon{Chr{ua}, SCon{Chr{ub}, _}}) : String}
  %keep(d, acc, hd) : {s == Jwt.unb64u.go(SCon{Chr{ua}, SCon{Chr{ub}, SCon{Chr{uc}, _}}}) : String}
  %inv(a, ha) : {s == SCon{Chr{_}, SCon{Chr{Jwt.unb64u.c(ub)}, SCon{Chr{Jwt.unb64u.c(uc)}, SCon{Chr{Jwt.unb64u.c(ud)}, Jwt.unb64u.go(Jwt.b64u.go(acc))}}}} : String}
  %inv(b, hb) : {s == SCon{Chr{a}, SCon{Chr{_}, SCon{Chr{Jwt.unb64u.c(uc)}, SCon{Chr{Jwt.unb64u.c(ud)}, Jwt.unb64u.go(Jwt.b64u.go(acc))}}}} : String}
  %inv(c, hc) : {s == SCon{Chr{a}, SCon{Chr{b}, SCon{Chr{_}, SCon{Chr{Jwt.unb64u.c(ud)}, Jwt.unb64u.go(Jwt.b64u.go(acc))}}}} : String}
  %inv(d, hd) : {s == SCon{Chr{a}, SCon{Chr{b}, SCon{Chr{c}, SCon{Chr{_}, Jwt.unb64u.go(Jwt.b64u.go(acc))}}}} : String}
  %h : {s == SCon{Chr{a}, SCon{Chr{b}, SCon{Chr{c}, SCon{Chr{d}, _}}}} : String}
  {==}

def two(+a: U32, +b: U32, +ha: {back(a) == True{} : Bool}, +hb: {back(b) == True{} : Bool}) -> Back(SCon{Chr{a}, SCon{Chr{b}, "=="}}):
  +s : String = SCon{Chr{a}, SCon{Chr{b}, "=="}}
  %keep(a, SCon{Chr{b}, "=="}, ha) : {s == Jwt.unb64u.go(_) : String}
  %keep(b, "==", hb) : {s == Jwt.unb64u.go(SCon{Chr{Jwt.b64u.code(a)}, _}) : String}
  %inv(a, ha) : {s == SCon{Chr{_}, SCon{Chr{Jwt.unb64u.c(Jwt.b64u.code(b))}, "=="}} : String}
  %inv(b, hb) : {s == SCon{Chr{a}, SCon{Chr{_}, "=="}} : String}
  {==}

def three(+a: U32, +b: U32, +c: U32, +ha: {back(a) == True{} : Bool}, +hb: {back(b) == True{} : Bool}, +hc: {back(c) == True{} : Bool}) ->
    Back(SCon{Chr{a}, SCon{Chr{b}, SCon{Chr{c}, "="}}}):
  +s : String = SCon{Chr{a}, SCon{Chr{b}, SCon{Chr{c}, "="}}}
  +ua = Jwt.b64u.code(a)
  %keep(a, SCon{Chr{b}, SCon{Chr{c}, "="}}, ha) : {s == Jwt.unb64u.go(_) : String}
  %keep(b, SCon{Chr{c}, "="}, hb) : {s == Jwt.unb64u.go(SCon{Chr{ua}, _}) : String}
  %keep(c, "=", hc) : {s == Jwt.unb64u.go(SCon{Chr{ua}, SCon{Chr{Jwt.b64u.code(b)}, _}}) : String}
  %inv(a, ha) : {s == SCon{Chr{_}, SCon{Chr{Jwt.unb64u.c(Jwt.b64u.code(b))}, SCon{Chr{Jwt.unb64u.c(Jwt.b64u.code(c))}, "="}}} : String}
  %inv(b, hb) : {s == SCon{Chr{a}, SCon{Chr{_}, SCon{Chr{Jwt.unb64u.c(Jwt.b64u.code(c))}, "="}}} : String}
  %inv(c, hc) : {s == SCon{Chr{a}, SCon{Chr{b}, SCon{Chr{_}, "="}}} : String}
  {==}

# The encoder's chars for sextet k of v.
def ch(+v: U32, +k: Nat) -> U32:
  Bytes.b64.char(U32.and(U32.shrn(v, k), 63))

def groups(n: Nat, r: Array<U32> & U32, +i: U32, +acc: String, h: Back(acc)) -> Back(Bytes.b64.go(n, r, i, acc)):
  match n:
    case 0n:
      h
    case 1n+p:
      (a, +v) = r
      +j = (i - 3 : U32)
      groups(p, Bytes.uint.go(3n, Bytes.peek(a, j), j, True{}, 0), j,
        SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), SCon{Bytes.b64.at(v, 0n), acc}}}},
        quad(ch(v, 18n), ch(v, 12n), ch(v, 6n), ch(v, 0n), acc,
          back.of(U32.shrn(v, 18n)), back.of(U32.shrn(v, 12n)), back.of(U32.shrn(v, 6n)), back.of(U32.shrn(v, 0n)), h))

def select(take: Bool, +a: String, +b: String, ha: Back(a), hb: Back(b)) -> Back(Bool.pick(String, take, a, b)):
  match take:
    case True{}:
      ha
    case False{}:
      hb

def tail(+rem: U32, +t: U32, +q: U32, r: Array<U32> & U32) -> Back(Bytes.b64.tail(rem, t, q, r)):
  (a, +v0) = r
  +v = U32.shln(v0, U32.to_nat(((3 - rem) * 8 : U32)))
  +j = (t - 3 : U32)
  +s2 : String = SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), "=="}}
  +s3 : String = SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), "="}}}
  +rest = Bool.pick(String, U32.is_eq(rem, 1), s2, s3)
  groups(U32.to_nat(q), Bytes.uint.go(3n, Bytes.peek(a, j), j, True{}, 0), j, Bool.pick(String, U32.is_eq(rem, 0), "", rest),
    select(U32.is_eq(rem, 0), "", rest, {==}, select(U32.is_eq(rem, 1), s2, s3,
      two(ch(v, 18n), ch(v, 12n), back.of(U32.shrn(v, 18n)), back.of(U32.shrn(v, 12n))),
      three(ch(v, 18n), ch(v, 12n), ch(v, 6n), back.of(U32.shrn(v, 18n)), back.of(U32.shrn(v, 12n)), back.of(U32.shrn(v, 6n))))))

# unb64u.go(b64u(b)) is b's padded base64, for every buffer.
def encode(body: Bytes.Bytes) -> Back(Bytes.to_base64(body)):
  Bytes.Bytes{+len, buf} = body
  +q = (len / 3 : U32)
  +t = (q * 3 : U32)
  +rem = (len - t : U32)
  tail(rem, t, q, Bytes.uint.go(U32.to_nat(rem), Bytes.peek(buf, t), t, True{}, 0))

# ---- b64u writes only the RFC 4648 §5 alphabet: each encoder char maps into it, and padding is dropped

def url.digit.ok(pad: Bool, +c: U32) -> Bool:
  match pad:
    case True{}:
      True{}
    case False{}:
      Laws.url_digit(Jwt.b64u.code(c))

def url.valid(+c: U32) -> Bool:
  url.digit.ok(U32.is_eq(c, 61), c)

def url.sextet(i: Nat) -> Bool:
  url.valid(Bytes.b64.char(U32.from_nat(i)))

def url.sextet.at(+v: U32) -> {url.valid(Bytes.b64.char(U32.and(v, 63))) == True{} : Bool}:
  +i = U32.and(v, 63)
  %Lemmas.u32_from_to_nat(i) : {url.valid(Bytes.b64.char(_)) == True{} : Bool}
  Hub.table.at(~url.sextet, 64n, U32.to_nat(i), 0n, Hub.sextet.lt(v), {==})

def url.push(pad: Bool, +c: U32, +t: String, hc: {url.digit.ok(pad, c) == True{} : Bool}, ht: {Laws.url_alphabet(t) == True{} : Bool}) ->
    {Laws.url_alphabet(Jwt.b64u.ch(pad, c, t)) == True{} : Bool}:
  match pad:
    case True{}:
      ht
    case False{}:
      %Equal.sym(Bool, Laws.url_digit(Jwt.b64u.code(c)), True{}, hc) : {Bool.and(_, Laws.url_alphabet(t)) == True{} : Bool}
      ht

def url.prepend(ch: Char, +t: String, h: {url.valid(Char.to_u32(ch)) == True{} : Bool}, ht: {Laws.url_alphabet(Jwt.b64u.go(t)) == True{} : Bool}) ->
    {Laws.url_alphabet(Jwt.b64u.go(SCon{ch, t})) == True{} : Bool}:
  Chr{+c} = ch
  url.push(U32.is_eq(c, 61), c, Jwt.b64u.go(t), h, ht)

def url.at(+v: U32, +shift: Nat, +t: String, ht: {Laws.url_alphabet(Jwt.b64u.go(t)) == True{} : Bool}) ->
    {Laws.url_alphabet(Jwt.b64u.go(SCon{Bytes.b64.at(v, shift), t})) == True{} : Bool}:
  url.prepend(Bytes.b64.at(v, shift), t, url.sextet.at(U32.shrn(v, shift)), ht)

def url.groups(n: Nat, r: Array<U32> & U32, +i: U32, +acc: String, h: {Laws.url_alphabet(Jwt.b64u.go(acc)) == True{} : Bool}) ->
    {Laws.url_alphabet(Jwt.b64u.go(Bytes.b64.go(n, r, i, acc))) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+p:
      (a, +v) = r
      +j = (i - 3 : U32)
      +s1 : String = SCon{Bytes.b64.at(v, 0n), acc}
      +s2 : String = SCon{Bytes.b64.at(v, 6n), s1}
      +s3 : String = SCon{Bytes.b64.at(v, 12n), s2}
      url.groups(p, Bytes.uint.go(3n, Bytes.peek(a, j), j, True{}, 0), j, SCon{Bytes.b64.at(v, 18n), s3},
        url.at(v, 18n, s3, url.at(v, 12n, s2, url.at(v, 6n, s1, url.at(v, 0n, acc, h)))))

def url.select(take: Bool, +a: String, +b: String, ha: {Laws.url_alphabet(Jwt.b64u.go(a)) == True{} : Bool}, hb: {Laws.url_alphabet(Jwt.b64u.go(b)) == True{} : Bool}) ->
    {Laws.url_alphabet(Jwt.b64u.go(Bool.pick(String, take, a, b))) == True{} : Bool}:
  match take:
    case True{}:
      ha
    case False{}:
      hb

def url.ending(zero: Bool, +one: Bool, +v: U32) ->
    {Laws.url_alphabet(Jwt.b64u.go(Bool.pick(String, zero, "", Bool.pick(String, one,
      SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), "=="}},
      SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), "="}}})))) == True{} : Bool}:
  +s : String = SCon{Bytes.b64.at(v, 12n), "=="}
  +p1 : String = SCon{Bytes.b64.at(v, 6n), "="}
  +p2 : String = SCon{Bytes.b64.at(v, 12n), p1}
  +a : String = SCon{Bytes.b64.at(v, 18n), s}
  +b : String = SCon{Bytes.b64.at(v, 18n), p2}
  url.select(zero, "", Bool.pick(String, one, a, b), {==},
    url.select(one, a, b, url.at(v, 18n, s, url.at(v, 12n, "==", {==})), url.at(v, 18n, p2, url.at(v, 12n, p1, url.at(v, 6n, "=", {==})))))

def url.tail(+rem: U32, +t: U32, +q: U32, r: Array<U32> & U32) ->
    {Laws.url_alphabet(Jwt.b64u.go(Bytes.b64.tail(rem, t, q, r))) == True{} : Bool}:
  (a, +v0) = r
  +v = U32.shln(v0, U32.to_nat(((3 - rem) * 8 : U32)))
  +j = (t - 3 : U32)
  +end = Bool.pick(String, U32.is_eq(rem, 0), "", Bool.pick(String, U32.is_eq(rem, 1),
    SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), "=="}},
    SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), "="}}}))
  url.groups(U32.to_nat(q), Bytes.uint.go(3n, Bytes.peek(a, j), j, True{}, 0), j, end, url.ending(U32.is_eq(rem, 0), U32.is_eq(rem, 1), v))

def Laws.b64u_alphabet(body):
  Bytes.Bytes{+len, buf} = body
  +q = (len / 3 : U32)
  +t = (q * 3 : U32)
  +rem = (len - t : U32)
  url.tail(rem, t, q, Bytes.uint.go(U32.to_nat(rem), Bytes.peek(buf, t), t, True{}, 0))

# ---- unb64u(b64u(b)) == Some{b}: the string half above, the hub bytes round trip, and String.eq reflexivity

def same.refl(+len: U32, +t: Tree.Tree<U32>, p: &r: Array<U32> -> CloneOf(Tree.reify(U32, t), r)) ->
    {Jwt.unb64u.same(Jwt.b64u(Bytes.Bytes{len, Tree.reify(U32, t)}), Bytes.clone.of(len, Array.clone(U32, Tree.reify(U32, t)))) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}:
  (r, q) = p
  (er, ec) = q
  +s = Jwt.b64u(Bytes.Bytes{len, Tree.reify(U32, t)})
  %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, Tree.reify(U32, t)), (Tree.reify(U32, t), Tree.reify(U32, t)), ec) :
    {Jwt.unb64u.same(s, Bytes.clone.of(len, _)) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  +w = Bytes.to_base64(Bytes.Bytes{len, Tree.reify(U32, t)})
  %Equal.sym(Bool, Jwt.unb64u.eq.go(w, (s, True{})), String.eq(s, s), same.eq(w, s)) :
    {Bool.pick(Maybe<&1, Bytes.Bytes>, _, Some{Bytes.Bytes{len, Tree.reify(U32, t)}}, None{}) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Bool, String.eq(s, s), True{}, MStr.eq_refl(s)) :
    {Bool.pick(Maybe<&1, Bytes.Bytes>, _, Some{Bytes.Bytes{len, Tree.reify(U32, t)}}, None{}) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  {==}

def roundtrip.tree(+len: U32, +t: Tree.Tree<U32>, +h: Put.Canon(len, t), +limit: Nat, +hn4: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Jwt.unb64u(Jwt.b64u(Bytes.Bytes{len, Tree.reify(U32, t)})) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}:
  +s = Jwt.b64u(Bytes.Bytes{len, Tree.reify(U32, t)})
  %encode(Bytes.Bytes{len, Tree.reify(U32, t)}) : {Jwt.unb64u.canon(s, Bytes.from_base64(_)) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Maybe<&1, Bytes.Bytes>, Bytes.from_base64(Bytes.to_base64(Bytes.Bytes{len, Tree.reify(U32, t)})), Some{Bytes.Bytes{len, Tree.reify(U32, t)}}, Hub.roundtrip.tree(len, t, h, limit, hn4, hu)) :
    {Jwt.unb64u.canon(s, _) == Some{Bytes.Bytes{len, Tree.reify(U32, t)}} : Maybe<&1, Bytes.Bytes>}
  same.refl(len, t, clone.back(Tree.reify(U32, t)))

def roundtrip.snapshot(+len: U32, -a: Array<U32>, +h: {L.canonical(L.Bytes{len, a}) == True{} : Bool}, +limit: Nat, +hn4: MNat.lt(Nat.add(Nat.mul(Nat.div(Nat.add(U32.to_nat(len), 2n), 3n), 4n), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), snap: Tree.Snapshot(U32, a)) ->
    {Jwt.unb64u(Jwt.b64u(Bytes.Bytes{len, a})) == Some{Bytes.Bytes{len, a}} : Maybe<&1, Bytes.Bytes>}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      +ht : Put.Canon(len, t) = (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {L.canonical(L.Bytes{len, _}) == True{} : Bool}; h)
      +proof = roundtrip.tree(len, t, ht, limit, hn4, hu)
      %et : {Jwt.unb64u(Jwt.b64u(Bytes.Bytes{len, _})) == Some{Bytes.Bytes{len, _}} : Maybe<&1, Bytes.Bytes>}
      proof

def Laws.b64u_roundtrip(len, buf, valid, limit, bound, fits):
  roundtrip.snapshot(len, buf, valid, limit, bound, fits, Tree.snapshot(U32, buf))
