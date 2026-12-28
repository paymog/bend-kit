import Base
import ./pure.bend as Jwt
import ./b64u-proof.bend as Url
import ../bytes/append-proof.bend as Packed
import ../bytes/b64rt-proof.bend as RT
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.4.2.0/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/bool.bend as MBool
import bend-mathlib@0.8.0.0/nat.bend as MNat

# The url char of the low six bits of v.
def url(+v: U32) -> U32:
  Jwt.b64u.code(Bytes.b64.char((v .&. 63 : U32)))

# ---- seg.same.chars on the tree model

def chars.at(m: Nat, +k: U32) -> U32:
  match m:
    case 0n: k
    case 1n+p: chars.at(p, (k - 1 : U32))

def chars.next(m: Nat, +s: Tree.Tree<U32>, +c: U32, +k: U32) -> U32:
  match m:
    case 0n: c
    case 1n+p: chars.next(p, s, Packed.peek(s, (k - 1 : U32)), (k - 1 : U32))

def chars.ok(m: Nat, +s: Tree.Tree<U32>, +c: U32, +ok: Bool, +k: U32, +v: U32) -> Bool:
  match m:
    case 0n: ok
    case 1n+p: chars.ok(p, s, Packed.peek(s, (k - 1 : U32)), Bool.and(ok, U32.is_eq(url(v), c)), (k - 1 : U32), U32.shrn(v, 6n))

def chars.bridge(m: Nat, +s: Tree.Tree<U32>, +c: U32, +ok: Bool, +k: U32, +v: U32) ->
    {Jwt.seg.same.chars(m, (Tree.reify(U32, s), c), ok, k, v) == ((Tree.reify(U32, s), chars.next(m, s, c, k)), chars.ok(m, s, c, ok, k, v)) : (Array<U32> & U32) & Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      +j = (k - 1 : U32)
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, s), j), (Tree.reify(U32, s), Packed.peek(s, j)), Hub.peek(s, j)) :
        {Jwt.seg.same.chars(p, _, Bool.and(ok, U32.is_eq(url(v), c)), j, U32.shrn(v, 6n)) ==
          ((Tree.reify(U32, s), chars.next(1n+p, s, c, k)), chars.ok(1n+p, s, c, ok, k, v)) : (Array<U32> & U32) & Bool}
      chars.bridge(p, s, Packed.peek(s, j), Bool.and(ok, U32.is_eq(url(v), c)), j, U32.shrn(v, 6n))

# The m url chars of v before acc.
def chars(m: Nat, +v: U32, acc: String) -> String:
  match m:
    case 0n: acc
    case 1n+p: chars(p, U32.shrn(v, 6n), SCon{Chr{url(v)}, acc})

# A pass means that the text before k ends with those chars.
def chars.text(+m: Nat, +p: Nat, +s: Tree.Tree<U32>, +k: U32, +v: U32, +acc: String, +c: U32) -> String:
  Packed.to.go(p, s, chars.at(m, k), chars(m, v, acc), chars.next(m, s, c, k))

def Read(+m: Nat, +p: Nat, +s: Tree.Tree<U32>, +c: U32, +k: U32, +v: U32, +acc: String) -> Data:
  {chars.text(m, p, s, k, v, acc, c) == Packed.to.go(Nat.add(m, p), s, k, acc, c) : String}

def chars.step(+q: Nat, +p: Nat, +s: Tree.Tree<U32>, +c: U32, +ok: Bool, +k: U32, +v: U32, +acc: String,
    r: {Bool.and(ok, U32.is_eq(url(v), c)) == True{} : Bool} & Read(q, p, s, Packed.peek(s, (k - 1 : U32)), (k - 1 : U32), U32.shrn(v, 6n), SCon{Chr{url(v)}, acc})) ->
    {ok == True{} : Bool} & Read(1n+q, p, s, c, k, v, acc):
  (+both, text) = r
  +j = (k - 1 : U32)
  (MBool.eq_true_of_and_left(ok, U32.is_eq(url(v), c), both),
    (%Url.u32_equal(url(v), c, MBool.eq_true_of_and_right(ok, U32.is_eq(url(v), c), both)) :
      {chars.text(1n+q, p, s, k, v, acc, c) == Packed.to.go(Nat.add(q, p), s, j, SCon{Chr{_}, acc}, Packed.peek(s, j)) : String}
    text))

def chars.read(m: Nat, +p: Nat, +s: Tree.Tree<U32>, +c: U32, +ok: Bool, +k: U32, +v: U32, +acc: String,
    h: {chars.ok(m, s, c, ok, k, v) == True{} : Bool}) -> {ok == True{} : Bool} & Read(m, p, s, c, k, v, acc):
  match m:
    case 0n: (h, {==})
    case 1n++q:
      +j = (k - 1 : U32)
      +e = U32.is_eq(url(v), c)
      chars.step(q, p, s, c, ok, k, v, acc, chars.read(q, p, s, Packed.peek(s, j), Bool.and(ok, e), j, U32.shrn(v, 6n), SCon{Chr{url(v)}, acc}, h))

# ---- the url text of one encoded group

def Char63(+v: U32, +rest: String) -> Data:
  {Jwt.b64u.go(SCon{Chr{Bytes.b64.char((v .&. 63 : U32))}, rest}) == SCon{Chr{url(v)}, Jwt.b64u.go(rest)} : String}

def char63(+v: U32, +rest: String) -> Char63(v, rest):
  +c = Bytes.b64.char((v .&. 63 : U32))
  Equal.sym(String, SCon{Chr{url(v)}, Jwt.b64u.go(rest)}, Jwt.b64u.go(SCon{Chr{c}, rest}), Url.keep(c, rest, Url.back.of(v)))

def two(+v: U32, +rest: String) ->
    {Jwt.b64u.go(SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), rest}}) == chars(2n, U32.shrn(v, 12n), Jwt.b64u.go(rest)) : String}:
  +s1 : String = SCon{Bytes.b64.at(v, 12n), rest}
  %Equal.sym(String, Jwt.b64u.go(SCon{Bytes.b64.at(v, 18n), s1}), SCon{Chr{url(U32.shrn(v, 18n))}, Jwt.b64u.go(s1)}, char63(U32.shrn(v, 18n), s1)) :
    {_ == chars(2n, U32.shrn(v, 12n), Jwt.b64u.go(rest)) : String}
  %Equal.sym(String, Jwt.b64u.go(s1), SCon{Chr{url(U32.shrn(v, 12n))}, Jwt.b64u.go(rest)}, char63(U32.shrn(v, 12n), rest)) :
    {SCon{Chr{url(U32.shrn(v, 18n))}, _} == chars(2n, U32.shrn(v, 12n), Jwt.b64u.go(rest)) : String}
  {==}

def three(+v: U32, +rest: String) ->
    {Jwt.b64u.go(SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), rest}}}) == chars(3n, U32.shrn(v, 6n), Jwt.b64u.go(rest)) : String}:
  +s1 : String = SCon{Bytes.b64.at(v, 6n), rest}
  %Equal.sym(String, Jwt.b64u.go(SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), s1}}), chars(2n, U32.shrn(v, 12n), Jwt.b64u.go(s1)), two(v, s1)) :
    {_ == chars(3n, U32.shrn(v, 6n), Jwt.b64u.go(rest)) : String}
  %Equal.sym(String, Jwt.b64u.go(s1), SCon{Chr{url(U32.shrn(v, 6n))}, Jwt.b64u.go(rest)}, char63(U32.shrn(v, 6n), rest)) :
    {chars(2n, U32.shrn(v, 12n), _) == chars(3n, U32.shrn(v, 6n), Jwt.b64u.go(rest)) : String}
  {==}

def four(+v: U32, +rest: String) -> {Jwt.b64u.go(RT.quad(v, rest)) == chars(4n, v, Jwt.b64u.go(rest)) : String}:
  +s1 : String = SCon{Bytes.b64.at(v, 0n), rest}
  %Equal.sym(String, Jwt.b64u.go(RT.quad(v, rest)), chars(3n, U32.shrn(v, 6n), Jwt.b64u.go(s1)), three(v, s1)) :
    {_ == chars(4n, v, Jwt.b64u.go(rest)) : String}
  %Equal.sym(String, Jwt.b64u.go(s1), SCon{Chr{url(v)}, Jwt.b64u.go(rest)}, char63(v, rest)) :
    {chars(3n, U32.shrn(v, 6n), _) == chars(4n, v, Jwt.b64u.go(rest)) : String}
  {==}

# ---- seg.same.go on the tree model

def go.ok(n: Nat, +s: Tree.Tree<U32>, +c: U32, +ok: Bool, +d: Tree.Tree<U32>, +v: U32, +k: U32, +i: U32) -> Bool:
  match n:
    case 0n: ok
    case 1n+p:
      go.ok(p, s, chars.next(4n, s, c, k), chars.ok(4n, s, c, ok, k, v), d, RT.gt(d, (i - 3 : U32)), (k - 1 - 1 - 1 - 1 : U32), (i - 3 : U32))

def go.bridge(n: Nat, +s: Tree.Tree<U32>, +c: U32, +ok: Bool, +d: Tree.Tree<U32>, +v: U32, +k: U32, +i: U32) ->
    {Jwt.seg.same.go(n, ((Tree.reify(U32, s), c), ok), (Tree.reify(U32, d), v), k, i) == (Tree.reify(U32, s), (Tree.reify(U32, d), go.ok(n, s, c, ok, d, v, k, i))) : Array<U32> & (Array<U32> & Bool)}:
  match n:
    case 0n: {==}
    case 1n++p:
      +j = (i - 3 : U32)
      +k4 = (k - 1 - 1 - 1 - 1 : U32)
      +S = chars.next(4n, s, c, k)
      +K = chars.ok(4n, s, c, ok, k, v)
      %Equal.sym((Array<U32> & U32) & Bool, Jwt.seg.same.chars(4n, (Tree.reify(U32, s), c), ok, k, v), ((Tree.reify(U32, s), S), K), chars.bridge(4n, s, c, ok, k, v)) :
        {Jwt.seg.same.go(p, _, Bytes.uint.go(3n, Bytes.peek(Tree.reify(U32, d), j), j, True{}, 0), k4, j) ==
          (Tree.reify(U32, s), (Tree.reify(U32, d), go.ok(1n+p, s, c, ok, d, v, k, i))) : Array<U32> & (Array<U32> & Bool)}
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, d), j), (Tree.reify(U32, d), Packed.peek(d, j)), Hub.peek(d, j)) :
        {Jwt.seg.same.go(p, ((Tree.reify(U32, s), S), K), Bytes.uint.go(3n, _, j, True{}, 0), k4, j) ==
          (Tree.reify(U32, s), (Tree.reify(U32, d), go.ok(1n+p, s, c, ok, d, v, k, i))) : Array<U32> & (Array<U32> & Bool)}
      %Equal.sym(Array<U32> & U32, Bytes.uint.go(3n, (Tree.reify(U32, d), Packed.peek(d, j)), j, True{}, 0), (Tree.reify(U32, d), RT.gt(d, j)), Hub.ugo(3n, d, j, True{}, 0, Packed.peek(d, j))) :
        {Jwt.seg.same.go(p, ((Tree.reify(U32, s), S), K), _, k4, j) ==
          (Tree.reify(U32, s), (Tree.reify(U32, d), go.ok(1n+p, s, c, ok, d, v, k, i))) : Array<U32> & (Array<U32> & Bool)}
      go.bridge(p, s, S, K, d, RT.gt(d, j), k4, j)

def Text(+n: Nat, +s: Tree.Tree<U32>, +c: U32, +d: Tree.Tree<U32>, +v: U32, +k: U32, +i: U32, +acc: String) -> Data:
  {Jwt.b64u.go(RT.b64go_t(n, d, i, acc, v)) == Packed.to.go(Nat.mul(n, 4n), s, k, Jwt.b64u.go(acc), c) : String}

def go.join(+p: Nat, +s: Tree.Tree<U32>, +c: U32, +ok: Bool, +d: Tree.Tree<U32>, +v: U32, +k: U32, +i: U32, +acc: String,
    t: Text(p, s, chars.next(4n, s, c, k), d, RT.gt(d, (i - 3 : U32)), (k - 1 - 1 - 1 - 1 : U32), (i - 3 : U32), RT.quad(v, acc)),
    r: {ok == True{} : Bool} & Read(4n, Nat.mul(p, 4n), s, c, k, v, Jwt.b64u.go(acc))) ->
    {ok == True{} : Bool} & Text(1n+p, s, c, d, v, k, i, acc):
  (e, text) = r
  (e, Equal.trans(String, Jwt.b64u.go(RT.b64go_t(1n+p, d, i, acc, v)), chars.text(4n, Nat.mul(p, 4n), s, k, v, Jwt.b64u.go(acc), c),
    Packed.to.go(Nat.mul(1n+p, 4n), s, k, Jwt.b64u.go(acc), c),
    (%four(v, acc) : {Jwt.b64u.go(RT.b64go_t(1n+p, d, i, acc, v)) == Packed.to.go(Nat.mul(p, 4n), s, (k - 1 - 1 - 1 - 1 : U32), _, chars.next(4n, s, c, k)) : String}
     t), text))

def go.split(+p: Nat, +s: Tree.Tree<U32>, +c: U32, +ok: Bool, +d: Tree.Tree<U32>, +v: U32, +k: U32, +i: U32, +acc: String,
    r: {chars.ok(4n, s, c, ok, k, v) == True{} : Bool} & Text(p, s, chars.next(4n, s, c, k), d, RT.gt(d, (i - 3 : U32)), (k - 1 - 1 - 1 - 1 : U32), (i - 3 : U32), RT.quad(v, acc))) ->
    {ok == True{} : Bool} & Text(1n+p, s, c, d, v, k, i, acc):
  (h, t) = r
  go.join(p, s, c, ok, d, v, k, i, acc, t, chars.read(4n, Nat.mul(p, 4n), s, c, ok, k, v, Jwt.b64u.go(acc), h))

def go.read(n: Nat, +s: Tree.Tree<U32>, +c: U32, +ok: Bool, +d: Tree.Tree<U32>, +v: U32, +k: U32, +i: U32, +acc: String,
    h: {go.ok(n, s, c, ok, d, v, k, i) == True{} : Bool}) -> {ok == True{} : Bool} & Text(n, s, c, d, v, k, i, acc):
  match n:
    case 0n: (h, {==})
    case 1n++p:
      go.split(p, s, c, ok, d, v, k, i, acc,
        go.read(p, s, chars.next(4n, s, c, k), chars.ok(4n, s, c, ok, k, v), d, RT.gt(d, (i - 3 : U32)), (k - 1 - 1 - 1 - 1 : U32), (i - 3 : U32), RT.quad(v, acc), h))

# ---- the last group

def end.next(zero: Bool, one: Bool, +s: Tree.Tree<U32>, +c: U32, +k: U32) -> U32:
  match zero one:
    case True{} _: c
    case False{} True{}: chars.next(2n, s, c, k)
    case False{} False{}: chars.next(3n, s, c, k)

def end.ok(zero: Bool, one: Bool, +s: Tree.Tree<U32>, +c: U32, +k: U32, +v: U32) -> Bool:
  match zero one:
    case True{} _: True{}
    case False{} True{}: chars.ok(2n, s, c, True{}, k, U32.shrn(v, 12n))
    case False{} False{}: chars.ok(3n, s, c, True{}, k, U32.shrn(v, 6n))

def end.bridge(zero: Bool, one: Bool, +s: Tree.Tree<U32>, +c: U32, +k: U32, +v: U32) ->
    {Jwt.seg.same.end(zero, one, (Tree.reify(U32, s), c), k, v) == ((Tree.reify(U32, s), end.next(zero, one, s, c, k)), end.ok(zero, one, s, c, k, v)) : (Array<U32> & U32) & Bool}:
  match zero one:
    case True{} _: {==}
    case False{} True{}: chars.bridge(2n, s, c, True{}, k, U32.shrn(v, 12n))
    case False{} False{}: chars.bridge(3n, s, c, True{}, k, U32.shrn(v, 6n))

def end.text(zero: Bool, one: Bool, +v: U32) -> String:
  Bool.pick(String, zero, "", Bool.pick(String, one, SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), "=="}},
    SCon{Bytes.b64.at(v, 18n), SCon{Bytes.b64.at(v, 12n), SCon{Bytes.b64.at(v, 6n), "="}}}))

def right(-A: Type, -B: Type, r: A & B) -> B:
  (a, b) = r
  b

def end.read(zero: Bool, one: Bool, +p: Nat, +s: Tree.Tree<U32>, +c: U32, +k: U32, +v: U32, h: {end.ok(zero, one, s, c, k, v) == True{} : Bool}) ->
    {Packed.to.go(p, s, Jwt.seg.back(zero, one, k), Jwt.b64u.go(end.text(zero, one, v)), end.next(zero, one, s, c, k)) ==
      Packed.to.go(Nat.add(Jwt.seg.extra(zero, one), p), s, k, "", c) : String}:
  match zero one:
    case True{} _: {==}
    case False{} True{}:
      %Equal.sym(String, Jwt.b64u.go(end.text(False{}, True{}, v)), chars(2n, U32.shrn(v, 12n), ""), two(v, "==")) :
        {Packed.to.go(p, s, (k - 1 - 1 : U32), _, chars.next(2n, s, c, k)) == Packed.to.go(Nat.add(2n, p), s, k, "", c) : String}
      right({True{} == True{} : Bool}, Read(2n, p, s, c, k, U32.shrn(v, 12n), ""), chars.read(2n, p, s, c, True{}, k, U32.shrn(v, 12n), "", h))
    case False{} False{}:
      %Equal.sym(String, Jwt.b64u.go(end.text(False{}, False{}, v)), chars(3n, U32.shrn(v, 6n), ""), three(v, "=")) :
        {Packed.to.go(p, s, (k - 1 - 1 - 1 : U32), _, chars.next(3n, s, c, k)) == Packed.to.go(Nat.add(3n, p), s, k, "", c) : String}
      right({True{} == True{} : Bool}, Read(3n, p, s, c, k, U32.shrn(v, 6n), ""), chars.read(3n, p, s, c, True{}, k, U32.shrn(v, 6n), "", h))

# ---- seg.check

def high(+rem: U32, +v0: U32) -> U32:
  U32.shln(v0, U32.to_nat(((3 - rem) * 8 : U32)))

def tail.ok(+rem: U32, +t: U32, +q: U32, +s: Tree.Tree<U32>, +c: U32, +d: Tree.Tree<U32>, +v0: U32, +k: U32) -> Bool:
  +zero = U32.is_eq(rem, 0)
  +one = U32.is_eq(rem, 1)
  go.ok(U32.to_nat(q), s, end.next(zero, one, s, c, k), end.ok(zero, one, s, c, k, high(rem, v0)), d, RT.gt(d, (t - 3 : U32)), Jwt.seg.back(zero, one, k), (t - 3 : U32))

def tail.bridge(+rem: U32, +t: U32, +q: U32, +s: Tree.Tree<U32>, +c: U32, +d: Tree.Tree<U32>, +v0: U32, +k: U32) ->
    {Jwt.seg.same.tail(rem, t, q, (Tree.reify(U32, d), v0), (Tree.reify(U32, s), c), k) ==
      (Tree.reify(U32, s), (Tree.reify(U32, d), tail.ok(rem, t, q, s, c, d, v0, k))) : Array<U32> & (Array<U32> & Bool)}:
  +j = (t - 3 : U32)
  +zero = U32.is_eq(rem, 0)
  +one = U32.is_eq(rem, 1)
  +E = end.next(zero, one, s, c, k)
  +O = end.ok(zero, one, s, c, k, high(rem, v0))
  +B = Jwt.seg.back(zero, one, k)
  %Equal.sym((Array<U32> & U32) & Bool, Jwt.seg.same.end(zero, one, (Tree.reify(U32, s), c), k, high(rem, v0)), ((Tree.reify(U32, s), E), O), end.bridge(zero, one, s, c, k, high(rem, v0))) :
    {Jwt.seg.same.go(U32.to_nat(q), _, Bytes.uint.go(3n, Bytes.peek(Tree.reify(U32, d), j), j, True{}, 0), B, j) ==
      (Tree.reify(U32, s), (Tree.reify(U32, d), tail.ok(rem, t, q, s, c, d, v0, k))) : Array<U32> & (Array<U32> & Bool)}
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, d), j), (Tree.reify(U32, d), Packed.peek(d, j)), Hub.peek(d, j)) :
    {Jwt.seg.same.go(U32.to_nat(q), ((Tree.reify(U32, s), E), O), Bytes.uint.go(3n, _, j, True{}, 0), B, j) ==
      (Tree.reify(U32, s), (Tree.reify(U32, d), tail.ok(rem, t, q, s, c, d, v0, k))) : Array<U32> & (Array<U32> & Bool)}
  %Equal.sym(Array<U32> & U32, Bytes.uint.go(3n, (Tree.reify(U32, d), Packed.peek(d, j)), j, True{}, 0), (Tree.reify(U32, d), RT.gt(d, j)), Hub.ugo(3n, d, j, True{}, 0, Packed.peek(d, j))) :
    {Jwt.seg.same.go(U32.to_nat(q), ((Tree.reify(U32, s), E), O), _, B, j) ==
      (Tree.reify(U32, s), (Tree.reify(U32, d), tail.ok(rem, t, q, s, c, d, v0, k))) : Array<U32> & (Array<U32> & Bool)}
  go.bridge(U32.to_nat(q), s, E, O, d, RT.gt(d, j), B, j)

def tail.join(+rem: U32, +t: U32, +q: U32, +s: Tree.Tree<U32>, +c: U32, +d: Tree.Tree<U32>, +v0: U32, +k: U32,
    r: {end.ok(U32.is_eq(rem, 0), U32.is_eq(rem, 1), s, c, k, high(rem, v0)) == True{} : Bool} &
      Text(U32.to_nat(q), s, end.next(U32.is_eq(rem, 0), U32.is_eq(rem, 1), s, c, k), d, RT.gt(d, (t - 3 : U32)), Jwt.seg.back(U32.is_eq(rem, 0), U32.is_eq(rem, 1), k), (t - 3 : U32), RT.endS(rem, v0))) ->
    {Jwt.b64u.go(RT.b64go_t(U32.to_nat(q), d, (t - 3 : U32), RT.endS(rem, v0), RT.gt(d, (t - 3 : U32)))) ==
      Packed.to.go(Nat.add(Jwt.seg.extra(U32.is_eq(rem, 0), U32.is_eq(rem, 1)), Nat.mul(U32.to_nat(q), 4n)), s, k, "", c) : String}:
  (h, text) = r
  +zero = U32.is_eq(rem, 0)
  +one = U32.is_eq(rem, 1)
  +p = Nat.mul(U32.to_nat(q), 4n)
  Equal.trans(String, Jwt.b64u.go(RT.b64go_t(U32.to_nat(q), d, (t - 3 : U32), RT.endS(rem, v0), RT.gt(d, (t - 3 : U32)))),
    Packed.to.go(p, s, Jwt.seg.back(zero, one, k), Jwt.b64u.go(RT.endS(rem, v0)), end.next(zero, one, s, c, k)),
    Packed.to.go(Nat.add(Jwt.seg.extra(zero, one), p), s, k, "", c), text, end.read(zero, one, p, s, c, k, high(rem, v0), h))

def tail.read(+rem: U32, +t: U32, +q: U32, +s: Tree.Tree<U32>, +c: U32, +d: Tree.Tree<U32>, +v0: U32, +k: U32,
    h: {tail.ok(rem, t, q, s, c, d, v0, k) == True{} : Bool}) ->
    {Jwt.b64u.go(RT.b64go_t(U32.to_nat(q), d, (t - 3 : U32), RT.endS(rem, v0), RT.gt(d, (t - 3 : U32)))) ==
      Packed.to.go(Nat.add(Jwt.seg.extra(U32.is_eq(rem, 0), U32.is_eq(rem, 1)), Nat.mul(U32.to_nat(q), 4n)), s, k, "", c) : String}:
  +zero = U32.is_eq(rem, 0)
  +one = U32.is_eq(rem, 1)
  tail.join(rem, t, q, s, c, d, v0, k,
    go.read(U32.to_nat(q), s, end.next(zero, one, s, c, k), end.ok(zero, one, s, c, k, high(rem, v0)), d, RT.gt(d, (t - 3 : U32)), Jwt.seg.back(zero, one, k), (t - 3 : U32), RT.endS(rem, v0), h))

def answer(r: Array<U32> & Maybe<&1, Bytes.Bytes>) -> Maybe<&1, Bytes.Bytes>:
  (a, m) = r
  m

# The n octets of a that end at k, as chars.
def text(a: Array<U32>, +n: U32, +k: U32) -> String:
  Bytes.to.go(U32.to_nat(n), Bytes.peek(a, k), k, "")

def text.tree(+s: Tree.Tree<U32>, +n: U32, +k: U32) -> {text(Tree.reify(U32, s), n, k) == Packed.to.go(U32.to_nat(n), s, k, "", Packed.peek(s, k)) : String}:
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, s), k), (Tree.reify(U32, s), Packed.peek(s, k)), Hub.peek(s, k)) :
    {Bytes.to.go(U32.to_nat(n), _, k, "") == Packed.to.go(U32.to_nat(n), s, k, "", Packed.peek(s, k)) : String}
  Hub.to_string.go(U32.to_nat(n), s, k, "", Packed.peek(s, k))

def none(-T: Type, -b: Bytes.Bytes, h: {None{} == Some{b} : Maybe<&1, Bytes.Bytes>}) -> T:
  Empty.absurd(T, Url.none_some(b, h))

def pass(size: Bool, ok: Bool, -c: Bytes.Bytes, -b: Bytes.Bytes, -s: String,
    sound: {size == True{} : Bool} -> {ok == True{} : Bool} -> {Jwt.b64u(c) == s : String},
    h: {Bool.pick(Maybe<&1, Bytes.Bytes>, Bool.and(size, ok), Some{c}, None{}) == Some{b} : Maybe<&1, Bytes.Bytes>}) -> {Jwt.b64u(b) == s : String}:
  match size ok:
    case True{} True{}:
      %Equal.cong(Maybe<&1, Bytes.Bytes>, Bytes.Bytes, m => Maybe.default(&1, Bytes.Bytes, m, c), Some{c}, Some{b}, h) : {Jwt.b64u(_) == s : String}
      sound({==}, {==})
    case True{} False{}: none({Jwt.b64u(b) == s : String}, b, h)
    case False{} _: none({Jwt.b64u(b) == s : String}, b, h)

def check.sound(+n: U32, +k: U32, +m: U32, +s: Tree.Tree<U32>, +d: Tree.Tree<U32>,
    size: {Nat.is_eq(U32.to_nat(n), Nat.add(Jwt.seg.extra(U32.is_eq((m - (m / 3 * 3 : U32) : U32), 0), U32.is_eq((m - (m / 3 * 3 : U32) : U32), 1)), Nat.mul(U32.to_nat((m / 3 : U32)), 4n))) == True{} : Bool},
    ok: {tail.ok((m - (m / 3 * 3 : U32) : U32), (m / 3 * 3 : U32), (m / 3 : U32), s, Packed.peek(s, k), d,
      RT.ugo(U32.to_nat((m - (m / 3 * 3 : U32) : U32)), d, (m / 3 * 3 : U32), True{}, 0, Packed.peek(d, (m / 3 * 3 : U32))), k) == True{} : Bool}) ->
    {Jwt.b64u(Bytes.Bytes{m, Tree.reify(U32, d)}) == text(Tree.reify(U32, s), n, k) : String}:
  +q = (m / 3 : U32)
  +t = (q * 3 : U32)
  +rem = (m - t : U32)
  +v0 = RT.ugo(U32.to_nat(rem), d, t, True{}, 0, Packed.peek(d, t))
  +c = Packed.peek(s, k)
  +size_n = Nat.add(Jwt.seg.extra(U32.is_eq(rem, 0), U32.is_eq(rem, 1)), Nat.mul(U32.to_nat(q), 4n))
  %Equal.sym(String, Bytes.to_base64(Bytes.Bytes{m, Tree.reify(U32, d)}), Hub.model(m, d), Hub.to_b64_tree(m, d)) :
    {Jwt.b64u.go(_) == text(Tree.reify(U32, s), n, k) : String}
  %Equal.sym(String, text(Tree.reify(U32, s), n, k), Packed.to.go(U32.to_nat(n), s, k, "", c), text.tree(s, n, k)) :
    {Jwt.b64u.go(Hub.model(m, d)) == _ : String}
  %Equal.sym(Nat, U32.to_nat(n), size_n, MNat.eq_of_is_eq(U32.to_nat(n), size_n, size)) :
    {Jwt.b64u.go(Hub.model(m, d)) == Packed.to.go(_, s, k, "", c) : String}
  tail.read(rem, t, q, s, c, d, v0, k, ok)

def Sound(-r: Array<U32> & Maybe<&1, Bytes.Bytes>, -b: Bytes.Bytes, -s: String) -> Type:
  {answer(r) == Some{b} : Maybe<&1, Bytes.Bytes>} -> {Jwt.b64u(b) == s : String}

def check.tree(+n: U32, +k: U32, +m: U32, +s: Tree.Tree<U32>, +d: Tree.Tree<U32>, -b: Bytes.Bytes) ->
    Sound(Jwt.seg.check((Tree.reify(U32, s), Tree.reify(U32, d)), n, k, m), b, text(Tree.reify(U32, s), n, k)):
  +q = (m / 3 : U32)
  +t = (q * 3 : U32)
  +rem = (m - t : U32)
  +v0 = RT.ugo(U32.to_nat(rem), d, t, True{}, 0, Packed.peek(d, t))
  +c = Packed.peek(s, k)
  +size = Nat.is_eq(U32.to_nat(n), Nat.add(Jwt.seg.extra(U32.is_eq(rem, 0), U32.is_eq(rem, 1)), Nat.mul(U32.to_nat(q), 4n)))
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, d), t), (Tree.reify(U32, d), Packed.peek(d, t)), Hub.peek(d, t)) :
    Sound(Jwt.seg.fin(Jwt.seg.same.tail(rem, t, q, Bytes.uint.go(U32.to_nat(rem), _, t, True{}, 0), Bytes.peek(Tree.reify(U32, s), k), k), size, m), b, text(Tree.reify(U32, s), n, k))
  %Equal.sym(Array<U32> & U32, Bytes.uint.go(U32.to_nat(rem), (Tree.reify(U32, d), Packed.peek(d, t)), t, True{}, 0), (Tree.reify(U32, d), v0), Hub.ugo(U32.to_nat(rem), d, t, True{}, 0, Packed.peek(d, t))) :
    Sound(Jwt.seg.fin(Jwt.seg.same.tail(rem, t, q, _, Bytes.peek(Tree.reify(U32, s), k), k), size, m), b, text(Tree.reify(U32, s), n, k))
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, s), k), (Tree.reify(U32, s), c), Hub.peek(s, k)) :
    Sound(Jwt.seg.fin(Jwt.seg.same.tail(rem, t, q, (Tree.reify(U32, d), v0), _, k), size, m), b, text(Tree.reify(U32, s), n, k))
  %Equal.sym(Array<U32> & (Array<U32> & Bool), Jwt.seg.same.tail(rem, t, q, (Tree.reify(U32, d), v0), (Tree.reify(U32, s), c), k),
      (Tree.reify(U32, s), (Tree.reify(U32, d), tail.ok(rem, t, q, s, c, d, v0, k))), tail.bridge(rem, t, q, s, c, d, v0, k)) :
    Sound(Jwt.seg.fin(_, size, m), b, text(Tree.reify(U32, s), n, k))
  h => pass(size, tail.ok(rem, t, q, s, c, d, v0, k), Bytes.Bytes{m, Tree.reify(U32, d)}, b, text(Tree.reify(U32, s), n, k),
    e => f => check.sound(n, k, m, s, d, e, f), h)

def check.snap(+n: U32, +k: U32, +m: U32, +s: Tree.Tree<U32>, -d: Array<U32>, -b: Bytes.Bytes, snap: Tree.Snapshot(U32, d)) ->
    Sound(Jwt.seg.check((Tree.reify(U32, s), d), n, k, m), b, text(Tree.reify(U32, s), n, k)):
  match snap:
    case Tuple{+t, Tuple{e, u}}:
      %e : Sound(Jwt.seg.check((Tree.reify(U32, s), _), n, k, m), b, text(Tree.reify(U32, s), n, k))
      check.tree(n, k, m, s, t, b)

def check.any(+n: U32, +k: U32, +m: U32, +s: Tree.Tree<U32>, d: Array<U32>, -b: Bytes.Bytes) ->
    Sound(Jwt.seg.check((Tree.reify(U32, s), d), n, k, m), b, text(Tree.reify(U32, s), n, k)):
  check.snap(n, k, m, s, d, b, Tree.snapshot(U32, d))

# ---- seg.decode hands back the token it read

def bits.v(n: Nat, +s: Tree.Tree<U32>, +c: U32, +k: U32, +v: U32) -> U32:
  match n:
    case 0n: v
    case 1n+p: bits.v(p, s, Packed.peek(s, (k + 1 : U32)), (k + 1 : U32), ((v << 6n) .|. Jwt.seg.val(c) : U32))

def bits(n: Nat, +s: Tree.Tree<U32>, +c: U32, +k: U32, +v: U32) ->
    {Jwt.seg.bits(n, (Tree.reify(U32, s), c), k, v) == (Tree.reify(U32, s), bits.v(n, s, c, k, v)) : Array<U32> & U32}:
  match n:
    case 0n: {==}
    case 1n+p:
      +j = (k + 1 : U32)
      +w = ((v << 6n) .|. Jwt.seg.val(c) : U32)
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, s), j), (Tree.reify(U32, s), Packed.peek(s, j)), Hub.peek(s, j)) :
        {Jwt.seg.bits(p, _, j, w) == (Tree.reify(U32, s), bits.v(1n+p, s, c, k, v)) : Array<U32> & U32}
      bits(p, s, Packed.peek(s, j), j, w)

def bits.at(n: Nat, +s: Tree.Tree<U32>, +k: U32) ->
    {Jwt.seg.bits(n, Bytes.peek(Tree.reify(U32, s), k), k, 0) == (Tree.reify(U32, s), bits.v(n, s, Packed.peek(s, k), k, 0)) : Array<U32> & U32}:
  %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, s), k), (Tree.reify(U32, s), Packed.peek(s, k)), Hub.peek(s, k)) :
    {Jwt.seg.bits(n, _, k, 0) == (Tree.reify(U32, s), bits.v(n, s, Packed.peek(s, k), k, 0)) : Array<U32> & U32}
  bits(n, s, Packed.peek(s, k), k, 0)

def Kept(+s: Tree.Tree<U32>, -r: Array<U32> & Array<U32>) -> Type:
  &d: Array<U32> -> {(Tree.reify(U32, s), d) == r : Array<U32> & Array<U32>}

def groups(n: Nat, +s: Tree.Tree<U32>, +v: U32, d: Array<U32>, +k: U32, +o: U32) -> Kept(s, Jwt.seg.groups(n, (Tree.reify(U32, s), v), d, k, o)):
  match n:
    case 0n: (d, {==})
    case 1n+p:
      %Equal.sym(Array<U32> & U32, Jwt.seg.bits(4n, Bytes.peek(Tree.reify(U32, s), k), k, 0), (Tree.reify(U32, s), bits.v(4n, s, Packed.peek(s, k), k, 0)), bits.at(4n, s, k)) :
        Kept(s, Jwt.seg.groups(p, _, Bytes.put.go(3n, d, (o + 2 : U32), False{}, v), (k + 4 : U32), (o + 3 : U32)))
      groups(p, s, bits.v(4n, s, Packed.peek(s, k), k, 0), Bytes.put.go(3n, d, (o + 2 : U32), False{}, v), (k + 4 : U32), (o + 3 : U32))

def last(two: Bool, three: Bool, +s: Tree.Tree<U32>, +v: U32, d: Array<U32>, +o: U32) -> Kept(s, Jwt.seg.end(two, three, (Tree.reify(U32, s), v), d, o)):
  match two three:
    case True{} _: (Bytes.poke(d, o, (v >> 4n : U32)), {==})
    case False{} True{}: (Bytes.put.go(2n, d, (o + 1 : U32), False{}, (v >> 2n : U32)), {==})
    case False{} False{}: (d, {==})

def ended(+rem: U32, +s: Tree.Tree<U32>, d: Array<U32>, +k: U32, +o: U32) -> Kept(s, Jwt.seg.tail((Tree.reify(U32, s), d), rem, k, o)):
  %Equal.sym(Array<U32> & U32, Jwt.seg.bits(U32.to_nat(rem), Bytes.peek(Tree.reify(U32, s), k), k, 0), (Tree.reify(U32, s), bits.v(U32.to_nat(rem), s, Packed.peek(s, k), k, 0)), bits.at(U32.to_nat(rem), s, k)) :
    Kept(s, Jwt.seg.end(U32.is_eq(rem, 2), U32.is_eq(rem, 3), _, d, o))
  last(U32.is_eq(rem, 2), U32.is_eq(rem, 3), s, bits.v(U32.to_nat(rem), s, Packed.peek(s, k), k, 0), d, o)

def tailed(+rem: U32, +s: Tree.Tree<U32>, -r: Array<U32> & Array<U32>, +k: U32, +o: U32, h: Kept(s, r)) -> Kept(s, Jwt.seg.tail(r, rem, k, o)):
  (d, e) = h
  %e : Kept(s, Jwt.seg.tail(_, rem, k, o))
  ended(rem, s, d, k, o)

def kept(+n: U32, +k: U32, +m: U32, +s: Tree.Tree<U32>, -r: Array<U32> & Array<U32>, -b: Bytes.Bytes, h: Kept(s, r)) ->
    Sound(Jwt.seg.check(r, n, k, m), b, text(Tree.reify(U32, s), n, k)):
  (d, e) = h
  %e : Sound(Jwt.seg.check(_, n, k, m), b, text(Tree.reify(U32, s), n, k))
  check.any(n, k, m, s, d, b)

def decode.tree(+s: Tree.Tree<U32>, +start: U32, +n: U32, -b: Bytes.Bytes) ->
    Sound(Jwt.seg.decode(Tree.reify(U32, s), start, n), b, text(Tree.reify(U32, s), n, (start + n - 1 : U32))):
  +q = (n >> 2n : U32)
  +rem = (n .&. 3 : U32)
  +m = (q * 3 + (rem * 3 >> 2n) : U32)
  +v = bits.v(4n, s, Packed.peek(s, start), start, 0)
  %Equal.sym(Array<U32> & U32, Jwt.seg.bits(4n, Bytes.peek(Tree.reify(U32, s), start), start, 0), (Tree.reify(U32, s), v), bits.at(4n, s, start)) :
    Sound(Jwt.seg.check(Jwt.seg.tail(Jwt.seg.groups(U32.to_nat(q), _, Bytes.alloc(m), (start + 4 : U32), 0), rem, (start + (q << 2n) : U32), (q * 3 : U32)), n, (start + n - 1 : U32), m), b,
      text(Tree.reify(U32, s), n, (start + n - 1 : U32)))
  kept(n, (start + n - 1 : U32), m, s, Jwt.seg.tail(Jwt.seg.groups(U32.to_nat(q), (Tree.reify(U32, s), v), Bytes.alloc(m), (start + 4 : U32), 0), rem, (start + (q << 2n) : U32), (q * 3 : U32)), b,
    tailed(rem, s, Jwt.seg.groups(U32.to_nat(q), (Tree.reify(U32, s), v), Bytes.alloc(m), (start + 4 : U32), 0), (start + (q << 2n) : U32), (q * 3 : U32),
      groups(U32.to_nat(q), s, v, Bytes.alloc(m), (start + 4 : U32), 0)))

def decode.snap(-a: Array<U32>, +start: U32, +n: U32, -b: Bytes.Bytes, snap: Tree.Snapshot(U32, a)) ->
    Sound(Jwt.seg.decode(a, start, n), b, text(a, n, (start + n - 1 : U32))):
  match snap:
    case Tuple{+s, Tuple{e, u}}:
      %e : Sound(Jwt.seg.decode(_, start, n), b, text(_, n, (start + n - 1 : U32)))
      decode.tree(s, start, n, b)

# parse accepts a segment only as the exact text that b64u writes for its octets.
def decode_canonical(a: Array<U32>, +start: U32, +n: U32, -b: Bytes.Bytes) ->
    Sound(Jwt.seg.decode(a, start, n), b, text(a, n, (start + n - 1 : U32))):
  decode.snap(a, start, n, b, Tree.snapshot(U32, a))
