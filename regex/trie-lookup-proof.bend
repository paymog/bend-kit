import Base
import ./regex.bend as R
import ./lead-bit-proof.bend as Bits
import ../encoding/utf8-arithmetic-proof.bend as WordProof
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../bits/field-proof.bend as Field

# The route stops at the highest set bit. Earlier bits choose children,
# least significant first. Give checked routes a separate structural form.
type Route is Data:
  Root{}
  Low{tail: Route}
  High{tail: Route}

def here(n: U32) -> Bool:
  U32.is_eq(n, 1)

def left(n: U32) -> Bool:
  U32.is_even(n)

def Routed(fuel: Nat, +p: Route, +h: Bool, +l: Bool, +n: U32) -> Data:
  match fuel:
    case 0n:
      Empty
    case 1n+f:
      match p:
        case Root{}:
          {h == True{} : Bool}
        case Low{tail}:
          +Sigma<{h == False{} : Bool}, _ => +Sigma<{l == True{} : Bool}, _ => Routed(f, tail, here(U32.shr(n)), left(U32.shr(n)), U32.shr(n))>>
        case High{tail}:
          +Sigma<{h == False{} : Bool}, _ => +Sigma<{l == False{} : Bool}, _ => Routed(f, tail, here(U32.shr(n)), left(U32.shr(n)), U32.shr(n))>>

def get(-V: Data, t: R.Trie<V>, p: Route) -> Maybe<&2, V>:
  match t:
    case R.TTip{}:
      None{}
    case R.TNode{v, lo, hi}:
      match p:
        case Root{}:
          v
        case Low{tail}:
          get(V, lo, tail)
        case High{tail}:
          get(V, hi, tail)

def read(fuel: Nat, -V: Data, +t: R.Trie<V>, +p: Route, +h: Bool, +l: Bool, +n: U32, routed: Routed(fuel, p, h, l, n)) ->
    {R.trie.get(V, t, h, l, n) == get(V, t, p) : Maybe<&2, V>}:
  match fuel:
    case 0n:
      match routed:
    case 1n+f:
      match t p:
        case R.TTip{} _:
          {==}
        case R.TNode{+v, +lo, +hi} Root{}:
          %Equal.sym(Bool, h, True{}, routed) : {R.trie.get(V, R.TNode{v, lo, hi}, _, l, n) == v : Maybe<&2, V>}
          {==}
        case R.TNode{+v, +lo, +hi} Low{+tail}:
          (branch, (side, rest)) = routed
          %Equal.sym(Bool, h, False{}, branch) : {R.trie.get(V, R.TNode{v, lo, hi}, _, l, n) == get(V, lo, tail) : Maybe<&2, V>}
          %Equal.sym(Bool, l, True{}, side) : {R.trie.get(V, R.TNode{v, lo, hi}, False{}, _, n) == get(V, lo, tail) : Maybe<&2, V>}
          +q = U32.shr(n)
          read(f, V, lo, tail, here(q), left(q), q, rest)
        case R.TNode{+v, +lo, +hi} High{+tail}:
          (branch, (side, rest)) = routed
          %Equal.sym(Bool, h, False{}, branch) : {R.trie.get(V, R.TNode{v, lo, hi}, _, l, n) == get(V, hi, tail) : Maybe<&2, V>}
          %Equal.sym(Bool, l, False{}, side) : {R.trie.get(V, R.TNode{v, lo, hi}, False{}, _, n) == get(V, hi, tail) : Maybe<&2, V>}
          +q = U32.shr(n)
          read(f, V, hi, tail, here(q), left(q), q, rest)

def put(-V: Data, p: Route, t: R.Trie<V>, v: V) -> R.Trie<V>:
  match p t:
    case Root{} R.TTip{}:
      R.TNode{Some{v}, R.TTip{}, R.TTip{}}
    case Root{} R.TNode{_, lo, hi}:
      R.TNode{Some{v}, lo, hi}
    case Low{tail} R.TTip{}:
      R.TNode{None{}, put(V, tail, R.TTip{}, v), R.TTip{}}
    case High{tail} R.TTip{}:
      R.TNode{None{}, R.TTip{}, put(V, tail, R.TTip{}, v)}
    case Low{tail} R.TNode{x, lo, hi}:
      R.TNode{x, put(V, tail, lo, v), hi}
    case High{tail} R.TNode{x, lo, hi}:
      R.TNode{x, lo, put(V, tail, hi, v)}

def write(fuel: Nat, -V: Data, +t: R.Trie<V>, +p: Route, +h: Bool, +l: Bool, +n: U32, +v: V, routed: Routed(fuel, p, h, l, n)) ->
    {R.trie.put(V, fuel, t, h, l, n, v) == put(V, p, t, v) : R.Trie<V>}:
  match fuel:
    case 0n:
      match routed:
    case 1n+f:
      match t p:
        case R.TTip{} Root{}:
          %Equal.sym(Bool, h, True{}, routed) : {R.trie.put(V, 1n+f, R.TTip{}, _, l, n, v) == put(V, Root{}, R.TTip{}, v) : R.Trie<V>}
          {==}
        case R.TNode{+x, +lo, +hi} Root{}:
          %Equal.sym(Bool, h, True{}, routed) : {R.trie.put(V, 1n+f, R.TNode{x, lo, hi}, _, l, n, v) == put(V, Root{}, R.TNode{x, lo, hi}, v) : R.Trie<V>}
          {==}
        case R.TTip{} Low{+tail}:
          (branch, (side, rest)) = routed
          %Equal.sym(Bool, h, False{}, branch) : {R.trie.put(V, 1n+f, R.TTip{}, _, l, n, v) == put(V, Low{tail}, R.TTip{}, v) : R.Trie<V>}
          %Equal.sym(Bool, l, True{}, side) : {R.trie.put(V, 1n+f, R.TTip{}, False{}, _, n, v) == put(V, Low{tail}, R.TTip{}, v) : R.Trie<V>}
          +q = U32.shr(n)
          %write(f, V, R.TTip{}, tail, here(q), left(q), q, v, rest) : {R.TNode{None{}, R.trie.put(V, f, R.TTip{}, here(q), left(q), q, v), R.TTip{}} == R.TNode{None{}, _, R.TTip{}} : R.Trie<V>}
          {==}
        case R.TTip{} High{+tail}:
          (branch, (side, rest)) = routed
          %Equal.sym(Bool, h, False{}, branch) : {R.trie.put(V, 1n+f, R.TTip{}, _, l, n, v) == put(V, High{tail}, R.TTip{}, v) : R.Trie<V>}
          %Equal.sym(Bool, l, False{}, side) : {R.trie.put(V, 1n+f, R.TTip{}, False{}, _, n, v) == put(V, High{tail}, R.TTip{}, v) : R.Trie<V>}
          +q = U32.shr(n)
          %write(f, V, R.TTip{}, tail, here(q), left(q), q, v, rest) : {R.TNode{None{}, R.TTip{}, R.trie.put(V, f, R.TTip{}, here(q), left(q), q, v)} == R.TNode{None{}, R.TTip{}, _} : R.Trie<V>}
          {==}
        case R.TNode{+x, +lo, +hi} Low{+tail}:
          (branch, (side, rest)) = routed
          %Equal.sym(Bool, h, False{}, branch) : {R.trie.put(V, 1n+f, R.TNode{x, lo, hi}, _, l, n, v) == put(V, Low{tail}, R.TNode{x, lo, hi}, v) : R.Trie<V>}
          %Equal.sym(Bool, l, True{}, side) : {R.trie.put(V, 1n+f, R.TNode{x, lo, hi}, False{}, _, n, v) == put(V, Low{tail}, R.TNode{x, lo, hi}, v) : R.Trie<V>}
          +q = U32.shr(n)
          %write(f, V, lo, tail, here(q), left(q), q, v, rest) : {R.TNode{x, R.trie.put(V, f, lo, here(q), left(q), q, v), hi} == R.TNode{x, _, hi} : R.Trie<V>}
          {==}
        case R.TNode{+x, +lo, +hi} High{+tail}:
          (branch, (side, rest)) = routed
          %Equal.sym(Bool, h, False{}, branch) : {R.trie.put(V, 1n+f, R.TNode{x, lo, hi}, _, l, n, v) == put(V, High{tail}, R.TNode{x, lo, hi}, v) : R.Trie<V>}
          %Equal.sym(Bool, l, False{}, side) : {R.trie.put(V, 1n+f, R.TNode{x, lo, hi}, False{}, _, n, v) == put(V, High{tail}, R.TNode{x, lo, hi}, v) : R.Trie<V>}
          +q = U32.shr(n)
          %write(f, V, hi, tail, here(q), left(q), q, v, rest) : {R.TNode{x, lo, R.trie.put(V, f, hi, here(q), left(q), q, v)} == R.TNode{x, lo, _} : R.Trie<V>}
          {==}

def same(p: Route, q: Route) -> Bool:
  match p q:
    case Root{} Root{}:
      True{}
    case Low{a} Low{b}:
      same(a, b)
    case High{a} High{b}:
      same(a, b)
    case _ _:
      False{}

def read.after(-V: Data, +p: Route, +q: Route, +t: R.Trie<V>, +v: V) ->
    {get(V, put(V, p, t, v), q) == Bool.pick(Maybe<&2, V>, same(p, q), Some{v}, get(V, t, q)) : Maybe<&2, V>}:
  match p q t:
    case Root{} Root{} R.TTip{}:
      {==}
    case Root{} Root{} R.TNode{_, _, _}:
      {==}
    case Root{} Low{_} R.TTip{}:
      {==}
    case Root{} Low{_} R.TNode{_, _, _}:
      {==}
    case Root{} High{_} R.TTip{}:
      {==}
    case Root{} High{_} R.TNode{_, _, _}:
      {==}
    case Low{_} Root{} R.TTip{}:
      {==}
    case Low{_} Root{} R.TNode{_, _, _}:
      {==}
    case Low{a} Low{b} R.TTip{}:
      read.after(V, a, b, R.TTip{}, v)
    case Low{a} Low{b} R.TNode{_, lo, _}:
      read.after(V, a, b, lo, v)
    case Low{_} High{_} R.TTip{}:
      {==}
    case Low{_} High{_} R.TNode{_, _, _}:
      {==}
    case High{_} Root{} R.TTip{}:
      {==}
    case High{_} Root{} R.TNode{_, _, _}:
      {==}
    case High{_} Low{_} R.TTip{}:
      {==}
    case High{_} Low{_} R.TNode{_, _, _}:
      {==}
    case High{a} High{b} R.TTip{}:
      read.after(V, a, b, R.TTip{}, v)
    case High{a} High{b} R.TNode{_, _, hi}:
      read.after(V, a, b, hi, v)

def Key(+k: U32, +p: Route) -> Data:
  +n = (k + 1 : U32)
  Routed(32n, p, here(n), left(n), n)

def lookup(-V: Data, +t: R.Trie<V>, +k: U32, +p: Route, key: Key(k, p)) ->
    {R.trie.at(V, t, k) == get(V, t, p) : Maybe<&2, V>}:
  +n = (k + 1 : U32)
  read(32n, V, t, p, here(n), left(n), n, key)

def update(-V: Data, +t: R.Trie<V>, +k: U32, +p: Route, +v: V, key: Key(k, p)) ->
    {R.trie.set(V, t, k, v) == put(V, p, t, v) : R.Trie<V>}:
  +n = (k + 1 : U32)
  write(32n, V, t, p, here(n), left(n), n, v, key)

# Updating a key changes exactly that route's lookup, including at a missing subtree.
def lookup.update(-V: Data, +t: R.Trie<V>, +i: U32, +j: U32, +p: Route, +q: Route, +v: V, writeKey: Key(i, p), +readKey: Key(j, q)) ->
    {R.trie.at(V, R.trie.set(V, t, i, v), j) == Bool.pick(Maybe<&2, V>, same(p, q), Some{v}, R.trie.at(V, t, j)) : Maybe<&2, V>}:
  %Equal.sym(R.Trie<V>, R.trie.set(V, t, i, v), put(V, p, t, v), update(V, t, i, p, v, writeKey)) :
    {R.trie.at(V, _, j) == Bool.pick(Maybe<&2, V>, same(p, q), Some{v}, R.trie.at(V, t, j)) : Maybe<&2, V>}
  %Equal.sym(Maybe<&2, V>, R.trie.at(V, put(V, p, t, v), j), get(V, put(V, p, t, v), q), lookup(V, put(V, p, t, v), j, q, readKey)) :
    {_ == Bool.pick(Maybe<&2, V>, same(p, q), Some{v}, R.trie.at(V, t, j)) : Maybe<&2, V>}
  %Equal.sym(Maybe<&2, V>, R.trie.at(V, t, j), get(V, t, q), lookup(V, t, j, q, readKey)) :
    {get(V, put(V, p, t, v), q) == Bool.pick(Maybe<&2, V>, same(p, q), Some{v}, _) : Maybe<&2, V>}
  read.after(V, p, q, t, v)

def unpad(d: Nat, w: Word(1n+d)) -> Word(d):
  match d:
    case 0n:
      WNil{}
    case 1n+f:
      match w:
        case WCon{b, t}:
          WCon{b, unpad(f, t)}

def unpad.pad(d: Nat, +w: Word(d)) -> {unpad(d, Word.shr.pad(d, w)) == w : Word(d)}:
  match d:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+f:
      match w:
        case WCon{+b, +t}:
          %unpad.pad(f, t) : {WCon{b, unpad(f, Word.shr.pad(f, t))} == WCon{b, _} : Word(1n+f)}
          {==}

def low.false(+w: Word(31n)) -> {left(U32{WCon{False{}, w}}) == True{} : Bool}:
  %Equal.sym(Word(31n), Word.and(31n, w, Word.zero(31n)), Word.zero(31n), Bits.masked(31n, w)) :
    {U32.is_zero(U32{WCon{False{}, _}}) == True{} : Bool}
  {==}

def low.true(+w: Word(31n)) -> {left(U32{WCon{True{}, w}}) == False{} : Bool}:
  %Equal.sym(Word(31n), Word.and(31n, w, Word.zero(31n)), Word.zero(31n), Bits.masked(31n, w)) :
    {U32.is_zero(U32{WCon{True{}, _}}) == False{} : Bool}
  {==}

def tail.equal(+a: Word(31n), +b: Word(31n), shift: {U32{Word.shr.pad(31n, a)} == U32{Word.shr.pad(31n, b)} : U32}) ->
    {a == b : Word(31n)}:
  +pa = unpad(31n, Word.shr.pad(31n, a))
  +pb = unpad(31n, Word.shr.pad(31n, b))
  Equal.trans(Word(31n), a, pa, b, Equal.sym(Word(31n), pa, a, unpad.pad(31n, a)),
    Equal.trans(Word(31n), pa, pb, b,
      Equal.cong(U32, Word(31n), w => unpad(31n, Bits.word(w)), U32{Word.shr.pad(31n, a)}, U32{Word.shr.pad(31n, b)}, shift),
      unpad.pad(31n, b)))

def low.shift(+a: U32, +b: U32, low: {left(a) == left(b) : Bool}, shift: {U32.shr(a) == U32.shr(b) : U32}) -> {a == b : U32}:
  match a b:
    case U32{WCon{False{}, +x}} U32{WCon{False{}, +y}}:
      Equal.cong(Word(31n), U32, w => U32{WCon{False{}, w}}, x, y, tail.equal(x, y, shift))
    case U32{WCon{True{}, +x}} U32{WCon{True{}, +y}}:
      Equal.cong(Word(31n), U32, w => U32{WCon{True{}, w}}, x, y, tail.equal(x, y, shift))
    case U32{WCon{False{}, +x}} U32{WCon{True{}, +y}}:
      +p : U32 = U32{WCon{False{}, x}}
      +q : U32 = U32{WCon{True{}, y}}
      Empty.absurd({p == q : U32}, B.false_ne_true()(Equal.trans(Bool, False{}, left(p), True{},
        Equal.trans(Bool, False{}, left(q), left(p), Equal.sym(Bool, left(q), False{}, low.true(y)), Equal.sym(Bool, left(p), left(q), low)), low.false(x))))
    case U32{WCon{True{}, +x}} U32{WCon{False{}, +y}}:
      +p : U32 = U32{WCon{True{}, x}}
      +q : U32 = U32{WCon{False{}, y}}
      Empty.absurd({p == q : U32}, B.false_ne_true()(Equal.trans(Bool, False{}, left(q), True{},
        Equal.trans(Bool, False{}, left(p), left(q), Equal.sym(Bool, left(p), False{}, low.true(x)), low), low.false(y))))

def route.inj(fuel: Nat, +p: Route, +a: U32, +b: U32, x: Routed(fuel, p, here(a), left(a), a),
    y: Routed(fuel, p, here(b), left(b), b)) -> {a == b : U32}:
  match fuel:
    case 0n:
      match x:
    case 1n+f:
      match p:
        case Root{}:
          Equal.trans(U32, a, 1, b, WordProof.eq.word(a, 1, x), Equal.sym(U32, b, 1, WordProof.eq.word(b, 1, y)))
        case Low{tail}:
          (_, (al, ar)) = x
          (_, (bl, br)) = y
          low.shift(a, b, Equal.trans(Bool, left(a), True{}, left(b), al, Equal.sym(Bool, left(b), True{}, bl)),
            route.inj(f, tail, U32.shr(a), U32.shr(b), ar, br))
        case High{tail}:
          (_, (al, ar)) = x
          (_, (bl, br)) = y
          low.shift(a, b, Equal.trans(Bool, left(a), False{}, left(b), al, Equal.sym(Bool, left(b), False{}, bl)),
            route.inj(f, tail, U32.shr(a), U32.shr(b), ar, br))

def conflict(+b: Bool, f: {b == False{} : Bool}, t: {b == True{} : Bool}) -> Empty:
  B.false_ne_true()(Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, f), t))

def route.same(fuel: Nat, +p: Route, +q: Route, +n: U32, x: Routed(fuel, p, here(n), left(n), n),
    y: Routed(fuel, q, here(n), left(n), n)) -> {same(p, q) == True{} : Bool}:
  match fuel:
    case 0n:
      match x:
    case 1n+f:
      match p q:
        case Root{} Root{}:
          {==}
        case Root{} Low{_}:
          (b, _) = y
          Empty.absurd({False{} == True{} : Bool}, conflict(here(n), b, x))
        case Root{} High{_}:
          (b, _) = y
          Empty.absurd({False{} == True{} : Bool}, conflict(here(n), b, x))
        case Low{_} Root{}:
          (a, _) = x
          Empty.absurd({False{} == True{} : Bool}, conflict(here(n), a, y))
        case High{_} Root{}:
          (a, _) = x
          Empty.absurd({False{} == True{} : Bool}, conflict(here(n), a, y))
        case Low{a} Low{b}:
          (_, (_, xs)) = x
          (_, (_, ys)) = y
          route.same(f, a, b, U32.shr(n), xs, ys)
        case High{a} High{b}:
          (_, (_, xs)) = x
          (_, (_, ys)) = y
          route.same(f, a, b, U32.shr(n), xs, ys)
        case Low{_} High{_}:
          (_, (a, _)) = x
          (_, (b, _)) = y
          Empty.absurd({False{} == True{} : Bool}, conflict(left(n), b, a))
        case High{_} Low{_}:
          (_, (a, _)) = x
          (_, (b, _)) = y
          Empty.absurd({False{} == True{} : Bool}, conflict(left(n), a, b))

def same.sound(+p: Route, +q: Route, h: {same(p, q) == True{} : Bool}) -> {p == q : Route}:
  match p q:
    case Root{} Root{}:
      {==}
    case Low{+a} Low{+b}:
      Equal.cong(Route, Route, r => Low{r}, a, b, same.sound(a, b, h))
    case High{+a} High{+b}:
      Equal.cong(Route, Route, r => High{r}, a, b, same.sound(a, b, h))
    case Root{} Low{b}:
      Empty.absurd({Root{} == Low{b} : Route}, B.false_ne_true()(h))
    case Root{} High{b}:
      Empty.absurd({Root{} == High{b} : Route}, B.false_ne_true()(h))
    case Low{a} Root{}:
      Empty.absurd({Low{a} == Root{} : Route}, B.false_ne_true()(h))
    case Low{a} High{b}:
      Empty.absurd({Low{a} == High{b} : Route}, B.false_ne_true()(h))
    case High{a} Root{}:
      Empty.absurd({High{a} == Root{} : Route}, B.false_ne_true()(h))
    case High{a} Low{b}:
      Empty.absurd({High{a} == Low{b} : Route}, B.false_ne_true()(h))

def BelowTop(+k: U32) -> Type:
  {k != 4294967295 : U32}

def dec(d: Nat, w: Word(d)) -> Word(d):
  match d:
    case 0n:
      WNil{}
    case 1n+f:
      match w:
        case WCon{True{}, t}:
          WCon{False{}, t}
        case WCon{False{}, t}:
          WCon{True{}, dec(f, t)}

def dec.inc(d: Nat, +w: Word(d)) -> {dec(d, Word.inc(d, w)) == w : Word(d)}:
  match d:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+f:
      match w:
        case WCon{False{}, _}:
          {==}
        case WCon{True{}, +t}:
          %dec.inc(f, t) : {WCon{True{}, dec(f, Word.inc(f, t))} == WCon{True{}, _} : Word(1n+f)}
          {==}

def previous(n: U32) -> U32:
  match n:
    case U32{w}:
      U32{dec(32n, w)}

def previous.inc(+n: U32) -> {previous(U32.inc(n)) == n : U32}:
  match n:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x}, dec(32n, Word.inc(32n, w)), w, dec.inc(32n, w))

def previous.add(+n: U32) -> {previous((n + 1 : U32)) == n : U32}:
  %Equal.sym(U32, (n + 1 : U32), U32.inc(n), L.u32_add_one(n)) : {previous(_) == n : U32}
  previous.inc(n)

def added.inj(+i: U32, +j: U32, ij: {(i + 1 : U32) == (j + 1 : U32) : U32}) -> {i == j : U32}:
  +a = (i + 1 : U32)
  +b = (j + 1 : U32)
  Equal.trans(U32, i, previous(a), j, Equal.sym(U32, previous(a), i, previous.add(i)),
    Equal.trans(U32, previous(a), previous(b), j, Equal.cong(U32, U32, previous, a, b, ij), previous.add(j)))

def route.key.eq(ka: Bool, kb: Bool, +i: U32, +j: U32, +p: Route, +q: Route, +x: Key(i, p), +y: Key(j, q),
    ij: {U32.is_eq(i, j) == ka : Bool}, pq: {same(p, q) == kb : Bool}) -> {ka == kb : Bool}:
  match ka kb:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      ji = Equal.sym(U32, i, j, WordProof.eq.word(i, j, ij))
      yi : Key(i, q) = (%ji : Key(_, q); y)
      Empty.absurd({True{} == False{} : Bool}, conflict(same(p, q), pq, route.same(32n, p, q, (i + 1 : U32), x, yi)))
    case False{} True{}:
      qp : {q == p : Route} = Equal.sym(Route, p, q, same.sound(p, q, pq))
      yp : Key(j, p) = (%qp : Key(j, _); y)
      add = route.inj(32n, p, (i + 1 : U32), (j + 1 : U32), x, yp)
      ji = Equal.sym(U32, i, j, added.inj(i, j, add))
      eq = Equal.trans(Bool, U32.is_eq(i, j), U32.is_eq(i, i), True{},
        Equal.cong(U32, Bool, n => U32.is_eq(i, n), j, i, ji),
        Equal.trans(Bool, U32.is_eq(i, i), Nat.is_eq(U32.to_nat(i), U32.to_nat(i)), True{}, L.u32_is_eq_nat(i, i), N.is_eq_refl(U32.to_nat(i))))
      Empty.absurd({False{} == True{} : Bool}, conflict(U32.is_eq(i, j), ij, eq))

def Fits(d: Nat, f: Nat, w: Word(d)) -> Data:
  match d:
    case 0n:
      Unit
    case 1n+e:
      match f:
        case 0n:
          {w == Word.zero(1n+e) : Word(1n+e)}
        case 1n+g:
          match w:
            case WCon{_, t}:
              Fits(e, g, t)

def fits.full(d: Nat, w: Word(d)) -> Fits(d, d, w):
  match d:
    case 0n:
      Unit{}
    case 1n+e:
      match w:
        case WCon{_, t}:
          fits.full(e, t)

def fits.pad(d: Nat, f: Nat, +w: Word(d), fit: Fits(d, f, w)) -> Fits(1n+d, f, Word.shr.pad(d, w)):
  match d:
    case 0n:
      match f:
        case 0n:
          match w:
            case WNil{}:
              {==}
        case 1n+_:
          Unit{}
    case 1n+e:
      match f:
        case 0n:
          Equal.trans(Word(2n+e), Word.shr.pad(1n+e, w), Word.shr.pad(1n+e, Word.zero(1n+e)), Word.zero(2n+e),
            Equal.cong(Word(1n+e), Word(2n+e), x => Word.shr.pad(1n+e, x), w, Word.zero(1n+e), fit), Field.pad_zero(1n+e))
        case 1n+g:
          match w:
            case WCon{_, t}:
              fits.pad(e, g, t, fit)

def fits.shift(+f: Nat, n: U32, fit: Fits(32n, 1n+f, Bits.word(n))) -> Fits(32n, f, Bits.word(U32.shr(n))):
  match n:
    case U32{WCon{_, t}}:
      fits.pad(31n, f, t, fit)

def shift.nonzero(l: Bool, +n: U32, side: {left(n) == l : Bool}, h: {here(n) == False{} : Bool},
    positive: {n != 0 : U32}, shift: {U32.shr(n) == 0 : U32}) -> Empty:
  match l:
    case True{}:
      positive(low.shift(n, 0, side, shift))
    case False{}:
      +n1 = low.shift(n, 1, side, shift)
      conflict(here(n), h, Equal.cong(U32, Bool, here, n, 1, n1))

def Witness(+f: Nat, +n: U32) -> Data:
  +Sigma<Route, p => Routed(f, p, here(n), left(n), n)>

def descend(l: Bool, +f: Nat, +n: U32, side: {left(n) == l : Bool}, h: {here(n) == False{} : Bool}, w: Witness(f, U32.shr(n))) ->
    Witness(1n+f, n):
  match l:
    case True{}:
      (p, key) = w
      (Low{p}, (h, (side, key)))
    case False{}:
      (p, key) = w
      (High{p}, (h, (side, key)))

def choose(h: Bool, +f: Nat, +n: U32, +eq: {here(n) == h : Bool}, next: {here(n) == False{} : Bool} -> Witness(f, U32.shr(n))) ->
    Witness(1n+f, n):
  match h:
    case True{}:
      (Root{}, eq)
    case False{}:
      descend(left(n), f, n, {==}, eq, next(eq))

def wrapped(+n: U32) -> {n == U32{Bits.word(n)} : U32}:
  match n:
    case U32{_}:
      {==}

def make(f: Nat, +n: U32, fit: Fits(32n, f, Bits.word(n)), positive: {n != 0 : U32}) -> Witness(f, n):
  match f:
    case 0n:
      Empty.absurd(Witness(0n, n), positive(
        Equal.trans(U32, n, U32{Bits.word(n)}, 0, wrapped(n),
          Equal.cong(Word(32n), U32, w => U32{w}, Bits.word(n), Word.zero(32n), fit))))
    case 1n+ +g:
      choose(here(n), g, n, {==}, +h =>
        make(g, U32.shr(n), fits.shift(g, n, fit), shift => shift.nonzero(left(n), n, {==}, h, positive, shift)))

def shifted.nonzero(+k: U32, fit: BelowTop(k), zero: {(k + 1 : U32) == 0 : U32}) -> Empty:
  +n = (k + 1 : U32)
  fit(Equal.trans(U32, k, previous(n), 4294967295, Equal.sym(U32, previous(n), k, previous.add(k)),
    Equal.cong(U32, U32, previous, n, 0, zero)))

def make.key(+k: U32, fit: BelowTop(k)) -> +Sigma<Route, p => Key(k, p)>:
  +n = (k + 1 : U32)
  make(32n, n, fits.full(32n, Bits.word(n)), zero => shifted.nonzero(k, fit, zero))

def lookup.certified(-V: Data, +t: R.Trie<V>, +i: U32, +j: U32, +v: V,
    wi: +Sigma<Route, p => Key(i, p)>, wj: +Sigma<Route, q => Key(j, q)>) ->
    {R.trie.at(V, R.trie.set(V, t, i, v), j) == Bool.pick(Maybe<&2, V>, U32.is_eq(i, j), Some{v}, R.trie.at(V, t, j)) : Maybe<&2, V>}:
  (+p, +ki) = wi
  (+q, +kj) = wj
  +sameKey = route.key.eq(U32.is_eq(i, j), same(p, q), i, j, p, q, ki, kj, {==}, {==})
  %Equal.sym(Bool, U32.is_eq(i, j), same(p, q), sameKey) :
    {R.trie.at(V, R.trie.set(V, t, i, v), j) == Bool.pick(Maybe<&2, V>, _, Some{v}, R.trie.at(V, t, j)) : Maybe<&2, V>}
  lookup.update(V, t, i, j, p, q, v, ki, kj)

# A write changes only its key. The all-ones PC is not a valid key because
# the runtime addresses the trie with PC + 1.
def lookup.set(-V: Data, +t: R.Trie<V>, +i: U32, +j: U32, +v: V, fi: BelowTop(i), fj: BelowTop(j)) ->
    {R.trie.at(V, R.trie.set(V, t, i, v), j) == Bool.pick(Maybe<&2, V>, U32.is_eq(i, j), Some{v}, R.trie.at(V, t, j)) : Maybe<&2, V>}:
  lookup.certified(V, t, i, j, v, make.key(i, fi), make.key(j, fj))
