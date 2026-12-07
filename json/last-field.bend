import Base
import ./json.bend as Json
import ../lemmas/array.bend as ArrayModel
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def found(r: Bytes.Bytes & Bytes.Bytes & Bool) -> Bool:
  (a, b, same) = r
  same

def hit(k: Bytes.Bytes, key: Bytes.Bytes, v: Json.Val, old: Maybe<&1, Json.Val>) -> Maybe<&1, Json.Val>:
  Bool.pick(Maybe<&1, Json.Val>, found(Bytes.eq(k, key)), Some{v}, old)

def or_else(r: Maybe<&1, Json.Val>, old: Maybe<&1, Json.Val>) -> Maybe<&1, Json.Val>:
  match r:
    case Some{v}:
      Some{v}
    case None{}:
      old

def last(kvs: List<&1, Bytes.Bytes & Json.Val>, +key: String) -> Maybe<&1, Json.Val>:
  match kvs:
    case Nil{}:
      None{}
    case (k, v) <> tail:
      or_else(last(tail, key), hit(k, Json.utf8(key), v, None{}))

def right_array(r: Array<U32> & Array<U32> & Bool) -> Array<U32>:
  (x, y, same) = r
  y

def eq.go.keeps(n: Nat, same: Bool, +x: ArrayModel.Tree<U32>, +y: ArrayModel.Tree<U32>, +v: U32, +w: U32, +i: U32) -> {ArrayModel.reify(U32, y) == right_array(Bytes.eq.go(n, same, (ArrayModel.reify(U32, x), v), (ArrayModel.reify(U32, y), w), i)) : Array<U32>}:
  match n same:
    case 0n _:
      {==}
    case 1n+p False{}:
      {==}
    case 1n+p True{}:
      +j = U32.add(i, 1)
      %ArrayModel.tree_get(U32, x, j) : {ArrayModel.reify(U32, y) == right_array(Bytes.eq.go(p, U32.is_eq(v, w), _, Array.get(U32, ArrayModel.reify(U32, y), j), j)) : Array<U32>}
      %ArrayModel.tree_get(U32, y, j) : {ArrayModel.reify(U32, y) == right_array(Bytes.eq.go(p, U32.is_eq(v, w), (ArrayModel.reify(U32, x), ArrayModel.read(U32, x, j)), _, j)) : Array<U32>}
      eq.go.keeps(p, U32.is_eq(v, w), x, y, ArrayModel.read(U32, x, j), ArrayModel.read(U32, y, j), j)

def right_key(r: Bytes.Bytes & Bytes.Bytes & Bool) -> Bytes.Bytes:
  (x, y, same) = r
  y

def eq.fin.keeps(r: Array<U32> & Array<U32> & Bool, +la: U32, +lb: U32) -> {Bytes.Bytes{lb, right_array(r)} == right_key(Bytes.eq.fin(la, lb, r)) : Bytes.Bytes}:
  match r:
    case Tuple{x, Tuple{y, same}}:
      {==}

def eq.len.keeps(same: Bool, +la: U32, +lb: U32, +x: ArrayModel.Tree<U32>, +y: ArrayModel.Tree<U32>) -> {Bytes.Bytes{lb, ArrayModel.reify(U32, y)} == right_key(Bytes.eq.len(same, la, ArrayModel.reify(U32, x), lb, ArrayModel.reify(U32, y))) : Bytes.Bytes}:
  match same:
    case False{}:
      {==}
    case True{}:
      +r = ArrayModel.read(U32, x, 0)
      +s = ArrayModel.read(U32, y, 0)
      +q = U32.to_nat(Bytes.words(la))
      %ArrayModel.tree_get(U32, x, 0) : {Bytes.Bytes{lb, ArrayModel.reify(U32, y)} == right_key(Bytes.eq.fin(la, lb, Bytes.eq.go(q, True{}, _, Array.get(U32, ArrayModel.reify(U32, y), 0), 0))) : Bytes.Bytes}
      %ArrayModel.tree_get(U32, y, 0) : {Bytes.Bytes{lb, ArrayModel.reify(U32, y)} == right_key(Bytes.eq.fin(la, lb, Bytes.eq.go(q, True{}, (ArrayModel.reify(U32, x), r), _, 0))) : Bytes.Bytes}
      %eq.fin.keeps(Bytes.eq.go(q, True{}, (ArrayModel.reify(U32, x), r), (ArrayModel.reify(U32, y), s), 0), la, lb) : {Bytes.Bytes{lb, ArrayModel.reify(U32, y)} == _ : Bytes.Bytes}
      %eq.go.keeps(q, True{}, x, y, r, s, 0) : {Bytes.Bytes{lb, ArrayModel.reify(U32, y)} == Bytes.Bytes{lb, _} : Bytes.Bytes}
      {==}

def pick.pair(-v: Json.Val, -old: Maybe<&1, Json.Val>, r: Bytes.Bytes & Bytes.Bytes & Bool) -> {(right_key(r), Bool.pick(Maybe<&1, Json.Val>, found(r), Some{v}, old)) == Json.get.pick(v, old, r) : Bytes.Bytes & Maybe<&1, Json.Val>}:
  match r:
    case Tuple{a, Tuple{b, same}}:
      {==}

def key.of(+n: U32, +t: ArrayModel.Tree<U32>) -> Bytes.Bytes:
  Bytes.Bytes{n, ArrayModel.reify(U32, t)}

def Hit(-k: Bytes.Bytes, -key: Bytes.Bytes, -v: Json.Val, -same: Bool) -> Type:
  @-old: Maybe<&1, Json.Val> -> {(key, Bool.pick(Maybe<&1, Json.Val>, same, Some{v}, old)) == Json.get.step(k, v, (key, old)) : Bytes.Bytes & Maybe<&1, Json.Val>}

def step.pair(+la: U32, +xa: ArrayModel.Tree<U32>, +lb: U32, +ya: ArrayModel.Tree<U32>, -v: Json.Val, -old: Maybe<&1, Json.Val>) -> {(key.of(lb, ya), hit(key.of(la, xa), key.of(lb, ya), v, old)) == Json.get.step(key.of(la, xa), v, (key.of(lb, ya), old)) : Bytes.Bytes & Maybe<&1, Json.Val>}:
  %pick.pair(v, old, Bytes.eq(key.of(la, xa), key.of(lb, ya))) : {(key.of(lb, ya), hit(key.of(la, xa), key.of(lb, ya), v, old)) == _ : Bytes.Bytes & Maybe<&1, Json.Val>}
  %eq.len.keeps(U32.is_eq(la, lb), la, lb, xa, ya) : {(key.of(lb, ya), hit(key.of(la, xa), key.of(lb, ya), v, old)) == (_, hit(key.of(la, xa), key.of(lb, ya), v, old)) : Bytes.Bytes & Maybe<&1, Json.Val>}
  {==}

def Lookup(-kvs: List<&1, Bytes.Bytes & Json.Val>, -key: String) -> Type:
  &m: Maybe<&1, Json.Val> -> {m == last(kvs, key) : Maybe<&1, Json.Val>} & (@-old: Maybe<&1, Json.Val> -> {or_else(m, old) == Json.get.go(kvs, (Json.utf8(key), old)) : Maybe<&1, Json.Val>})

def get.agrees.cons(m: Maybe<&1, Json.Val>, same: Bool, -k: Bytes.Bytes, v: Json.Val, -tail: List<&1, Bytes.Bytes & Json.Val>, +key: String, em: {m == last(tail, key) : Maybe<&1, Json.Val>}, es: {same == found(Bytes.eq(k, Json.utf8(key))) : Bool}, next: @-old: Maybe<&1, Json.Val> -> {or_else(m, old) == Json.get.go(tail, (Json.utf8(key), old)) : Maybe<&1, Json.Val>}, step: Hit(k, Json.utf8(key), v, same)) -> Lookup(Con{(k, v), tail}, key):
  match m same:
    case Some{w} b:
      (Some{w},
        (%em : {Some{w} == or_else(_, hit(k, Json.utf8(key), v, None{})) : Maybe<&1, Json.Val>}; {==}),
        (old =>
          %step(old) : {Some{w} == Json.get.go(tail, _) : Maybe<&1, Json.Val>}
          next(Bool.pick(Maybe<&1, Json.Val>, b, Some{v}, old))))
    case None{} False{}:
      (None{},
        (%em : {None{} == or_else(_, hit(k, Json.utf8(key), v, None{})) : Maybe<&1, Json.Val>};
         %es : {None{} == Bool.pick(Maybe<&1, Json.Val>, _, Some{v}, None{}) : Maybe<&1, Json.Val>}; {==}),
        (old =>
          %step(old) : {old == Json.get.go(tail, _) : Maybe<&1, Json.Val>}
          next(old)))
    case None{} True{}:
      (Some{v},
        (%em : {Some{v} == or_else(_, hit(k, Json.utf8(key), v, None{})) : Maybe<&1, Json.Val>};
         %es : {Some{v} == Bool.pick(Maybe<&1, Json.Val>, _, Some{v}, None{}) : Maybe<&1, Json.Val>}; {==}),
        (old =>
          %step(old) : {Some{v} == Json.get.go(tail, _) : Maybe<&1, Json.Val>}
          next(Some{v})))

def get.agrees.snap(-x: Array<U32>, -y: Array<U32>, +la: U32, +lb: U32, v: Json.Val, -tail: List<&1, Bytes.Bytes & Json.Val>, +key: String, ey: {Bytes.Bytes{lb, y} == Json.utf8(key) : Bytes.Bytes}, sx: ArrayModel.Snapshot(U32, x), sy: ArrayModel.Snapshot(U32, y), r: Lookup(tail, key)) -> Lookup(Con{(Bytes.Bytes{la, x}, v), tail}, key):
  match sx sy r:
    case Tuple{+xa, Tuple{ex, u}} Tuple{+ya, Tuple{eq, w}} Tuple{m, Tuple{em, next}}:
      %ex : Lookup(Con{(Bytes.Bytes{la, _}, v), tail}, key)
      +same = found(Bytes.eq(key.of(la, xa), key.of(lb, ya)))
      +ek = Equal.trans(Bytes.Bytes, key.of(lb, ya), Bytes.Bytes{lb, y}, Json.utf8(key), Equal.cong(Array<U32>, Bytes.Bytes, a => Bytes.Bytes{lb, a}, ArrayModel.reify(U32, ya), y, eq), ey)
      es = {(%ek : {same == found(Bytes.eq(key.of(la, xa), _)) : Bool}; {==}) : {same == found(Bytes.eq(key.of(la, xa), Json.utf8(key))) : Bool}}
      step = {(old => %ek : {(_, Bool.pick(Maybe<&1, Json.Val>, same, Some{v}, old)) == Json.get.step(key.of(la, xa), v, (_, old)) : Bytes.Bytes & Maybe<&1, Json.Val>}; step.pair(la, xa, lb, ya, v, old)) : Hit(key.of(la, xa), Json.utf8(key), v, same)}
      get.agrees.cons(m, same, key.of(la, xa), v, tail, key, em, es, next, step)

def get.agrees.key(k: Bytes.Bytes, b: Bytes.Bytes, v: Json.Val, -tail: List<&1, Bytes.Bytes & Json.Val>, +key: String, ey: {b == Json.utf8(key) : Bytes.Bytes}, r: Lookup(tail, key)) -> Lookup(Con{(k, v), tail}, key):
  match k b:
    case Bytes.Bytes{+la, x} Bytes.Bytes{+lb, y}:
      get.agrees.snap(x, y, la, lb, v, tail, key, ey, ArrayModel.snapshot(U32, x), ArrayModel.snapshot(U32, y), r)

def get.agrees(kvs: List<&1, Bytes.Bytes & Json.Val>, +key: String) -> Lookup(kvs, key):
  match kvs:
    case Nil{}:
      (None{}, {==}, old => {==})
    case (k, v) <> tail:
      get.agrees.key(k, Json.utf8(key), v, tail, key, {==}, get.agrees(tail, key))

def or_else.none(a: Maybe<&1, Json.Val>) -> {or_else(a, None{}) == a : Maybe<&1, Json.Val>}:
  match a:
    case None{}:
      {==}
    case Some{v}:
      {==}

def get.close(-kvs: List<&1, Bytes.Bytes & Json.Val>, +key: String, r: Lookup(kvs, key)) -> {Json.get(Json.Obj{kvs}, key) == last(kvs, key) : Maybe<&1, Json.Val>}:
  match r:
    case Tuple{m, Tuple{em, run}}:
      %em : {Json.get(Json.Obj{kvs}, key) == _ : Maybe<&1, Json.Val>}
      %run(None{}) : {_ == m : Maybe<&1, Json.Val>}
      or_else.none(m)

def get.last(kvs: List<&1, Bytes.Bytes & Json.Val>, +key: String) -> {Json.get(Json.Obj{kvs}, key) == last(kvs, key) : Maybe<&1, Json.Val>}:
  get.close(kvs, key, get.agrees(kvs, key))
