import Base
import ./pure.bend as Http
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes

# The first wire blank line is exactly at the end of this header block.
def ends(+s: String, +w: U32, complete: Bool) -> Bool:
  match s complete:
    case SNil{} _:
      complete
    case SCon{h, t} True{}:
      False{}
    case SCon{Chr{c}, t} False{}:
      +next = (w * 256 + c : U32)
      ends(t, next, U32.is_eq(next, 218762506))

def impossible(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def absurd(-T: Type, e: Empty) -> T:
  match e:

def no(e: {False{} == True{} : Bool}) -> Empty:
  %e : impossible(_)
  Unit{}

def take.zero(+s: String) -> {String.take(s, 0n) == "" : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

def split.go(+head: String, +n: U32, +w: U32, +clean: U32, +complete: Bool, +suffix: String,
    ok: {ends(head, w, complete) == True{} : Bool}) ->
    {Http.cut.head(head ++ suffix, complete, n, w, clean, False{}) ==
      (Bytes.count(head, n), suffix, True{}) : U32 & String & Bool}:
  match head complete:
    case SNil{} True{}:
      match suffix:
        case SNil{}:
          {==}
        case SCon{Chr{a1}, t1}:
          {==}
    case SNil{} False{}:
      absurd({Http.cut.head(suffix, False{}, n, w, clean, False{}) ==
        (n, suffix, True{}) : U32 & String & Bool}, no(ok))
    case SCon{h, t} True{}:
      absurd({Http.cut.head(SCon{h, t} ++ suffix, True{}, n, w, clean, False{}) ==
        (Bytes.count(SCon{h, t}, n), suffix, True{}) : U32 & String & Bool}, no(ok))
    case SCon{Chr{+c}, t} False{}:
      +next = (w * 256 + c : U32)
      split.go(t, (n + 1 : U32), next,
        Bool.pick(U32, U32.is_lt(c, 256), (clean * 256 + c : U32), 0), U32.is_eq(next, 218762506), suffix, ok)

def split(+head: String, +suffix: String, h: {ends(head, 0, False{}) == True{} : Bool}) ->
    {Http.cut.head(head ++ suffix, False{}, 0, 0, 0, False{}) ==
      (Bytes.count(head, 0), suffix, True{}) : U32 & String & Bool}:
  split.go(head, 0, 0, 0, False{}, suffix, h)

# The packed prefix agrees word for word with packing the head by itself.
def pack.go(+head: String, -a: Array<U32>, +i: U32, +word: U32, +w: U32, +complete: Bool, +suffix: String,
    ok: {ends(head, w, complete) == True{} : Bool}) ->
    {Http.pack.head(head ++ suffix, complete, a, i, word, w) == Bytes.from.go(head, a, i, word) : Array<U32>}:
  match head complete:
    case SNil{} True{}:
      match suffix:
        case SNil{}:
          {==}
        case SCon{Chr{a1}, t1}:
          {==}
    case SNil{} False{}:
      absurd({Http.pack.head(suffix, False{}, a, i, word, w) == Bytes.from.go("", a, i, word) : Array<U32>}, no(ok))
    case SCon{h, t} True{}:
      absurd({Http.pack.head(SCon{h, t} ++ suffix, True{}, a, i, word, w) ==
        Bytes.from.go(SCon{h, t}, a, i, word) : Array<U32>}, no(ok))
    case SCon{Chr{+c}, t} False{}:
      +next = (w * 256 + c : U32)
      +v = ((word >> 8n) .|. (Bytes.b8(c) << 24n) : U32)
      +full = U32.is_eq((i .&. 3 : U32), 3)
      pack.go(t, Bytes.flush(full, a, (i >> 2n : U32), v), (i + 1 : U32),
        Bool.pick(U32, full, 0, v), next, U32.is_eq(next, 218762506), suffix, ok)

def pack(+head: String, +suffix: String, h: {ends(head, 0, False{}) == True{} : Bool}) ->
    {Http.packed.head(head ++ suffix, Bytes.count(head, 0)) == Bytes.from_string(head) : Bytes.Bytes}:
  +n = Bytes.count(head, 0)
  Equal.cong(Array<U32>, Bytes.Bytes, a => Bytes.Bytes{n, a},
    Http.pack.head(head ++ suffix, False{}, Bytes.alloc(n), 0, 0, 0), Bytes.from.go(head, Bytes.alloc(n), 0, 0),
    pack.go(head, Bytes.alloc(n), 0, 0, 0, False{}, suffix, h))
