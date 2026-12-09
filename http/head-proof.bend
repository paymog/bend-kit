import Base
import ./pure.bend as Http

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

def append_count(+n: Nat, +k: Nat) -> {Nat.add(n, 1n+k) == 1n+Nat.add(n, k) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, a => 1n+a, Nat.add(p, 1n+k), 1n+Nat.add(p, k), append_count(p, k))

def split.present(+suffix: String, +raw: String, +off: Nat, +w: U32) ->
    {Http.split_at_blank.flag.go(raw, suffix, off, w, True{}) == (String.take(raw, off), suffix, True{}) : String & String & Bool}:
  match suffix:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      {==}

def split.go(+head: String, +suffix: String, +raw: String, +off: Nat, +w: U32, +complete: Bool,
    ok: {ends(head, w, complete) == True{} : Bool}) ->
    {Http.split_at_blank.flag.go(raw, head ++ suffix, off, w, complete) ==
      (String.take(raw, Nat.add(String.length(head), off)), suffix, True{}) : String & String & Bool}:
  match head complete:
    case SNil{} True{}:
      split.present(suffix, raw, off, w)
    case SNil{} False{}:
      absurd({Http.split_at_blank.flag.go(raw, suffix, off, w, False{}) ==
        (String.take(raw, off), suffix, True{}) : String & String & Bool}, no(ok))
    case SCon{h, t} True{}:
      absurd({Http.split_at_blank.flag.go(raw, SCon{h, t} ++ suffix, off, w, True{}) ==
        (String.take(raw, 1n+Nat.add(String.length(t), off)), suffix, True{}) : String & String & Bool}, no(ok))
    case SCon{Chr{c}, t} False{}:
      +next = (w * 256 + c : U32)
      %append_count(String.length(t), off) :
        {Http.split_at_blank.flag.go(raw, t ++ suffix, 1n+off, next, U32.is_eq(next, 218762506)) ==
          (String.take(raw, _), suffix, True{}) : String & String & Bool}
      split.go(t, suffix, raw, 1n+off, next, U32.is_eq(next, 218762506), ok)

def length_zero(+n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, a => 1n+a, Nat.add(p, 0n), p, length_zero(p))

def take.zero(+s: String) -> {String.take(s, 0n) == "" : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

def take.prefix(+head: String, +suffix: String) -> {String.take(head ++ suffix, String.length(head)) == head : String}:
  match head:
    case SNil{}:
      take.zero(suffix)
    case SCon{h, t}:
      Equal.cong(String, String, s => SCon{h, s}, String.take(t ++ suffix, String.length(t)), t, take.prefix(t, suffix))

def split(+head: String, +suffix: String, h: {ends(head, 0, False{}) == True{} : Bool}) ->
    {Http.split_at_blank.flag.go(head ++ suffix, head ++ suffix, 0n, 0, False{}) ==
      (head, suffix, True{}) : String & String & Bool}:
  %take.prefix(head, suffix) :
    {Http.split_at_blank.flag.go(head ++ suffix, head ++ suffix, 0n, 0, False{}) == (_, suffix, True{}) : String & String & Bool}
  %length_zero(String.length(head)) :
    {Http.split_at_blank.flag.go(head ++ suffix, head ++ suffix, 0n, 0, False{}) == (String.take(head ++ suffix, _), suffix, True{}) : String & String & Bool}
  split.go(head, suffix, head ++ suffix, 0n, 0, False{}, h)
