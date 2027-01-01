import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool
import bend-mathlib@0.8.0.0/list.bend as MList

# A cursor is a view of [pos, end) in one buffer. These list equalities keep the
# window bound at end when advancing, but let a fitting payload be read directly.
def take_length(k: Nat, +xs: List<&2, U32>, h: MNat.le(k, List.length(&2, U32, xs))) ->
    {List.length(&2, U32, List.take(&2, U32, xs, k)) == k : Nat}:
  match k xs:
    case 0n Nil{}: {==}
    case 0n Con{x, r}: {==}
    case 1n+p Nil{}:
      Empty.absurd({0n == 1n+p : Nat}, MBool.false_ne_true()(h))
    case 1n+ +p Con{x, +r}:
      %take_length(p, r, h) : {1n+List.length(&2, U32, List.take(&2, U32, r, p)) == 1n+_ : Nat}
      {==}

def take_nested(k: Nat, +n: Nat, +xs: List<&2, U32>, h: MNat.le(k, n)) ->
    {List.take(&2, U32, List.take(&2, U32, xs, n), k) == List.take(&2, U32, xs, k) : List<&2, U32>}:
  match k n xs:
    case 0n 0n Nil{}: {==}
    case 0n 0n Con{x, r}: {==}
    case 0n 1n+p Nil{}: {==}
    case 0n 1n+p Con{x, r}: {==}
    case 1n+p 0n Nil{}: {==}
    case 1n+p 0n Con{x, r}:
      Empty.absurd({Nil{} == List.take(&2, U32, Con{x, r}, 1n+p) : List<&2, U32>}, MBool.false_ne_true()(h))
    case 1n+p 1n+q Nil{}: {==}
    case 1n+ +p 1n+ +q Con{+x, +r}:
      %take_nested(p, q, r, h) : {Con{x, List.take(&2, U32, List.take(&2, U32, r, q), p)} == Con{x, _} : List<&2, U32>}
      {==}

def drop_nil(k: Nat) -> {List.drop(&2, U32, Nil{}, k) == Nil{} : List<&2, U32>}:
  match k:
    case 0n: {==}
    case 1n+p: {==}

def take_nil(k: Nat) -> {List.take(&2, U32, Nil{}, k) == Nil{} : List<&2, U32>}:
  match k:
    case 0n: {==}
    case 1n+p: {==}

def zero_take(xs: List<&2, U32>) -> {Nil{} == List.take(&2, U32, xs, 0n) : List<&2, U32>}:
  match xs:
    case Nil{}: {==}
    case Con{x, r}: {==}

def drop_window(p: Nat, +n: Nat, +xs: List<&2, U32>) ->
    {List.drop(&2, U32, List.take(&2, U32, xs, n), p) == List.take(&2, U32, List.drop(&2, U32, xs, p), Nat.sub(n, p)) : List<&2, U32>}:
  match p n xs:
    case 0n 0n Nil{}: {==}
    case 0n 0n Con{x, r}: {==}
    case 0n 1n+q Nil{}: {==}
    case 0n 1n+q Con{x, r}: {==}
    case 1n+p 0n Nil{}: {==}
    case 1n+p 0n Con{x, r}:
      zero_take(List.drop(&2, U32, r, p))
    case 1n+ +p 1n+ +q Nil{}:
      Equal.sym(List<&2, U32>, List.take(&2, U32, Nil{}, Nat.sub(q, p)), Nil{}, take_nil(Nat.sub(q, p)))
    case 1n+p 1n+q Con{x, r}:
      drop_window(p, q, r)

def take_all(n: Nat, +xs: List<&2, U32>, room: MNat.le(List.length(&2, U32, xs), n)) ->
    {List.take(&2, U32, xs, n) == xs : List<&2, U32>}:
  match n xs:
    case 0n Nil{}: {==}
    case 0n Con{h, t}:
      Empty.absurd({Nil{} == Con{h, t} : List<&2, U32>}, MBool.false_ne_true()(room))
    case 1n+p Nil{}: {==}
    case 1n+p Con{+h, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, r => Con{h, r}, List.take(&2, U32, t, p), t, take_all(p, t, room))

def take_past(+k: Nat, +n: Nat, +xs: List<&2, U32>, h: MNat.le(n, k)) ->
    {List.take(&2, U32, List.take(&2, U32, xs, n), k) == List.take(&2, U32, xs, n) : List<&2, U32>}:
  +taken = List.take(&2, U32, xs, n)
  take_all(k, taken, MNat.le_trans(List.length(&2, U32, taken), n, k, MList.length_take_le(&2, U32, xs, n), h))

def cap_length(+k: Nat, +n: Nat, +xs: List<&2, U32>, +e: {List.length(&2, U32, xs) == n : Nat}, h: MNat.le(k, n)) ->
    {List.length(&2, U32, List.take(&2, U32, xs, k)) == k : Nat}:
  take_length(k, xs, (%Equal.sym(Nat, List.length(&2, U32, xs), n, e) : MNat.le(k, _); h))
