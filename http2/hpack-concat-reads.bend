import Base
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def length.go(+n: Nat, +t: Tree.Tree<U32>, +i: U32, +acc: String, +v: U32) ->
    {String.length(Packed.to.go(n, t, i, acc, v)) == Nat.add(n, String.length(acc)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+p:
      +j = U32.sub(i, 1)
      %MNat.add_succ(p, String.length(acc)) :
        {String.length(Packed.to.go(p, t, j, SCon{Chr{v}, acc}, Packed.peek(t, j))) == _ : Nat}
      length.go(p, t, j, SCon{Chr{v}, acc}, Packed.peek(t, j))

def length(+n: U32, +t: Tree.Tree<U32>,
    packed: {Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)}) == Packed.to_string(n, t) : String}) ->
    {String.length(Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)})) == U32.to_nat(n) : Nat}:
  +j = U32.sub(n, 1)
  %Equal.sym(String, Bytes.to_string(Bytes.Bytes{n, Tree.reify(U32, t)}), Packed.to_string(n, t), packed) :
    {String.length(_) == U32.to_nat(n) : Nat}
  %MNat.add_zero(U32.to_nat(n)) : {String.length(Packed.to_string(n, t)) == _ : Nat}
  length.go(U32.to_nat(n), t, j, SNil{}, Packed.peek(t, j))

def head(s: String) -> U32:
  match s:
    case SNil{}: 0
    case SCon{Chr{w}, tail}: w

def tail(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{w, tail}: tail

def cons.head(+a: U32, +b: U32, +s: String, +r: String, e: {SCon{Chr{a}, s} == SCon{Chr{b}, r} : String}) -> {a == b : U32}:
  Equal.cong(String, U32, head, SCon{Chr{a}, s}, SCon{Chr{b}, r}, e)

def cons.tail(+a: U32, +b: U32, +s: String, +r: String, e: {SCon{Chr{a}, s} == SCon{Chr{b}, r} : String}) -> {s == r : String}:
  Equal.cong(String, String, tail, SCon{Chr{a}, s}, SCon{Chr{b}, r}, e)

def forward.step(+w: U32, +s: String, +current: String, +byte: U32, +rest: String,
    first: {current == SCon{Chr{byte}, rest} : String},
    observed: {current == SCon{Chr{w}, s} : String}) ->
    {SCon{Chr{byte}, rest} == SCon{Chr{w}, s} : String}:
  %first : {_ == SCon{Chr{w}, s} : String}
  observed

def next(+n: Nat, +i: U32, +limit: Nat,
    end: MNat.lt(1n+Nat.add(n, U32.to_nat(i)), limit),
    inc: {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}) -> MNat.lt(Nat.add(n, U32.to_nat(U32.add(i, 1))), limit):
  %Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+U32.to_nat(i), inc) : MNat.lt(Nat.add(n, _), limit)
  %Equal.sym(Nat, Nat.add(n, 1n+U32.to_nat(i)), 1n+Nat.add(n, U32.to_nat(i)), MNat.add_succ(n, U32.to_nat(i))) : MNat.lt(_, limit)
  end

def next.bound(+n: Nat, +i: U32, +limit: Nat, +end: MNat.lt(1n+Nat.add(n, U32.to_nat(i)), limit),
    width: MNat.le(limit, Lemmas.pow2(32n))) -> MNat.lt(Nat.add(n, U32.to_nat(U32.add(i, 1))), limit):
  +k = U32.to_nat(i)
  +step = MNat.lt_of_le_of_lt(1n+k, 1n+Nat.add(n, k), limit, MNat.succ_le_succ(k, Nat.add(n, k), MNat.le_add_left(k, n)), end)
  next(n, i, limit, end, Packed.add_one_nat(i, MNat.lt_of_lt_of_le(1n+k, limit, Lemmas.pow2(32n), step, width)))

def forward(+s: String, +t: Tree.Tree<U32>, +i: U32, +limit: Nat,
    +end: MNat.lt(Nat.add(String.length(s), U32.to_nat(i)), limit), +width: MNat.le(limit, Lemmas.pow2(32n)),
    observed: {Packed.forward(String.length(s), t, i, SNil{}) == s : String}) -> Packed.Reads(s, t, i):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+w}, +rest}:
      +byte = Packed.peek(t, i)
      +view = Packed.forward(String.length(rest), t, U32.add(i, 1), SNil{})
      +observations = forward.step(w, rest, Packed.forward(1n+String.length(rest), t, i, SNil{}), byte, view,
        Packed.forward_cons(String.length(rest), t, i, SNil{}, limit, width, end), observed)
      (cons.head(byte, w, view, rest, observations),
        forward(rest, t, U32.add(i, 1), limit, next.bound(String.length(rest), i, limit, end, width), width, cons.tail(byte, w, view, rest, observations)))

def from.text(+s: String, +t: Tree.Tree<U32>, +len: U32, +limit: Nat,
    +count: {U32.to_nat(len) == String.length(s) : Nat}, +bound: MNat.lt(U32.to_nat(len), limit),
    +width: MNat.le(limit, Lemmas.pow2(32n)),
    packed: {Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}) == Packed.to_string(len, t) : String},
    observed: {Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}) == s : String}) -> Packed.Reads(s, t, 0):
  +advance : {Packed.advance(String.length(s), 0) == len : U32} = (
    %count : {Packed.advance(_, 0) == len : U32}
    Packed.advance_value(len, limit, bound, width))
  +end : MNat.lt(Nat.add(String.length(s), 0n), limit) = (
    %Equal.sym(Nat, Nat.add(String.length(s), 0n), String.length(s), MNat.add_zero(String.length(s))) : MNat.lt(_, limit)
    %count : MNat.lt(_, limit)
    bound)
  +direct : {Packed.forward(String.length(s), t, 0, SNil{}) == s : String} = (
    %Packed.forward_to(String.length(s), t, len, count, advance) : {_ == s : String}
    %packed : {_ == s : String}
    observed)
  forward(s, t, 0, limit, end, width, direct)

def reads(+s: String, +t: Tree.Tree<U32>, +len: U32, +limit: Nat,
    count: {U32.to_nat(len) == String.length(s) : Nat}, bound: MNat.lt(U32.to_nat(len), limit),
    width: MNat.le(limit, Lemmas.pow2(32n)), observed: {Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}) == s : String}) -> Packed.Reads(s, t, 0):
  from.text(s, t, len, limit, count, bound, width, Hub.to_string.tree(len, t), observed)
