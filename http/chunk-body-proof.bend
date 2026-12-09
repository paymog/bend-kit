import Base
import ./body-concat-proof.bend as Body
import ./chunk-view-proof.bend as View
import ./head-resume-proof.bend as Head
import ../bytes/LAWS.bend as ByteLaws
import ../bytes/buffer-proof.bend as Buffer
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat

def total(+xs: Body.Pieces()) -> Nat:
  ByteLaws.total(Buffer.rl(xs))

def canonical(+xs: Body.Pieces()) -> Type:
  ByteLaws.all_canonical(Buffer.rl(xs))

def Bounded(+xs: Body.Pieces(), +limit: Nat) -> Data:
  MNat.lt(Nat.add(total(xs), 3n), limit)

def Exact(+xs: Body.Pieces()) -> Data:
  {String.length(View.body_rev(Body.buffers(xs))) == total(xs) : Nat}

def rev_go_length(+s: String, +acc: String) ->
    {String.length(String.reverse.go(s, acc)) == Nat.add(String.length(s), String.length(acc)) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, +t}:
      %MNat.add_succ(String.length(t), String.length(acc)) : {String.length(String.reverse.go(t, SCon{h, acc})) == _ : Nat}
      rev_go_length(t, SCon{h, acc})

def bounded_le(+a: Nat, +b: Nat, +limit: Nat, le: MNat.le(a, b), bound: MNat.lt(Nat.add(b, 3n), limit)) ->
    MNat.lt(Nat.add(a, 3n), limit):
  MNat.lt_of_le_of_lt(Nat.add(a, 3n), Nat.add(b, 3n), limit, MNat.add_le_add_right(a, b, 3n, le), bound)

def length_cons(+n: U32, +t: Tree.Tree<U32>, +xs: Body.Pieces(), len: {String.length(Bytes.to_string(Head.Buf(n, t))) == U32.to_nat(n) : Nat},
    rest: {String.length(View.body_rev(Body.buffers(xs))) == total(xs) : Nat}) ->
    {String.length(View.body_rev(Body.buffers(Con{(n, t), xs}))) == total(Con{(n, t), xs}) : Nat}:
  +wire = Bytes.to_string(Head.Buf(n, t))
  +rev = View.body_rev(Body.buffers(xs))
  %Equal.sym(Nat, String.length(String.reverse.go(wire, rev)), Nat.add(String.length(wire), String.length(rev)), rev_go_length(wire, rev)) :
    {_ == Nat.add(U32.to_nat(n), total(xs)) : Nat}
  %Equal.sym(Nat, String.length(wire), U32.to_nat(n), len) :
    {Nat.add(_, String.length(rev)) == Nat.add(U32.to_nat(n), total(xs)) : Nat}
  %Equal.sym(Nat, String.length(rev), total(xs), rest) : {Nat.add(U32.to_nat(n), _) == Nat.add(U32.to_nat(n), total(xs)) : Nat}
  {==}

def reverse_canonical_go(+xs: Body.Pieces(), +acc: Body.Pieces(), cx: canonical(xs), cy: canonical(acc)) ->
    canonical(List.reverse.go(&2, +Sigma<U32, _ => Tree.Tree<U32>>, xs, acc)):
  match xs:
    case Nil{}:
      cy
    case Con{Tuple{n, t}, tail}:
      (head_ok, tail_ok) = cx
      reverse_canonical_go(tail, Con{(n, t), acc}, tail_ok, (head_ok, cy))

def reverse_canonical(+xs: Body.Pieces(), ok: canonical(xs)) -> canonical(Body.reversed(xs)):
  reverse_canonical_go(xs, Nil{}, ok, Unit{})

def reverse_total_go(+xs: Body.Pieces(), +acc: Body.Pieces()) ->
    {total(List.reverse.go(&2, +Sigma<U32, _ => Tree.Tree<U32>>, xs, acc)) == Nat.add(total(xs), total(acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Tuple{+n, +t}, +tail}:
      +h = U32.to_nat(n)
      +k = total(tail)
      +a = total(acc)
      %MNat.add_comm(k, h) : {total(List.reverse.go(&2, +Sigma<U32, _ => Tree.Tree<U32>>, tail, Con{(n, t), acc})) == Nat.add(_, a) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.add(k, h), a), Nat.add(k, Nat.add(h, a)), MNat.add_assoc(k, h, a)) :
        {total(List.reverse.go(&2, +Sigma<U32, _ => Tree.Tree<U32>>, tail, Con{(n, t), acc})) == _ : Nat}
      reverse_total_go(tail, Con{(n, t), acc})

def reverse_total(+xs: Body.Pieces()) -> {total(Body.reversed(xs)) == total(xs) : Nat}:
  %MNat.add_zero(total(xs)) : {total(Body.reversed(xs)) == _ : Nat}
  reverse_total_go(xs, Nil{})

def reverse_bound(+xs: Body.Pieces(), +limit: Nat, bound: Bounded(xs, limit)) -> Bounded(Body.reversed(xs), limit):
  %Equal.sym(Nat, total(Body.reversed(xs)), total(xs), reverse_total(xs)) :
    MNat.lt(Nat.add(_, 3n), limit)
  bound

def join(+xs: Body.Pieces(), +ys: Body.Pieces()) -> Body.Pieces():
  List.append(&2, +Sigma<U32, _ => Tree.Tree<U32>>, xs, ys)

def join_canonical(+xs: Body.Pieces(), +ys: Body.Pieces(), cx: canonical(xs), cy: canonical(ys)) ->
    canonical(join(xs, ys)):
  match xs:
    case Nil{}:
      cy
    case Con{Tuple{n, t}, tail}:
      (head_ok, tail_ok) = cx
      (head_ok, join_canonical(tail, ys, tail_ok, cy))

def join_total(+xs: Body.Pieces(), +ys: Body.Pieces()) ->
    {total(join(xs, ys)) == Nat.add(total(xs), total(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Tuple{+n, +t}, +tail}:
      +h = U32.to_nat(n)
      +x = total(tail)
      +y = total(ys)
      %Equal.sym(Nat, Nat.add(Nat.add(h, x), y), Nat.add(h, Nat.add(x, y)), MNat.add_assoc(h, x, y)) :
        {Nat.add(h, total(join(tail, ys))) == _ : Nat}
      Equal.cong(Nat, Nat, k => Nat.add(h, k), total(join(tail, ys)), Nat.add(x, y), join_total(tail, ys))

