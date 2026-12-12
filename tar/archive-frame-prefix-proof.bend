import Base
import ./archive-copy-proof.bend as A
import ./archive-frame-layout-proof.bend as Layout
import ./archive-grow-proof.bend as Grow
import ./frame-windows-proof.bend as Win
import ./frame-write-proof.bend as Frame
import ./tar.bend as Tar
import ./window-proof.bend as W
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N

def Prefix(+small: String, +whole: String) -> Type:
  &rest: String -> {whole == small ++ rest : String} & Unit

def concat(+a: String, +b: String, +c: String, ab: Prefix(a, b), bc: Prefix(b, c)) -> Prefix(a, c):
  match ab bc:
    case Tuple{+x, Tuple{+ex, _}} Tuple{+y, Tuple{+ey, _}}:
      (x ++ y,
       (%Equal.sym(String, c, b ++ y, ey) : {_ == a ++ (x ++ y) : String};
        %Equal.sym(String, b, a ++ x, ex) : {_ ++ y == a ++ (x ++ y) : String};
        Packed.append_assoc(a, x, y)), Unit{})

def layout_prefix(+n: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +m: U32, +b: Tree.Tree<U32>, l: Layout.Layout(n, a, h, m, b)) ->
    Prefix(A.content(n, a), A.content(Tar.pad(U32.add(U32.add(n, 512), m)), Frame.frame_tree(n, a, h, m, b))):
  (_, eq, _) = l
  +s = A.content(n, a)
  +head = A.content(512, h)
  +data = A.content(m, b)
  +end = U32.add(U32.add(n, 512), m)
  +next = Tar.pad(end)
  +t = Frame.frame_tree(n, a, h, m, b)
  +pad = Grow.suffix(end, next, t)
  +rest = head ++ (data ++ pad)
  (rest,
    (%Equal.sym(String, A.content(next, t), ((s ++ head) ++ data) ++ pad, eq) : {_ == s ++ rest : String};
     %Equal.sym(String, ((s ++ head) ++ data) ++ pad, (s ++ head) ++ (data ++ pad), Packed.append_assoc(s ++ head, data, pad)) : {_ == s ++ rest : String};
     Packed.append_assoc(s, head, data ++ pad)), Unit{})

def window(+s: String, +a: String, +p: Nat, +n: Nat, pre: Prefix(s, a), fit: N.le(Nat.add(p, n), String.length(s))) ->
    {W.window(p, n, a) == W.window(p, n, s) : String}:
  (+tail, eq, _) = pre
  %Equal.sym(String, a, s ++ tail, eq) : {W.window(p, n, _) == W.window(p, n, s) : String}
  W.left(p, n, s, tail, fit)

def slices(+n: U32, +a: Tree.Tree<U32>, +h: Tree.Tree<U32>, +m: U32, +b: Tree.Tree<U32>,
    +p: U32, +next: U32, +t: Tree.Tree<U32>, +pad: String, +head_pos: {U32.to_nat(p) == Nat.add(U32.to_nat(n), 512n) : Nat},
    +la: {String.length(A.content(n, a)) == U32.to_nat(n) : Nat},
    +lh: {String.length(A.content(512, h)) == 512n : Nat}, +lb: {String.length(A.content(m, b)) == U32.to_nat(m) : Nat},
    +eq: {A.content(next, t) == ((A.content(n, a) ++ A.content(512, h)) ++ A.content(m, b)) ++ pad : String}) ->
    {W.window(U32.to_nat(n), 512n, A.content(next, t)) == A.content(512, h) : String} &
    {W.window(U32.to_nat(p), U32.to_nat(m), A.content(next, t)) == A.content(m, b) : String}:
  +whole = A.content(next, t)
  +head = A.content(512, h)
  +data = A.content(m, b)
  +pre = A.content(n, a)
  (Win.header(whole, pre, head, data, pad, U32.to_nat(n), 512n, eq, la, lh),
   (%Equal.sym(Nat, U32.to_nat(p), Nat.add(U32.to_nat(n), 512n), head_pos) : {W.window(_, U32.to_nat(m), whole) == data : String};
    Win.payload(whole, pre, head, data, pad, U32.to_nat(n), 512n, U32.to_nat(m), eq, la, lh, lb)))
