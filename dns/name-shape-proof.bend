import Base
import ./pure.bend as D
import ./query-pack-proof.bend as Wire
import ./packet-wire-proof.bend as Packet
import ./answer-header-proof.bend as H
import ../bytes/append-proof.bend as P
import ../bytes/word-proof.bend as W
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def Label(+s: String) -> Data:
  +Sigma<N.lt(0n, String.length(s)), _ => +Sigma<N.le(String.length(s), 63n), _ => {D.label.ascii(s) == True{} : Bool}>>

def Labels(xs: List<&2, String>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+l, t}: +Sigma<Label(l), _ => Labels(t)>

def label(+s: String, +ok: {D.label.ok(s) == True{} : Bool}, a: {D.label.ascii(s) == True{} : Bool}) -> Label(s):
  +n = String.length(s)
  (H.and.left(Nat.is_lt(0n, n), Nat.is_le(n, 63n), ok), H.and.right(Nat.is_lt(0n,n), Nat.is_le(n,63n), ok), a)

def valid(+xs: List<&2, String>, +ok: {D.labels.ok(xs) == True{} : Bool}) -> Labels(xs):
  match xs:
    case Nil{}: Unit{}
    case Con{+l, +t}:
      +yes = Bool.and(D.label.ok(l), D.label.ascii(l))
      +hs = H.and.left(yes, D.labels.ok(t), ok)
      (label(l, H.and.left(D.label.ok(l), D.label.ascii(l), hs), H.and.right(D.label.ok(l), D.label.ascii(l), hs)),
        valid(t, H.and.right(yes, D.labels.ok(t), ok)))

def width.nat(+n: Nat, h: N.le(n, 63n)) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  L.u32_to_from_nat(n, N.lt_of_lt_of_le(n, 300n, L.pow2(32n), N.lt_of_le_of_lt(n, 63n, 300n, h, {==}), Packet.cap300()))

def small.mask(+v: U32, h: N.lt(U32.to_nat(v), 256n)) -> {Bytes.b8(v) == v : U32}:
  W.and255_small(v, (%Equal.sym(Bool,U32.is_lt(v,256),Nat.is_lt(U32.to_nat(v),256n),L.u32_is_lt_nat(v,256)) : {_ == True{} : Bool}; h))

def ascii.char(+c: U32, h: {U32.is_lt(c, 128) == True{} : Bool}) -> {Bytes.b8(c) == c : U32}:
  +n = U32.to_nat(c)
  small.mask(c, N.lt_trans(n, 128n, 256n, (%L.u32_is_lt_nat(c,128) : {_ == True{} : Bool}; h), {==}))

def mask.ascii(+s: String, +h: {D.label.ascii(s) == True{} : Bool}) -> {P.mask(s) == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}:
      +hc = H.and.left(U32.is_lt(c,128), D.label.ascii(t), h)
      +ht = H.and.right(U32.is_lt(c,128), D.label.ascii(t), h)
      %Equal.sym(U32, Bytes.b8(c), c, ascii.char(c,hc)) : {SCon{Chr{_}, P.mask(t)} == SCon{Chr{c}, t} : String}
      Equal.cong(String,String,text => SCon{Chr{c},text}, P.mask(t), t, mask.ascii(t, ht))

def mask.append(+s: String, +t: String) -> {P.mask(s ++ t) == P.mask(s) ++ P.mask(t) : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +r}:
      Equal.cong(String, String, a => SCon{Chr{Bytes.b8(c)},a}, P.mask(r ++ t), P.mask(r) ++ P.mask(t), mask.append(r, t))

def mask.width(+n: Nat, +h: N.le(n, 63n)) -> {Bytes.b8(U32.from_nat(n)) == U32.from_nat(n) : U32}:
  +v = U32.from_nat(n)
  small.mask(v, (%Equal.sym(Nat, U32.to_nat(v), n, width.nat(n,h)) : N.lt(_,256n); N.lt_of_le_of_lt(n,63n,256n,h,{==})))

def mask.fields(+xs: List<&2, String>, +last: String, hs: Labels(xs)) -> {P.mask(Wire.fields(xs,last)) == Wire.fields(xs,P.mask(last)) : String}:
  match xs:
    case Nil{}: {==}
    case Con{+l, +t}:
      (head, tail) = hs
      (pos, width, ascii) = head
      +n = String.length(l)
      +a = Wire.fields(t,last)
      +b = Wire.fields(t,P.mask(last))
      %Equal.sym(U32, Bytes.b8(U32.from_nat(n)), U32.from_nat(n), mask.width(n,width)) : {SCon{Chr{_}, P.mask(l ++ a)} == SCon{Chr{U32.from_nat(n)}, l ++ b} : String}
      %Equal.sym(String, P.mask(l ++ a), P.mask(l) ++ P.mask(a), mask.append(l,a)) : {SCon{Chr{U32.from_nat(n)}, _} == SCon{Chr{U32.from_nat(n)}, l ++ b} : String}
      %Equal.sym(String, P.mask(l), l, mask.ascii(l,ascii)) : {SCon{Chr{U32.from_nat(n)}, _ ++ P.mask(a)} == SCon{Chr{U32.from_nat(n)}, l ++ b} : String}
      Equal.cong(String,String,text => SCon{Chr{U32.from_nat(n)}, l ++ text}, P.mask(a), b, mask.fields(t,last,tail))

def twice(xs: List<&2, String>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{label,t}: 2n+twice(t)

def twice.le(+xs: List<&2, String>, h: Labels(xs)) -> N.le(twice(xs), D.labels.len(xs)):
  match xs:
    case Nil{}: {==}
    case Con{+l,+t}:
      (head, tail) = h
      (pos, width, ascii) = head
      +m = twice(t)
      +n = D.labels.len(t)
      +w = String.length(l)
      N.le_trans(1n+m, 1n+n, Nat.add(w,n), twice.le(t,tail), N.add_le_add_right(1n, w, n, N.succ_le_of_lt(0n,w,pos)))

def label.zero.case(+v: U32, +w: Nat, flag: Bool, e: {U32.is_eq(v,0) == flag : Bool}, nat: {U32.to_nat(v) == w : Nat}, h: N.lt(0n,w)) -> {U32.is_eq(v,0) == False{} : Bool}:
  match flag:
    case False{}: e
    case True{}:
      +z = P.u32_eq_true(v,0,e)
      +w0 = Equal.trans(Nat, w, U32.to_nat(v), 0n, Equal.sym(Nat,U32.to_nat(v),w,nat), Equal.cong(U32,Nat,U32.to_nat,v,0,z))
      Empty.absurd({U32.is_eq(v,0) == False{} : Bool}, B.false_ne_true((%w0 : N.lt(0n,_); h)))

def label.zero(+w: Nat, +bound: N.le(w,63n), h: N.lt(0n,w)) -> {U32.is_eq(U32.from_nat(w),0) == False{} : Bool}:
  +v = U32.from_nat(w)
  label.zero.case(v,w,U32.is_eq(v,0),{==},width.nat(w,bound),h)

def label.width(+w: Nat, +h: N.le(w,63n)) -> {U32.is_le(U32.from_nat(w),63) == True{} : Bool}:
  +v = U32.from_nat(w)
  %Equal.sym(Bool, U32.is_le(v,63), Nat.is_le(U32.to_nat(v),63n), L.u32_is_le_nat(v,63)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(v), w, width.nat(w,h)) : N.le(_,63n)
  h
