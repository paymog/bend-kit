import Base
import ../lemmas/word-arithmetic-proof.bend as Ring
import ./pure.bend as T
import ./civil-word-proof.bend as W
import ./duration-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N


def unescape(+a: U32,+d: U32) -> {U32.sub(U32.add(a,U32.add(48,d)),48) == U32.add(a,d) : U32}:
  %U32.add_comm(d,48) : {U32.sub(U32.add(a,_),48) == U32.add(a,d) : U32}
  %Ring.u32_assoc(a,d,48) : {U32.sub(_,48) == U32.add(a,d) : U32}
  Ring.u32_add_sub(U32.add(a,d),48)

def decimal_last(+x: U32) -> {U32.sub(U32.add(U32.mul(U32.div(x,10),10),U32.add(48,U32.mod(x,10))),48) == x : U32}:
  +v = U32.mul(U32.div(x,10),10)
  +d = U32.mod(x,10)
  Equal.trans(U32,U32.sub(U32.add(v,U32.add(48,d)),48),U32.add(v,d),x,unescape(v,d),L.u32_div_mul_add_mod(x,10,{==}))

def ascii_bound(+d: U32,+n: Nat,+cap: Nat,e: {U32.to_nat(d) == n : Nat},ec: {cap == L.pow2(32n) : Nat},
  h: N.le(n,9n),fit: N.lt(57n,cap)) -> {T.is_digit(U32.add(48,d)) == True{} : Bool}:
  +lo = N.le_add_right(48n,n)
  +hi = N.add_le_add_left(n,9n,48n,h)
  +a = U32.add(48,d)
  +v = Nat.add(48n,n)
  +f = W.add(48,d,48n,n,cap,ec,{==},e,N.lt_of_le_of_lt(v,57n,cap,hi,fit))
  %Equal.sym(Bool,U32.is_ge(a,48),Nat.is_le(48n,U32.to_nat(a)),D.ge(a,48)) : {Bool.and(_,U32.is_le(a,57)) == True{} : Bool}
  %Equal.sym(Nat,U32.to_nat(a),v,f) : {Bool.and(Nat.is_le(48n,_),U32.is_le(a,57)) == True{} : Bool}
  %Equal.sym(Bool,Nat.is_le(48n,v),True{},lo) : {Bool.and(_,U32.is_le(a,57)) == True{} : Bool}
  %Equal.sym(Bool,U32.is_le(a,57),Nat.is_le(v,57n),W.le(a,57,v,57n,f,{==})) : {_ == True{} : Bool}
  hi

def ascii(+d: U32,h: N.lt(U32.to_nat(d),10n)) -> {T.is_digit(U32.add(48,d)) == True{} : Bool}:
  ascii_bound(d,U32.to_nat(d),L.pow2(32n),{==},{==},N.le_of_lt_succ(U32.to_nat(d),9n,h),L.u32_to_nat_lt(57))

def digit(+x: U32) -> {T.is_digit(U32.add(48,U32.mod(x,10))) == True{} : Bool}:
  +n = U32.to_nat(x)
  +d = U32.mod(x,10)
  +e = L.u32_mod_nat(x,10,{==})
  ascii(d,(%Equal.sym(Nat,U32.to_nat(d),Nat.mod(n,10n),e) : N.lt(_,10n); N.mod_lt(n,9n)))
