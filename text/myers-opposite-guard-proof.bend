import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-coordinate-proof.bend as K
import ../lemmas/word-arithmetic-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def restore_bias(+r: U32,+delta: U32,+k: U32) ->
  {U32.add(U32.sub(r,U32.sub(delta,k)),delta) == U32.add(r,k) : U32}:
  +opp = U32.sub(delta,k)
  +a = U32.sub(r,opp)
  %W.u32_sub_add(delta,k) : {U32.add(a,_) == U32.add(r,k) : U32}
  %W.u32_assoc(a,opp,k) : {_ == U32.add(r,k) : U32}
  Equal.cong(U32,U32,x => U32.add(x,k),U32.add(a,opp),r,W.u32_sub_add(r,opp))

def numerator(+k: U32,+delta: U32,+r: U32) ->
  {U32.add(U32.sub(k,delta),r) == U32.sub(r,U32.sub(delta,k)) : U32}:
  %Equal.sym(U32,U32.add(U32.sub(k,delta),r),U32.add(r,U32.sub(k,delta)),U32.add_comm(U32.sub(k,delta),r)) :
    {_ == U32.sub(r,U32.sub(delta,k)) : U32}
  %Equal.sym(U32,U32.add(r,U32.sub(k,delta)),U32.sub(U32.add(r,k),delta),K.bias(r,k,delta)) :
    {_ == U32.sub(r,U32.sub(delta,k)) : U32}
  K.restore(U32.sub(r,U32.sub(delta,k)),U32.add(r,k),delta,restore_bias(r,delta,k))

def twice_in_range(+i: U32,+r: U32,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},+le: N.le(U32.to_nat(i),U32.to_nat(r)),
  fit: N.lt(Nat.add(U32.to_nat(r),U32.to_nat(r)),cap)) -> {U32.is_le(U32.add(i,i),U32.add(r,r)) == True{} : Bool}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(r)
  +twice = N.add_le_add(a,a,b,b,le,le)
  +hr : N.lt(Nat.add(b,b),L.pow2(32n)) = (%pow : N.lt(Nat.add(b,b),_); fit)
  +hi = N.lt_of_le_of_lt(Nat.add(a,a),Nat.add(b,b),L.pow2(32n),twice,hr)
  %Equal.sym(Bool,U32.is_le(U32.add(i,i),U32.add(r,r)),Nat.is_le(U32.to_nat(U32.add(i,i)),U32.to_nat(U32.add(r,r))),L.u32_is_le_nat(U32.add(i,i),U32.add(r,r))) : {_ == True{} : Bool}
  %Equal.sym(Nat,U32.to_nat(U32.add(i,i)),Nat.add(a,a),L.u32_add_nat(i,i,hi)) : N.le(_,U32.to_nat(U32.add(r,r)))
  %Equal.sym(Nat,U32.to_nat(U32.add(r,r)),Nat.add(b,b),L.u32_add_nat(r,r,hr)) : N.le(Nat.add(a,a),_)
  twice

def in_range(+k: U32,+delta: U32,+r: U32,+d: U32,+i: U32,+cap: Nat,
  radius: {r == U32.add(d,i) : U32},opposite: {U32.sub(delta,k) == U32.sub(d,i) : U32},
  pow: {cap == L.pow2(32n) : Nat},le: N.le(U32.to_nat(i),U32.to_nat(r)),fit: N.lt(Nat.add(U32.to_nat(r),U32.to_nat(r)),cap)) ->
  {U32.is_le(U32.add(U32.sub(k,delta),r),U32.add(r,r)) == True{} : Bool}:
  %Equal.sym(U32,U32.add(U32.sub(k,delta),r),U32.sub(r,U32.sub(delta,k)),numerator(k,delta,r)) :
    {U32.is_le(_,U32.add(r,r)) == True{} : Bool}
  %Equal.sym(U32,U32.sub(delta,k),U32.sub(d,i),opposite) : {U32.is_le(U32.sub(r,_),U32.add(r,r)) == True{} : Bool}
  %Equal.sym(U32,r,U32.add(d,i),radius) : {U32.is_le(U32.sub(_,U32.sub(d,i)),U32.add(r,r)) == True{} : Bool}
  %Equal.sym(U32,U32.sub(U32.add(d,i),U32.sub(d,i)),U32.add(i,i),K.shift(d,i,i)) : {U32.is_le(_,U32.add(r,r)) == True{} : Bool}
  twice_in_range(i,r,cap,pow,le,fit)

def double_inc(+p: U32) -> {U32.add(U32.add(p,p),2) == U32.add(U32.add(p,1),U32.add(p,1)) : U32}:
  +q = U32.add(p,1)
  %Equal.sym(U32,U32.add(U32.add(p,p),2),U32.add(p,U32.add(p,2)),W.u32_assoc(p,p,2)) : {_ == U32.add(q,q) : U32}
  %W.u32_assoc(p,1,1) : {U32.add(p,_) == U32.add(q,q) : U32}
  %Equal.sym(U32,U32.add(q,1),U32.add(1,q),U32.add_comm(q,1)) : {U32.add(p,_) == U32.add(q,q) : U32}
  Equal.sym(U32,U32.add(q,q),U32.add(p,U32.add(1,q)),W.u32_assoc(p,1,q))

def double_pred(+r: U32) -> {U32.sub(U32.add(r,r),2) == U32.add(U32.sub(r,1),U32.sub(r,1)) : U32}:
  +p = U32.sub(r,1)
  +q = U32.add(p,1)
  K.restore(U32.add(p,p),U32.add(r,r),2,
    Equal.trans(U32,U32.add(U32.add(p,p),2),U32.add(q,q),U32.add(r,r),double_inc(p),
      Equal.cong(U32,U32,x => U32.add(x,x),q,r,W.u32_sub_add(r,1))))

def parity(+g: T.Geo) -> Bool:
  U32.is_eq(U32.and(U32.sub(T.geo.n(g),T.geo.m(g)),1),1)

def even_gate(+g: T.Geo,+k: U32,+r: U32,+d: U32,+i: U32,+cap: Nat,
  even: {parity(g) == False{} : Bool},radius: {r == U32.add(d,i) : U32},opp: {U32.sub(U32.sub(T.geo.n(g),T.geo.m(g)),k) == U32.sub(d,i) : U32},
  pow: {cap == L.pow2(32n) : Nat},le: N.le(U32.to_nat(i),U32.to_nat(r)),fit: N.lt(Nat.add(U32.to_nat(r),U32.to_nat(r)),cap)) -> {C.on(True{},g,r,k) == True{} : Bool}:
  +delta = U32.sub(T.geo.n(g),T.geo.m(g))
  %Equal.sym(Bool,parity(g),False{},even) : {Bool.and(Bool.not(_),U32.is_le(U32.add(U32.sub(k,delta),r),U32.add(r,r))) == True{} : Bool}
  in_range(k,delta,r,d,i,cap,radius,opp,pow,le,fit)

def odd_gate(+g: T.Geo,+k: U32,+r: U32,+d: U32,+i: U32,+cap: Nat,+odd: {parity(g) == True{} : Bool},positive: {U32.is_ne(r,0) == True{} : Bool},
  radius: {U32.sub(r,1) == U32.add(d,i) : U32},opp: {U32.sub(U32.sub(T.geo.n(g),T.geo.m(g)),k) == U32.sub(d,i) : U32},
  pow: {cap == L.pow2(32n) : Nat},le: N.le(U32.to_nat(i),U32.to_nat(U32.sub(r,1))),fit: N.lt(Nat.add(U32.to_nat(U32.sub(r,1)),U32.to_nat(U32.sub(r,1))),cap)) ->
  {C.on(False{},g,r,k) == True{} : Bool}:
  +delta = U32.sub(T.geo.n(g),T.geo.m(g))
  +kd = U32.sub(k,delta)
  +p = U32.sub(r,1)
  %Equal.sym(Bool,parity(g),True{},odd) : {Bool.and(Bool.and(_,U32.is_ne(r,0)),U32.is_le(U32.sub(U32.add(kd,r),1),U32.sub(U32.add(r,r),2))) == True{} : Bool}
  %Equal.sym(Bool,U32.is_ne(r,0),True{},positive) : {Bool.and(_,U32.is_le(U32.sub(U32.add(kd,r),1),U32.sub(U32.add(r,r),2))) == True{} : Bool}
  %K.bias(kd,r,1) : {U32.is_le(_,U32.sub(U32.add(r,r),2)) == True{} : Bool}
  %Equal.sym(U32,U32.sub(U32.add(r,r),2),U32.add(p,p),double_pred(r)) : {U32.is_le(U32.add(kd,p),_) == True{} : Bool}
  in_range(k,delta,p,d,i,cap,radius,opp,pow,le,fit)
