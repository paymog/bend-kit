import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-coordinate-proof.bend as K
import ./myers-opposite-count-proof.bend as O
import ./myers-opposite-guard-proof.bend as Gate
import ./myers-overlap-word-proof.bend as Word
import ./myers-row-diagonal-proof.bend as D
import ./myers-word-parity-proof.bend as Bit
import ../lemmas/word-arithmetic-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cancel_add(+a: U32,+b: U32,+c: U32,e: {U32.add(a,c) == U32.add(c,b) : U32}) -> {a == b : U32}:
  %W.u32_add_sub(a,c) : {_ == b : U32}
  %Equal.sym(U32,U32.add(a,c),U32.add(c,b),e) : {U32.sub(_,c) == b : U32}
  %Equal.sym(U32,U32.add(c,b),U32.add(b,c),U32.add_comm(c,b)) : {U32.sub(_,c) == b : U32}
  W.u32_add_sub(b,c)

def cancel_remainder(+g: T.Geo,+d: U32,+i: U32,+e: U32,+j: U32,
  eq: {U32.add(U32.add(d,e),T.geo.m(g)) == U32.add(U32.add(i,j),T.geo.n(g)) : U32}) ->
  {O.opposite(g,U32.sub(d,i)) == U32.sub(e,j) : U32}:
  +n = T.geo.n(g)
  +m = T.geo.m(g)
  +a = U32.sub(d,i)
  +b = U32.sub(e,j)
  +ins = U32.add(i,j)
  +both = U32.add(a,b)
  +swap : {U32.add(U32.add(both,m),ins) == U32.add(ins,n) : U32} = (
    %Equal.sym(U32,U32.add(U32.add(both,m),ins),U32.add(U32.add(both,ins),m),Word.swap(both,m,ins)) : {_ == U32.add(ins,n) : U32};
    %Word.zip(a,i,b,j) : {U32.add(_,m) == U32.add(ins,n) : U32};
    %Equal.sym(U32,U32.add(a,i),d,W.u32_sub_add(d,i)) : {U32.add(U32.add(_,U32.add(b,j)),m) == U32.add(ins,n) : U32};
    %Equal.sym(U32,U32.add(b,j),e,W.u32_sub_add(e,j)) : {U32.add(U32.add(d,_),m) == U32.add(ins,n) : U32}; eq)
  +x = U32.add(both,m)
  +ending = cancel_add(x,n,ins,swap)
  %Equal.sym(U32,O.delta(g),both,K.restore(both,n,m,ending)) : {U32.sub(_,a) == b : U32}
  K.restore(b,both,a,U32.add_comm(b,a))

def complementary(+g: T.Geo,+d: Nat,+i: Nat,+e: Nat,+j: Nat,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},
  eq: {Nat.add(Nat.add(d,e),U32.to_nat(T.geo.m(g))) == Nat.add(Nat.add(i,j),U32.to_nat(T.geo.n(g))) : Nat},
  afit: N.lt(Nat.add(Nat.add(d,e),U32.to_nat(T.geo.m(g))),cap),bfit: N.lt(Nat.add(Nat.add(i,j),U32.to_nat(T.geo.n(g))),cap)) ->
  {O.opposite(g,U32.sub(U32.from_nat(d),U32.from_nat(i))) == U32.sub(U32.from_nat(e),U32.from_nat(j)) : U32}:
  +x = U32.add(U32.add(U32.from_nat(d),U32.from_nat(e)),T.geo.m(g))
  +y = U32.add(U32.add(U32.from_nat(i),U32.from_nat(j)),T.geo.n(g))
  +p = Nat.add(Nat.add(d,e),U32.to_nat(T.geo.m(g)))
  +q = Nat.add(Nat.add(i,j),U32.to_nat(T.geo.n(g)))
  +word : {U32.to_nat(x) == U32.to_nat(y) : Nat} = (
    %Equal.sym(Nat,U32.to_nat(x),p,Word.three(d,e,T.geo.m(g),cap,pow,afit)) : {_ == U32.to_nat(y) : Nat};
    %Equal.sym(Nat,U32.to_nat(y),q,Word.three(i,j,T.geo.n(g),cap,pow,bfit)) : {p == _ : Nat}; eq)
  cancel_remainder(g,U32.from_nat(d),U32.from_nat(i),U32.from_nat(e),U32.from_nat(j),L.u32_to_nat_inj(x,y,word))

def same_radius(+r: U32,+d: U32,+i: U32,e: {r == U32.add(d,i) : U32}) -> {Bit.low(U32.sub(d,i)) == Bit.low(r) : Bool}:
  %Equal.sym(U32,r,U32.add(d,i),e) : {Bit.low(U32.sub(d,i)) == Bit.low(_) : Bool}
  O.same_low(d,i)

def xor_neg(a: Bool) -> {Bit.xor(a,Bool.not(a)) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def delta_same(+g: T.Geo,+r: U32,+q: U32,+k: U32,+bit_r: {Bit.low(k) == Bit.low(r) : Bool},+bit_q: {Bit.low(q) == Bit.low(r) : Bool},
  e: {O.opposite(g,k) == q : U32}) -> {Gate.parity(g) == False{} : Bool}:
  +x = O.delta(g)
  +delta_eq : {U32.add(q,k) == x : U32} = (%e : {U32.add(_,k) == x : U32}; W.u32_sub_add(x,k))
  %Equal.sym(Bool,Gate.parity(g),Bit.low(x),Bit.is_odd(x)) : {_ == False{} : Bool}
  %delta_eq : {Bit.low(_) == False{} : Bool}
  %Equal.sym(Bool,Bit.low(U32.add(q,k)),Bit.xor(Bit.low(q),Bit.low(k)),Bit.add(q,k)) : {_ == False{} : Bool}
  %Equal.sym(Bool,Bit.low(q),Bit.low(r),bit_q) : {Bit.xor(_,Bit.low(k)) == False{} : Bool}
  %Equal.sym(Bool,Bit.low(k),Bit.low(r),bit_r) : {Bit.xor(Bit.low(r),_) == False{} : Bool}
  Bit.xor_same(Bit.low(r))

def delta_flip(+g: T.Geo,+r: U32,+q: U32,+k: U32,+bit_r: {Bit.low(k) == Bit.low(r) : Bool},+bit_q: {Bit.low(q) == Bit.low(U32.sub(r,1)) : Bool},
  e: {O.opposite(g,k) == q : U32}) -> {Gate.parity(g) == True{} : Bool}:
  +x = O.delta(g)
  +delta_eq : {U32.add(k,q) == x : U32} = (%U32.add_comm(q,k) : {_ == x : U32}; %e : {U32.add(_,k) == x : U32}; W.u32_sub_add(x,k))
  %Equal.sym(Bool,Gate.parity(g),Bit.low(x),Bit.is_odd(x)) : {_ == True{} : Bool}
  %delta_eq : {Bit.low(_) == True{} : Bool}
  %Equal.sym(Bool,Bit.low(U32.add(k,q)),Bit.xor(Bit.low(k),Bit.low(q)),Bit.add(k,q)) : {_ == True{} : Bool}
  %Equal.sym(Bool,Bit.low(k),Bit.low(r),bit_r) : {Bit.xor(_,Bit.low(q)) == True{} : Bool}
  %Equal.sym(Bool,Bit.low(q),Bit.low(U32.sub(r,1)),bit_q) : {Bit.xor(Bit.low(r),_) == True{} : Bool}
  %Equal.sym(Bool,Bit.low(U32.sub(r,1)),Bool.not(Bit.low(r)),O.flip(r)) : {Bit.xor(Bit.low(r),_) == True{} : Bool}
  xor_neg(Bit.low(r))

def even(+g: T.Geo,+r: U32,+d: U32,+i: U32,+e: U32,+j: U32,+cap: Nat,
  front: {r == U32.add(d,i) : U32},+back: {r == U32.add(e,j) : U32},+diag: {O.opposite(g,U32.sub(d,i)) == U32.sub(e,j) : U32},+pow: {cap == L.pow2(32n) : Nat},
  le: N.le(U32.to_nat(j),U32.to_nat(r)),fit: N.lt(Nat.add(U32.to_nat(r),U32.to_nat(r)),cap)) ->
  {C.on(True{},g,r,U32.sub(d,i)) == True{} : Bool}:
  +k = U32.sub(d,i)
  +q = U32.sub(e,j)
  Gate.even_gate(g,k,r,e,j,cap,delta_same(g,r,q,k,same_radius(r,d,i,front),same_radius(r,e,j,back),diag),back,diag,pow,le,fit)

def odd(+g: T.Geo,+r: U32,+d: U32,+i: U32,+e: U32,+j: U32,+cap: Nat,
  front: {r == U32.add(d,i) : U32},+back: {U32.sub(r,1) == U32.add(e,j) : U32},+diag: {O.opposite(g,U32.sub(d,i)) == U32.sub(e,j) : U32},+pow: {cap == L.pow2(32n) : Nat},
  pos: {U32.is_ne(r,0) == True{} : Bool},le: N.le(U32.to_nat(j),U32.to_nat(U32.sub(r,1))),fit: N.lt(Nat.add(U32.to_nat(U32.sub(r,1)),U32.to_nat(U32.sub(r,1))),cap)) ->
  {C.on(False{},g,r,U32.sub(d,i)) == True{} : Bool}:
  +k = U32.sub(d,i)
  +q = U32.sub(e,j)
  Gate.odd_gate(g,k,r,e,j,cap,delta_flip(g,r,q,k,same_radius(r,d,i,front),same_radius(U32.sub(r,1),e,j,back),diag),pos,back,diag,pow,le,fit)
