import Base
import ./pure.bend as T
import ./timestamp-padding-proof.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def decade(w: Nat,+b: U32) -> Data:
  match w:
    case 0n: {b == 1 : U32}
    case 1n+k: +Sigma<{U32.mod(b,10) == 0 : U32},_ => decade(k,U32.div(b,10))>

def ten(+b: U32,rem: {U32.mod(b,10) == 0 : U32},
  split: {Nat.add(Nat.mul(U32.to_nat(U32.div(b,10)),10n),U32.to_nat(U32.mod(b,10))) == U32.to_nat(b) : Nat} &
    N.lt(U32.to_nat(U32.mod(b,10)),10n)) ->
  {Nat.mul(U32.to_nat(U32.div(b,10)),10n) == U32.to_nat(b) : Nat}:
  (e,_) = split
  +q = U32.to_nat(U32.div(b,10))
  %N.add_zero(Nat.mul(q,10n)) : {_ == U32.to_nat(b) : Nat}
  %rem : {Nat.add(Nat.mul(q,10n),U32.to_nat(_)) == U32.to_nat(b) : Nat}
  e

def shrink(+x: U32,+b: U32,rem: {U32.mod(b,10) == 0 : U32},h: N.lt(U32.to_nat(x),U32.to_nat(b))) ->
  N.lt(U32.to_nat(U32.div(x,10)),U32.to_nat(U32.div(b,10))):
  +n = U32.to_nat(x)
  +q = Nat.div(n,10n)
  +r = U32.to_nat(U32.div(b,10))
  +m = Nat.mul(r,10n)
  +e = ten(b,rem,L.u32_divmod_nat(b,10,{==}))
  %Equal.sym(Nat,U32.to_nat(U32.div(x,10)),q,L.u32_div_nat(x,10,{==})) : N.lt(_,r)
  N.lt_of_mul_lt_mul_right(q,r,10n,N.lt_of_le_of_lt(Nat.mul(q,10n),n,m,N.div_mul_le_self(n,10n),
    (%Equal.sym(Nat,m,U32.to_nat(b),e) : N.lt(n,_); h)))

def zero(+x: U32,h: N.lt(U32.to_nat(x),1n)) -> {U32.is_zero(x) == True{} : Bool}:
  +n = U32.to_nat(x)
  +e = N.le_antisymm(n,0n,N.le_of_lt_succ(n,0n,h),N.zero_le(n))
  %Equal.sym(Bool,U32.is_zero(x),Nat.is_eq(n,0n),L.u32_is_eq_nat(x,0)) : {_ == True{} : Bool}
  %Equal.sym(Nat,n,0n,e) : {Nat.is_eq(_,0n) == True{} : Bool}
  {==}

def fit(w: Nat,+x: U32,+b: U32,f: decade(w,b),h: N.lt(U32.to_nat(x),U32.to_nat(b))) -> P.fits(w,x):
  match w:
    case 0n: zero(x,(%f : N.lt(U32.to_nat(x),U32.to_nat(_)); h))
    case 1n+k:
      (e,r) = f
      fit(k,U32.div(x,10),U32.div(b,10),r,shrink(x,b,e,h))

def num(+n: Nat,+extra: Nat,+x: U32,+vs: List<&2,U32>,+tail: String,h: P.fits(1n+n,x),fuel: {Nat.add(1n+n,extra) == 10n : Nat}) ->
  {T.num(1n+n,T.P{vs,P.cat(T.pad(x,1n+n),tail)}) == Some{T.P{Con{x,vs},tail}} : Maybe<&2,T.P>}:
  Equal.cong(Maybe<&1,U32 & String>,Maybe<&2,T.P>,v => T.push(vs,v),T.digits.go(1n+n,P.cat(T.pad(x,1n+n),tail),0,True{}),Some{(x,tail)},P.pad(n,extra,x,tail,fuel,h))

def fit_word(+w: Nat,+x: U32,+b: U32,d: decade(w,b),h: {U32.is_lt(x,b) == True{} : Bool}) -> P.fits(w,x):
  fit(w,x,b,d,(%L.u32_is_lt_nat(x,b) : {_ == True{} : Bool}; h))

def n2(+x: U32,+vs: List<&2,U32>,+tail: String,h: {U32.is_lt(x,100) == True{} : Bool}) ->
  {T.num(2n,T.P{vs,P.cat(T.pad(x,2n),tail)}) == Some{T.P{Con{x,vs},tail}} : Maybe<&2,T.P>}:
  num(1n,8n,x,vs,tail,fit_word(2n,x,100,({==},({==},{==})),h),{==})

def n4(+x: U32,+vs: List<&2,U32>,+tail: String,h: {U32.is_lt(x,10000) == True{} : Bool}) ->
  {T.num(4n,T.P{vs,P.cat(T.pad(x,4n),tail)}) == Some{T.P{Con{x,vs},tail}} : Maybe<&2,T.P>}:
  num(3n,6n,x,vs,tail,fit_word(4n,x,10000,({==},({==},({==},({==},{==})))),h),{==})

def n9(+x: U32,h: {U32.is_lt(x,1000000000) == True{} : Bool}) -> P.fits(9n,x):
  fit_word(9n,x,1000000000,({==},({==},({==},({==},({==},({==},({==},({==},({==},{==}))))))))),h)
