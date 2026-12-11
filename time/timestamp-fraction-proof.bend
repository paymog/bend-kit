import Base
import ./pure.bend as T
import ./timestamp-padding-proof.bend as P
import ./timestamp-width-proof.bend as W
import ./timestamp-fraction-step-proof.bend as S
import ./timestamp-fraction-scan-proof.bend as F
import ./civil-word-proof.bend as WordNat
import ./timestamp-finish-proof.bend as End
import ./timestamp-products-proof.bend as R
import ./timestamp-decimal-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def shorter(w: Nat,+m: U32,+u: U32,ws: F.weights(1n+w,m,u)) -> F.weights(w,m,U32.mul(10,u)):
  match w:
    case 0n:
      (step,last) = ws
      +q = U32.div(m,10)
      Equal.trans(U32,m,U32.mul(10,q),U32.mul(10,u),Equal.sym(U32,U32.mul(10,q),m,step),
        Equal.cong(U32,U32,v => U32.mul(10,v),q,u,last))
    case 1n+j:
      (step,tail) = ws
      (step,shorter(j,U32.div(m,10),u,tail))

def count(w: Nat,h: N.le(w,8n)) -> {U32.is_gt(F.tick(1n+w,0),0) == True{} : Bool}:
  match w:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n+ +k: Empty.absurd({U32.is_gt(F.tick(10n+k,0),0) == True{} : Bool},N.lt_zero(k)(N.lt_of_succ_le(k,0n,h)))

def mul_left_zero(+m: U32) -> {U32.mul(0,m) == 0 : U32}:
  L.u32_to_nat_inj(U32.mul(0,m),0,Equal.trans(Nat,U32.to_nat(U32.mul(0,m)),Nat.mod(0n,L.pow2(32n)),0n,L.u32_mul_mod(0,m),N.zero_mod(L.pow2(32n))))

def mul_unit(+x: U32,+y: U32,+p: Nat,ep: {p == L.pow2(32n) : Nat},ey: {U32.to_nat(y) == 1n : Nat},
  fit: N.lt(U32.to_nat(x),p)) -> {U32.mul(x,y) == x : U32}:
  +n = U32.to_nat(x)
  +e = N.mul_one(n)
  L.u32_to_nat_inj(U32.mul(x,y),x,Equal.trans(Nat,U32.to_nat(U32.mul(x,y)),Nat.mul(n,1n),n,
    WordNat.mul(x,y,n,1n,p,ep,{==},ey,(%Equal.sym(Nat,Nat.mul(n,1n),n,e) : N.lt(_,p); fit)),e))

def mul_one(+x: U32) -> {U32.mul(x,1) == x : U32}:
  mul_unit(x,1,L.pow2(32n),{==},{==},L.u32_to_nat_lt(x))

def add_left_zero(+m: U32) -> {U32.add(0,m) == m : U32}:
  Equal.trans(U32,U32.add(0,m),U32.add(m,0),m,A.comm(0,m),End.u32_zero(m))

def start(+m: U32) -> {S.seed(0,0,m) == 0 : U32}:
  Equal.trans(U32,S.seed(0,0,m),U32.add(0,0),0,Equal.cong(U32,U32,v => U32.add(0,v),U32.mul(0,U32.mul(10,m)),0,mul_left_zero(U32.mul(10,m))),{==})

def read(+s: String,+m: U32,+vs: List<&2,U32>) -> Maybe<&2,T.P>:
  T.secfrac.fin(vs,T.secfrac.go(s,T.at.head(s),m,0,0))

def take(+w: Nat,+x: U32,+m: U32,+u: U32,+vs: List<&2,U32>,
  ws: F.weights(w,m,u),bound: N.le(w,8n),hf: P.fits(1n+w,x),fuel: {Nat.add(1n+w,Nat.sub(9n,w)) == 10n : Nat}) ->
  {read(P.cat(T.pad(x,1n+w),"Z"),m,vs) == Some{T.P{Con{U32.mul(x,u),vs},"Z"}} : Maybe<&2,T.P>}:
  +s = P.cat(T.pad(x,1n+w),"Z")
  +k = F.tick(1n+w,0)
  +v = U32.mul(x,u)
  +a = U32.add(0,v)
  %start(m) : {T.secfrac.fin(vs,T.secfrac.go(s,T.at.head(s),m,_,0)) == Some{T.P{Con{v,vs},"Z"}} : Maybe<&2,T.P>}
  %Equal.sym(U32 & U32 & String,T.secfrac.go(s,T.at.head(s),m,S.seed(0,0,m),0),(k,a,"Z"),
    F.scan(w,s,0,x,0,0,m,u,ws,P.pad(w,Nat.sub(9n,w),x,"Z",fuel,hf))) :
    {T.secfrac.fin(vs,_) == Some{T.P{Con{v,vs},"Z"}} : Maybe<&2,T.P>}
  %Equal.sym(Bool,U32.is_gt(k,0),True{},count(w,bound)) : {T.lit.if(_,Con{a,vs},"Z") == Some{T.P{Con{v,vs},"Z"}} : Maybe<&2,T.P>}
  Equal.cong(U32,Maybe<&2,T.P>,b => Some{T.P{Con{b,vs},"Z"}},a,v,add_left_zero(v))

def fuel(+w: Nat,h: N.le(w,8n)) -> {Nat.add(1n+w,Nat.sub(9n,w)) == 10n : Nat}:
  +e = N.le_trans(w,8n,9n,h,{==})
  Equal.cong(Nat,Nat,v => 1n+v,Nat.add(w,Nat.sub(9n,w)),9n,
    Equal.trans(Nat,Nat.add(w,Nat.sub(9n,w)),Nat.add(Nat.sub(9n,w),w),9n,N.add_comm(w,Nat.sub(9n,w)),N.sub_add_cancel(9n,w,e)))

def trim_value(+x: U32,+u: U32,h: {U32.is_eq(U32.mod(x,10),0) == True{} : Bool}) ->
  {U32.mul(U32.div(x,10),U32.mul(10,u)) == U32.mul(x,u) : U32}:
  +q = U32.div(x,10)
  +p = U32.mul(q,10)
  +d = U32.mod(x,10)
  +ed = P.zero(d,h)
  +e = Equal.trans(U32,p,U32.add(p,0),x,Equal.sym(U32,U32.add(p,0),p,End.u32_zero(p)),
    (%ed : {U32.add(p,_) == x : U32}; L.u32_div_mul_add_mod(x,10,{==})))
  %R.assoc32(q,10,u) : {_ == U32.mul(x,u) : U32}
  Equal.cong(U32,U32,v => U32.mul(v,u),p,x,e)

def trim(w: Nat,z: Bool,+x: U32,+m: U32,+u: U32,+vs: List<&2,U32>,
  eq: {U32.is_eq(U32.mod(x,10),0) == z : Bool},ws: F.weights(w,m,u),+bound: N.le(w,8n),hf: P.fits(1n+w,x)) ->
  {read(P.cat(T.frac.go(w,z,x,1n+w),"Z"),m,vs) == Some{T.P{Con{U32.mul(x,u),vs},"Z"}} : Maybe<&2,T.P>}:
  match w z:
    case 0n b: take(0n,x,m,u,vs,ws,bound,hf,{==})
    case 1n+ +j False{}:
      take(1n+j,x,m,u,vs,ws,bound,hf,fuel(1n+j,bound))
    case 1n+ +j True{}:
      +q = U32.div(x,10)
      +u1 = U32.mul(10,u)
      +str = P.cat(T.frac.go(j,U32.is_eq(U32.mod(q,10),0),q,1n+j),"Z")
      +jn = N.le_trans(j,1n+j,8n,N.le_of_lt(j,1n+j,N.lt_succ_self(j)),bound)
      %trim_value(x,u,eq) : {read(str,m,vs) == Some{T.P{Con{_,vs},"Z"}} : Maybe<&2,T.P>}
      trim(j,U32.is_eq(U32.mod(q,10),0),q,m,u1,vs,{==},shorter(j,m,u,ws),jn,hf)

def dotted(+s: String,+vs: List<&2,U32>) -> {T.secfrac(T.P{vs,SCon{'.',s}}) == read(s,100000000,vs) : Maybe<&2,T.P>}:
  match s:
    case SNil{}: {==}
    case SCon{_,_}: {==}

def replay(z: Bool,+x: U32,+vs: List<&2,U32>,h: {U32.is_eq(x,0) == z : Bool},hf: P.fits(9n,x)) ->
  {T.secfrac(T.P{vs,P.cat(Bool.pick(String,z,"",SCon{'.',T.frac.go(8n,U32.is_eq(U32.mod(x,10),0),x,9n)}),"Z")}) == Some{T.P{Con{x,vs},"Z"}} : Maybe<&2,T.P>}:
  match z:
    case True{}:
      Equal.cong(U32,Maybe<&2,T.P>,v => Some{T.P{Con{v,vs},"Z"}},0,x,Equal.sym(U32,x,0,P.zero(x,h)))
    case False{}:
      +s = P.cat(T.frac.go(8n,U32.is_eq(U32.mod(x,10),0),x,9n),"Z")
      %Equal.sym(Maybe<&2,T.P>,T.secfrac(T.P{vs,SCon{'.',s}}),read(s,100000000,vs),dotted(s,vs)) : {_ == Some{T.P{Con{x,vs},"Z"}} : Maybe<&2,T.P>}
      %mul_one(x) : {read(s,100000000,vs) == Some{T.P{Con{_,vs},"Z"}} : Maybe<&2,T.P>}
      trim(8n,U32.is_eq(U32.mod(x,10),0),x,100000000,1,vs,{==},({==},({==},({==},({==},({==},({==},({==},({==},{==})))))))),{==},hf)

def fraction(+x: U32,+vs: List<&2,U32>,h: {U32.is_lt(x,1000000000) == True{} : Bool}) ->
  {T.secfrac(T.P{vs,P.cat(T.frac(x),"Z")}) == Some{T.P{Con{x,vs},"Z"}} : Maybe<&2,T.P>}:
  replay(U32.is_eq(x,0),x,vs,{==},W.n9(x,h))
