import Base
import ./distance-metric-proof.bend as Eq
import ../bytes/decimal-proof.bend as B
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def word_refl(+q: U32) -> {U32.is_eq(q,q) == True{} : Bool}:
  +n = U32.to_nat(q)
  Equal.trans(Bool,U32.is_eq(q,q),Nat.is_eq(n,n),True{},Eq.word_same(q,q),Eq.eq_refl(n))

def decode_shift(+x: U32,+b: U32,+n: Nat,+m: Nat,+e: {Nat.add(U32.to_nat(b),U32.to_nat(x)) == m : Nat},
  h: N.lt(m,L.pow2(32n)),eq: {Nat.sub(m,U32.to_nat(b)) == n : Nat},en: {n == U32.to_nat(x) : Nat}) ->
  {U32.sub(U32.add(b,x),b) == x : U32}:
  +a = U32.to_nat(b)
  +c = U32.to_nat(x)
  +w = U32.add(b,x)
  +max = L.pow2(32n)
  +we = Equal.trans(Nat,U32.to_nat(w),Nat.add(a,c),m,L.u32_add_nat(b,x,L.lt_rw(Nat.add(a,c),m,max,e,h)),e)
  +lower : N.le(a,U32.to_nat(w)) =
    (%Equal.sym(Nat,U32.to_nat(w),m,we) : N.le(a,_); %e : N.le(a,_); N.le_add_right(a,c))
  +sub = Equal.trans(Nat,U32.to_nat(U32.sub(w,b)),Nat.sub(U32.to_nat(w),a),Nat.sub(m,a),L.u32_sub_nat(w,b,lower),
    Equal.cong(Nat,Nat,k => Nat.sub(k,a),U32.to_nat(w),m,we))
  L.u32_to_nat_inj(U32.sub(w,b),x,Equal.trans(Nat,U32.to_nat(U32.sub(w,b)),Nat.sub(m,a),c,sub,Equal.trans(Nat,Nat.sub(m,a),n,c,eq,en)))

def digit(+r: U32,+cap: Nat,+word_limit: {cap == L.pow2(32n) : Nat},+fit: N.lt(58n,cap),h: N.lt(U32.to_nat(r),10n)) ->
  {U32.sub(U32.add(48,r),48) == r : U32}:
  +n = U32.to_nat(r)
  +m = Nat.add(48n,n)
  +lo = N.add_lt_add_left(n,10n,48n,h)
  +hi = N.lt_trans(m,58n,cap,lo,fit)
  +room : N.lt(m,L.pow2(32n)) = (%word_limit : N.lt(m,_); hi)
  +e = Equal.trans(Nat,Nat.sub(m,48n),Nat.sub(Nat.add(n,48n),48n),n,
    Equal.cong(Nat,Nat,k => Nat.sub(k,48n),m,Nat.add(n,48n),N.add_comm(48n,n)),N.add_sub_cancel(n,48n))
  decode_shift(r,48,n,m,{==},room,e,{==})

def read_digit(+n: U32,+r: U32,+q: U32,+tail: String,decoded: {U32.sub(U32.add(48,r),48) == r : U32},
  joined: {U32.add(U32.mul(q,10),r) == n : U32},divided: {U32.div(n,10) == q : U32}) ->
  {U32.read.go(SCon{Chr{U32.add(48,r)},tail},q) == U32.read.go(tail,n) : Maybe<&2,U32>}:
  %Equal.sym(U32,U32.sub(U32.add(48,r),48),r,decoded) : {U32.read.if(tail,U32.add(U32.mul(q,10),_),U32.is_eq(U32.div(U32.add(U32.mul(q,10),_),10),q)) == U32.read.go(tail,n) : Maybe<&2,U32>}
  %Equal.sym(U32,U32.add(U32.mul(q,10),r),n,joined) : {U32.read.if(tail,_,U32.is_eq(U32.div(_,10),q)) == U32.read.go(tail,n) : Maybe<&2,U32>}
  %Equal.sym(U32,U32.div(n,10),q,divided) : {U32.read.if(tail,n,U32.is_eq(_,q)) == U32.read.go(tail,n) : Maybe<&2,U32>}
  %Equal.sym(Bool,U32.is_eq(q,q),True{},word_refl(q)) : {U32.read.if(tail,n,_) == U32.read.go(tail,n) : Maybe<&2,U32>}
  {==}

def zero(+n: U32,h: {U32.is_zero(n) == True{} : Bool}) -> {n == 0 : U32}:
  L.u32_to_nat_inj(n,0,Eq.eq_true(U32.to_nat(n),0n,
    Equal.trans(Bool,Nat.is_eq(U32.to_nat(n),0n),U32.is_zero(n),True{},
      Equal.sym(Bool,U32.is_zero(n),Nat.is_eq(U32.to_nat(n),0n),Eq.word_same(n,0)),h)))

def read_remainder(+n: U32,+tail: String,h: N.lt(U32.to_nat(U32.mod(n,10)),10n)) ->
  {U32.read.go(SCon{Chr{U32.add(48,U32.mod(n,10))},tail},U32.div(n,10)) == U32.read.go(tail,n) : Maybe<&2,U32>}:
  read_digit(n,U32.mod(n,10),U32.div(n,10),tail,digit(U32.mod(n,10),L.pow2(32n),{==},{==},h),
    L.u32_div_mul_add_mod(n,10,{==}),{==})

def read_step(+n: U32,+tail: String,p: {Nat.add(Nat.mul(U32.to_nat(U32.div(n,10)),10n),U32.to_nat(U32.mod(n,10))) == U32.to_nat(n) : Nat} & N.lt(U32.to_nat(U32.mod(n,10)),10n)) ->
  {U32.read.go(SCon{Chr{U32.add(48,U32.mod(n,10))},tail},U32.div(n,10)) == U32.read.go(tail,n) : Maybe<&2,U32>}:
  (_,hr) = p
  read_remainder(n,tail,hr)

def go(+f: Nat, z: Bool,+n: U32,+suffix: String,
  +ez: {U32.is_zero(n) == z : Bool},h: {B.divide(f,n) == 0 : U32}) ->
  {U32.read.go(U32.show.go(f,n,suffix),0) == U32.read.go(suffix,n) : Maybe<&2,U32>}:
  match f z:
    case 0n _:
      %Equal.sym(U32,n,0,h) : {U32.read.go(suffix,0) == U32.read.go(suffix,_) : Maybe<&2,U32>}
      {==}
    case 1n+p True{}:
      %Equal.sym(Bool,U32.is_zero(n),True{},ez) :
        {U32.read.go(U32.show.fin(p,suffix,n,_),0) == U32.read.go(suffix,n) : Maybe<&2,U32>}
      %Equal.sym(U32,n,0,zero(n,ez)) : {U32.read.go(suffix,0) == U32.read.go(suffix,_) : Maybe<&2,U32>}
      {==}
    case 1n+p False{}:
      +q = U32.div(n,10)
      +r = U32.mod(n,10)
      +next : String = SCon{Chr{U32.add(48,r)},suffix}
      %Equal.sym(Bool,U32.is_zero(n),False{},ez) :
        {U32.read.go(U32.show.fin(p,suffix,n,_),0) == U32.read.go(suffix,n) : Maybe<&2,U32>}
      Equal.trans(Maybe<&2,U32>,U32.read.go(U32.show.go(p,q,next),0),U32.read.go(next,q),U32.read.go(suffix,n),
        go(p,U32.is_zero(q),q,next,{==},h),read_step(n,suffix,L.u32_divmod_nat(n,10,{==})))

def show_if(z: Bool,+n: U32,e: {U32.is_zero(n) == z : Bool}) -> {U32.read.go(U32.show.if(n,z),0) == Some{n} : Maybe<&2,U32>}:
  match z:
    case True{}:
      %Equal.sym(U32,n,0,zero(n,e)) : {Some{0} == Some{_} : Maybe<&2,U32>}
      {==}
    case False{}:
      go(10n,False{},n,SNil{},e,B.zero_of_le(B.divide(10n,n),B.divide_zero(n)))
def shown(+n: U32) -> {U32.read.go(U32.show(n),0) == Some{n} : Maybe<&2,U32>}:
  show_if(U32.is_zero(n),n,{==})

