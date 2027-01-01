import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as Nearest
import ./decimal-order-proof.bend as Canon
import ./decimal-scale-proof.bend as Scale
import ./round-normal-proof.bend as Normal
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def zero_case(h: Bool,l: Bool,+a: Nat,+b: Nat,+base: Nat,
    ae: {Nat.is_eq(a,0n) == h : Bool},be: {Nat.is_eq(b,0n) == l : Bool},pos: N.lt(0n,base)) ->
    {Nat.is_eq(Nat.add(Nat.mul(a,base),b),0n) == Bool.and(h,l) : Bool}:
  match h l:
    case True{} True{}:
      %Equal.sym(Nat,a,0n,N.eq_of_is_eq(a,0n,ae)) : {Nat.is_eq(Nat.add(Nat.mul(_,base),b),0n) == True{} : Bool}
      %Equal.sym(Nat,b,0n,N.eq_of_is_eq(b,0n,be)) : {Nat.is_eq(Nat.add(Nat.mul(0n,base),_),0n) == True{} : Bool}
      %Equal.sym(Nat,Nat.mul(0n,base),0n,N.zero_mul(base)) : {Nat.is_eq(Nat.add(_,0n),0n) == True{} : Bool}
      {==}
    case True{} False{}:
      +value = Nat.add(Nat.mul(a,base),b)
      Normal.pos_nonzero(value,N.lt_of_lt_of_le(0n,b,value,Canon.nonzero(b,be),N.le_add_left(b,Nat.mul(a,base))))
    case False{} _:
      Normal.pos_nonzero(Nat.add(Nat.mul(a,base),b),Scale.small_product(a,base,b,Canon.nonzero(a,ae),pos))

def zero_rank(+a: U32,+b: U32,+base: Nat,pos: N.lt(0n,base)) ->
    {Bool.and(U32.is_zero(a),U32.is_zero(b)) == Nat.is_eq(Nearest.rank(base,F.W2{a,b}),0n) : Bool}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +z1 = Nat.is_eq(x,0n)
  +z2 = Nat.is_eq(y,0n)
  +whole = Nat.is_eq(Nearest.rank(base,F.W2{a,b}),0n)
  %Equal.sym(Bool,U32.is_zero(a),z1,L.u32_is_eq_nat(a,0)) : {Bool.and(_,U32.is_zero(b)) == whole : Bool}
  %Equal.sym(Bool,U32.is_zero(b),z2,L.u32_is_eq_nat(b,0)) : {Bool.and(z1,_) == whole : Bool}
  Equal.sym(Bool,whole,Bool.and(z1,z2),zero_case(z1,z2,x,y,base,{==},{==},pos))

def finite(z: Bool,sub: Bool,+s: U32,+e: U32,+a: U32,+b: U32) -> F.F64:
  match z sub:
    case True{} _: F.F64.zero.sign(s)
    case False{} True{}: F.F64.pack(s,0,a,b)
    case False{} False{}: F.F64.pack(s,U32.sub(e,4096),a,b)

def finite_sub(sub: Bool,+s: U32,+e: U32,+a: U32,+b: U32) ->
    {F.round.sub(sub,s,U32.sub(e,4096),a,b) == finite(False{},sub,s,e,a,b) : F.F64}:
  match sub:
    case True{}: {==}
    case False{}: {==}

def finite_dispatch(zh: Bool,zl: Bool,+s: U32,+e: U32,+a: U32,+b: U32) ->
    {F.round.zero(zh,zl,s,e,a,b) == finite(Bool.and(zh,zl),U32.is_lt(a,1048576),s,e,a,b) : F.F64}:
  match zh zl:
    case True{} True{}: {==}
    case True{} False{}: finite_sub(U32.is_lt(a,1048576),s,e,a,b)
    case False{} _: finite_sub(U32.is_lt(a,1048576),s,e,a,b)

def finish(big: Bool,+zero: Bool,+sub: Bool,+s: U32,+e: U32,+a: U32,+b: U32) -> F.F64:
  match big:
    case True{}: F.F64.inf.sign(s)
    case False{}: finite(zero,sub,s,e,a,b)

def dispatch_inf(big: Bool,+s: U32,+e: U32,+a: U32,+b: U32) ->
    {F.round.inf(big,s,e,a,b) == finish(big,Bool.and(U32.is_zero(a),U32.is_zero(b)),U32.is_lt(a,1048576),s,e,a,b) : F.F64}:
  match big:
    case True{}: {==}
    case False{}: finite_dispatch(U32.is_zero(a),U32.is_zero(b),s,e,a,b)

def exponent_cut(+e: U32,+bias: Nat,+limit: Nat,+bias_eq: {U32.to_nat(4096) == bias : Nat},cut_eq: {U32.to_nat(2047) == limit : Nat},
    room: N.le(bias,U32.to_nat(e))) ->
    {U32.is_ge(U32.sub(e,4096),2047) == Bool.not(Nat.is_lt(Nat.sub(U32.to_nat(e),bias),limit)) : Bool}:
  +x = U32.sub(e,4096)
  +p = U32.to_nat(x)
  +diff = Nat.sub(U32.to_nat(e),bias)
  +in_range : N.le(U32.to_nat(4096),U32.to_nat(e)) = (%Equal.sym(Nat,U32.to_nat(4096),bias,bias_eq) : N.le(_,U32.to_nat(e)); room)
  +val : {p == diff : Nat} = Equal.trans(Nat,p,Nat.sub(U32.to_nat(e),U32.to_nat(4096)),diff,L.u32_sub_nat(e,4096,in_range),
    Equal.cong(Nat,Nat,n => Nat.sub(U32.to_nat(e),n),U32.to_nat(4096),bias,bias_eq))
  %Equal.sym(Bool,U32.is_ge(x,2047),Bool.not(U32.is_lt(x,2047)),Nearest.ov_equiv(U32.cmp(x,2047))) :
    {_ == Bool.not(Nat.is_lt(diff,limit)) : Bool}
  %Equal.sym(Bool,U32.is_lt(x,2047),Nat.is_lt(p,U32.to_nat(2047)),L.u32_is_lt_nat(x,2047)) :
    {Bool.not(_) == Bool.not(Nat.is_lt(diff,limit)) : Bool}
  %val : {Bool.not(Nat.is_lt(p,U32.to_nat(2047))) == Bool.not(Nat.is_lt(_,limit)) : Bool}
  %cut_eq : {Bool.not(Nat.is_lt(p,U32.to_nat(2047))) == Bool.not(Nat.is_lt(p,_)) : Bool}
  {==}

def exact(+s: U32,+e: U32,+a: U32,+b: U32,+base: Nat,+hidden: Nat,+bias: Nat,+max: Nat,
    word: {L.pow2(32n) == base : Nat},hidden_word: {U32.to_nat(1048576) == hidden : Nat},pos: N.lt(0n,base),
    bias_word: {U32.to_nat(4096) == bias : Nat},max_word: {U32.to_nat(2047) == max : Nat},e_fit: N.le(bias,U32.to_nat(e))) ->
    {F.round.pack(s,e,a,b) == finish(Bool.not(Nat.is_lt(Nat.sub(U32.to_nat(e),bias),max)),
      Nat.is_eq(Nearest.rank(base,F.W2{a,b}),0n),Nat.is_lt(Nearest.rank(base,F.W2{a,b}),Nat.mul(hidden,base)),s,e,a,b) : F.F64}:
  +big = U32.is_ge(U32.sub(e,4096),2047)
  +whole = Nearest.rank(base,F.W2{a,b})
  +overflow = Bool.not(Nat.is_lt(Nat.sub(U32.to_nat(e),bias),max))
  +zero = Bool.and(U32.is_zero(a),U32.is_zero(b))
  +sub = U32.is_lt(a,1048576)
  %Nearest.rank_cut(a,b,1048576,hidden,base,word,hidden_word) :
    {F.round.pack(s,e,a,b) == finish(overflow,Nat.is_eq(whole,0n),_,s,e,a,b) : F.F64}
  %zero_rank(a,b,base,pos) : {F.round.pack(s,e,a,b) == finish(overflow,_,sub,s,e,a,b) : F.F64}
  %exponent_cut(e,bias,max,bias_word,max_word,e_fit) : {F.round.pack(s,e,a,b) == finish(_,zero,sub,s,e,a,b) : F.F64}
  dispatch_inf(big,s,e,a,b)
