import Base
import ./mul-round-constants-proof.bend as Known
import ./mul-exponent-proof.bend as Exp
import ./decimal-limb-proof.bend as Big
import ./decimal-fast-floor-proof.bend as Cast
import ./decimal-midpoint-transfer-proof.bend as Sums
import ./decimal-estimate-room-proof.bend as Pow
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def add_bounded(+a: U32,+b: U32,+sum: U32,+base: Nat,+n: Nat,word: {L.pow2(32n) == base : Nat},
    a_fit: N.le(U32.to_nat(a),n),b_fit: N.le(U32.to_nat(b),n),bound: N.lt(Nat.add(n,n),base),
    bits: {U32.add(a,b) == sum : U32}) -> {Nat.add(U32.to_nat(a),U32.to_nat(b)) == U32.to_nat(sum) : Nat}:
  +u = U32.to_nat(a)
  +v = U32.to_nat(b)
  +x = Nat.add(u,v)
  +p = Nat.add(n,v)
  +j = Nat.add(n,n)
  +le = N.le_trans(x,p,j,N.add_le_add_right(u,n,v,a_fit),N.add_le_add_left(v,n,n,b_fit))
  +rank = L.u32_add_nat(a,b,Big.below_word(x,base,word,N.lt_of_le_of_lt(x,j,base,le,bound)))
  +actual = U32.to_nat(U32.add(a,b))
  Equal.trans(Nat,x,actual,U32.to_nat(sum),Equal.sym(Nat,actual,x,rank),Equal.cong(U32,Nat,U32.to_nat,U32.add(a,b),sum,bits))

def add_peak(+base: Nat,+word: {L.pow2(32n) == base : Nat}) -> {Nat.add(116n,U32.to_nat(6143)) == U32.to_nat(6259) : Nat}:
  +n = U32.to_nat(6143)
  +lt : N.lt(n,U32.to_nat(8192)) = (%L.u32_is_lt_nat(6143,8192) : {_ == True{} : Bool}; {==})
  +power : {U32.to_nat(8192) == L.pow2(13n) : Nat} = (%Equal.sym(U32,8192,U32.shln(1,13n),{==}) : {U32.to_nat(_) == L.pow2(13n) : Nat}; Field.shln_one_nat(13n,{==}))
  +bound = Exp.doubled_room(n,13n,base,Cast.lt_right_at(n,U32.to_nat(8192),L.pow2(13n),power,lt),
    Cast.lt_right_at(L.pow2(14n),L.pow2(32n),base,word,Field.pow2_lt(14n,32n,{==})))
  +lhs = Nat.add(116n,n)
  +mid = Nat.add(U32.to_nat(116),n)
  Equal.trans(Nat,lhs,mid,U32.to_nat(6259),Equal.cong(Nat,Nat,k => Nat.add(k,n),116n,U32.to_nat(116),{==}),
    add_bounded(116,6143,6259,base,n,word,Exp.literal_le(116,6143,{==}),N.le_refl(n),bound,{==}))

type Scale<-bias: Nat,-mid: Nat,-coarse: Nat,-fine: Nat,-zp: Nat,-op: Nat> is Data:
  Scale{split: {Nat.add(U32.to_nat(1075),mid) == bias : Nat},stride: {Nat.add(fine,U32.to_nat(1)) == coarse : Nat},
    steps: {L.pow2(coarse) == Nat.double(L.pow2(fine)) : Nat},position: {Nat.add(coarse,U32.to_nat(4096)) == mid : Nat},
    floor: {Nat.add(U32.to_nat(4096),U32.to_nat(1)) == U32.to_nat(4097) : Nat},
    zero_scale: {Nat.add(Nat.add(coarse,U32.to_nat(4097)),zp) == Nat.add(0n,Nat.add(1n,bias)) : Nat},
    sub_scale: {Nat.add(Nat.add(coarse,U32.to_nat(4097)),U32.to_nat(0)) == Nat.add(mid,U32.to_nat(1)) : Nat},
    overflow_edge: {Nat.add(U32.to_nat(4096),U32.to_nat(2047)) == U32.to_nat(6143) : Nat},
    overflow_scale: {Nat.add(116n,U32.to_nat(6143)) == Nat.add(bias,Nat.add(54n,op)) : Nat},
    pred: {U32.to_nat(6143) == 1n+U32.to_nat(6142) : Nat},
    tie: {Nat.add(Nat.add(coarse,U32.to_nat(6142)),0n) == Nat.add(op,Nat.add(1n,bias)) : Nat}}

def zero_scale(+base: Nat,+word: {L.pow2(32n) == base : Nat}) ->
    {Nat.add(Nat.add(64n,U32.to_nat(4097)),1075n) == Nat.add(0n,Nat.add(1n,U32.to_nat(5235))) : Nat}:
  +x = Nat.add(64n,U32.to_nat(4097))
  +b = Nat.add(1n,U32.to_nat(5235))
  +mid = U32.to_nat(4161)
  +z = U32.to_nat(5236)
  +step = Equal.cong(Nat,Nat,t => Nat.add(t,1075n),x,mid,Known.add_known(64,4097,4161,base,word,{==},{==},{==}))
  Equal.trans(Nat,Nat.add(x,1075n),Nat.add(mid,1075n),b,step,
    Equal.trans(Nat,Nat.add(mid,1075n),z,b,Known.add_known(4161,1075,5236,base,word,{==},{==},{==}),
      Equal.sym(Nat,b,z,Known.add_known(1,5235,5236,base,word,{==},{==},{==}))))

def overflow_scale(+base: Nat,+word: {L.pow2(32n) == base : Nat}) ->
    {Nat.add(116n,U32.to_nat(6143)) == Nat.add(U32.to_nat(5235),Nat.add(54n,970n)) : Nat}:
  +x = Nat.add(116n,U32.to_nat(6143))
  +b = U32.to_nat(5235)
  +y = Nat.add(54n,970n)
  +z = U32.to_nat(1024)
  +v = U32.to_nat(6259)
  Equal.trans(Nat,x,v,Nat.add(b,y),add_peak(base,word),
    Equal.trans(Nat,v,Nat.add(b,z),Nat.add(b,y),Equal.sym(Nat,Nat.add(b,z),v,Known.add_known(5235,1024,6259,base,word,{==},{==},{==})),
      Equal.cong(Nat,Nat,t => Nat.add(b,t),z,y,Equal.sym(Nat,y,z,Known.add_known(54,970,1024,base,word,{==},{==},{==})))))

def tie_scale(+base: Nat,+word: {L.pow2(32n) == base : Nat}) ->
    {Nat.add(Nat.add(64n,U32.to_nat(6142)),0n) == Nat.add(970n,Nat.add(1n,U32.to_nat(5235))) : Nat}:
  +x = Nat.add(64n,U32.to_nat(6142))
  +b = Nat.add(1n,U32.to_nat(5235))
  +y = Nat.add(970n,b)
  +z = U32.to_nat(5236)
  +v = U32.to_nat(6206)
  +rhs = Equal.trans(Nat,y,Nat.add(970n,z),v,Equal.cong(Nat,Nat,t => Nat.add(970n,t),b,z,Known.add_known(1,5235,5236,base,word,{==},{==},{==})),
    Equal.trans(Nat,Nat.add(970n,z),Nat.add(U32.to_nat(970),z),v,
      Equal.cong(Nat,Nat,k => Nat.add(k,z),970n,U32.to_nat(970),{==}),Known.add_known(970,5236,6206,base,word,{==},{==},{==})))
  +nat64 = Nat.add(U32.to_nat(64),U32.to_nat(6142))
  +lhs = Equal.trans(Nat,x,nat64,v,Equal.cong(Nat,Nat,k => Nat.add(k,U32.to_nat(6142)),64n,U32.to_nat(64),{==}),
    Known.add_known(64,6142,6206,base,word,{==},{==},{==}))
  Equal.trans(Nat,Nat.add(x,0n),x,y,N.add_zero(x),Equal.trans(Nat,x,v,y,lhs,Equal.sym(Nat,y,v,rhs)))

def sub_scale(+base: Nat,+word: {L.pow2(32n) == base : Nat}) ->
    {Nat.add(Nat.add(64n,U32.to_nat(4097)),U32.to_nat(0)) == Nat.add(U32.to_nat(4160),U32.to_nat(1)) : Nat}:
  +x = Nat.add(64n,U32.to_nat(4097))
  +y = Nat.add(U32.to_nat(4160),U32.to_nat(1))
  +k = U32.to_nat(4161)
  Equal.trans(Nat,Nat.add(x,0n),x,y,N.add_zero(x),Equal.trans(Nat,x,k,y,Known.add_known(64,4097,4161,base,word,{==},{==},{==}),
    Equal.sym(Nat,y,k,Known.add_known(4160,1,4161,base,word,{==},{==},{==}))))

def step_power(+prev: Nat,+next: Nat,step: {1n+prev == next : Nat}) -> {L.pow2(next) == Nat.double(L.pow2(prev)) : Nat}:
  +p = L.pow2(prev)
  +product = Nat.mul(L.pow2(1n),p)
  +sum = Nat.add(p,p)
  +expanded : {product == sum : Nat} = Equal.cong(Nat,Nat,k => Nat.add(p,k),Nat.mul(1n,p),p,N.one_mul(p))
  Equal.trans(Nat,L.pow2(next),product,Nat.double(p),Equal.sym(Nat,product,L.pow2(next),Pow.split_power(1n,prev,next,step)),
    Equal.trans(Nat,product,sum,Nat.double(p),expanded,N.double_eq_add_sym(p)))

def native(+base: Nat,+word: {L.pow2(32n) == base : Nat}) -> Scale<U32.to_nat(5235),U32.to_nat(4160),64n,63n,1075n,970n>:
  +at = Nat.add(64n,U32.to_nat(4096))
  +rank = Nat.add(U32.to_nat(64),U32.to_nat(4096))
  +position = Equal.trans(Nat,at,rank,U32.to_nat(4160),Equal.cong(Nat,Nat,k => Nat.add(k,U32.to_nat(4096)),64n,U32.to_nat(64),{==}),
    Known.add_known(64,4096,4160,base,word,{==},{==},{==}))
  Scale{Known.add_known(1075,4160,5235,base,word,{==},{==},{==}),{==},step_power(63n,64n,{==}),position,
    Known.add_known(4096,1,4097,base,word,{==},{==},{==}),zero_scale(base,word),sub_scale(base,word),Known.add_known(4096,2047,6143,base,word,{==},{==},{==}),
    overflow_scale(base,word),Equal.sym(Nat,1n+U32.to_nat(6142),U32.to_nat(6143),Known.add_known(1,6142,6143,base,word,{==},{==},{==})),tie_scale(base,word)}
