import Base
import ./mul-round-constants-proof.bend as Known
import ./mul-exponent-proof.bend as Exp
import ./decimal-limb-proof.bend as Big
import ./decimal-fast-floor-proof.bend as Cast
import ./decimal-midpoint-transfer-proof.bend as Sums
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def add_peak(+base: Nat,+word: {L.pow2(32n) == base : Nat}) -> {Nat.add(116n,U32.to_nat(6143)) == U32.to_nat(6259) : Nat}:
  +a = U32.to_nat(116)
  +b = U32.to_nat(6143)
  +n = U32.to_nat(8192)
  +p = Nat.add(n,n)
  +x = Nat.add(a,b)
  +head = N.add_le_add_right(a,n,b,Exp.literal_le(116,8192,{==}))
  +tail = N.add_le_add_left(b,n,n,Exp.literal_le(6143,8192,{==}))
  +le = N.le_trans(x,Nat.add(n,b),p,head,tail)
  +small : N.lt(n,U32.to_nat(16384)) = (%L.u32_is_lt_nat(8192,16384) : {_ == True{} : Bool}; {==})
  +power : {U32.to_nat(16384) == L.pow2(14n) : Nat} = Field.shln_one_nat(14n,{==})
  +bound = Exp.doubled_room(n,14n,base,Cast.lt_right_at(n,U32.to_nat(16384),L.pow2(14n),power,small),
    Cast.lt_right_at(L.pow2(15n),L.pow2(32n),base,word,Field.pow2_lt(15n,32n,{==})))
  +fit = N.lt_of_le_of_lt(x,p,base,le,bound)
  +native = L.u32_add_nat(116,6143,Big.below_word(x,base,word,fit))
  Equal.sym(Nat,U32.to_nat(6259),x,native)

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
    Known.add_known(970,5236,6206,base,word,{==},{==},{==}))
  Equal.trans(Nat,Nat.add(x,0n),x,y,N.add_zero(x),Equal.trans(Nat,x,v,y,Known.add_known(64,6142,6206,base,word,{==},{==},{==}),Equal.sym(Nat,y,v,rhs)))

def sub_scale(+base: Nat,+word: {L.pow2(32n) == base : Nat}) ->
    {Nat.add(Nat.add(64n,U32.to_nat(4097)),U32.to_nat(0)) == Nat.add(U32.to_nat(4160),U32.to_nat(1)) : Nat}:
  +x = Nat.add(64n,U32.to_nat(4097))
  +y = Nat.add(U32.to_nat(4160),U32.to_nat(1))
  +k = U32.to_nat(4161)
  Equal.trans(Nat,Nat.add(x,0n),x,y,N.add_zero(x),Equal.trans(Nat,x,k,y,Known.add_known(64,4097,4161,base,word,{==},{==},{==}),
    Equal.sym(Nat,y,k,Known.add_known(4160,1,4161,base,word,{==},{==},{==}))))

def native(+base: Nat,+word: {L.pow2(32n) == base : Nat}) -> Scale<U32.to_nat(5235),U32.to_nat(4160),64n,63n,1075n,970n>:
  Scale{Known.add_known(1075,4160,5235,base,word,{==},{==},{==}),{==},{==},Known.add_known(64,4096,4160,base,word,{==},{==},{==}),
    Known.add_known(4096,1,4097,base,word,{==},{==},{==}),zero_scale(base,word),sub_scale(base,word),Known.add_known(4096,2047,6143,base,word,{==},{==},{==}),
    overflow_scale(base,word),Equal.sym(Nat,1n+U32.to_nat(6142),U32.to_nat(6143),Known.add_known(1,6142,6143,base,word,{==},{==},{==})),tie_scale(base,word)}
