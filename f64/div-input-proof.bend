import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import ./div-restoring-proof.bend as Div
import ./restoring-prefix-proof.bend as P
import ./restoring-word-proof.bend as WordOps
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The rank of the integer prefix when the cut lies in the low limb.
def low_prefix(+h: Nat,+l: Nat,+span: Nat,+step: Nat,+pos: N.lt(0n,span)) ->
    {Nat.div(Q.push(Nat.mul(step,span),h,l),span) == Q.push(step,h,Nat.div(l,span)) : Nat}:
  +head = Nat.mul(h,step)
  +lo = Nat.div(l,span)
  +r = Nat.mod(l,span)
  +q = Nat.add(head,lo)
  +x = Q.push(Nat.mul(step,span),h,l)
  +eq : {Nat.add(Nat.mul(q,span),r) == x : Nat} =
    (%Equal.sym(Nat,Nat.mul(q,span),Nat.add(Nat.mul(head,span),Nat.mul(lo,span)),N.add_mul(head,lo,span)) : {Nat.add(_,r) == x : Nat}
     %N.add_assoc_sym(Nat.mul(head,span),Nat.mul(lo,span),r) : {_ == x : Nat}
     %Equal.sym(Nat,Nat.add(Nat.mul(lo,span),r),l,P.split(l,span)) : {Nat.add(Nat.mul(head,span),_) == x : Nat}
     Equal.cong(Nat,Nat,z => Nat.add(z,l),Nat.mul(head,span),Nat.mul(h,Nat.mul(step,span)),N.mul_assoc(h,step,span)))
  Equal.sym(Nat,q,Nat.div(x,span),L.div_unique(span,q,r,x,pos,P.mod_fit(span,l,pos),eq))

def even_mod(+h: Nat,+l: Nat,+w: Nat) -> {Nat.mod(Q.push(Nat.double(w),h,l),2n) == Nat.mod(l,2n) : Nat}:
  +s = Nat.mul(h,w)
  %P.double_span(w) : {Nat.mod(Q.push(_,h,l),2n) == Nat.mod(l,2n) : Nat}
  %N.mul_assoc(h,2n,w) : {Nat.mod(Nat.add(_,l),2n) == Nat.mod(l,2n) : Nat}
  %Equal.sym(Nat,Nat.mul(h,2n),Nat.mul(2n,h),N.mul_comm(h,2n)) : {Nat.mod(Nat.add(Nat.mul(_,w),l),2n) == Nat.mod(l,2n) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.mul(2n,h),w),Nat.mul(2n,s),N.mul_assoc(2n,h,w)) : {Nat.mod(Nat.add(_,l),2n) == Nat.mod(l,2n) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.mul(2n,s),l),Nat.add(l,Nat.mul(2n,s)),N.add_comm(Nat.mul(2n,s),l)) : {Nat.mod(_,2n) == Nat.mod(l,2n) : Nat}
  N.add_mul_mod_self_left(l,2n,s)

def word_nat(+w: U32,+k: Nat) -> {U32.to_nat(U32.and(U32.shrn(w,k),1)) == Nat.mod(Nat.div(U32.to_nat(w),L.pow2(k)),2n) : Nat}:
  +s = U32.shrn(w,k)
  %Field.shrn_nat(w,k) : {U32.to_nat(U32.and(s,1)) == Nat.mod(_,2n) : Nat}
  Field.mask_mod(s,1,{==})

def rank_parity_low(+base: Nat,+h: Nat,+l: Nat,+k: Nat,+gap: Nat,+word: {L.pow2(32n) == base : Nat},
    count: {Nat.add(1n+gap,k) == 32n : Nat}) ->
    {Nat.mod(Nat.div(Q.push(base,h,l),L.pow2(k)),2n) == Nat.mod(Nat.div(l,L.pow2(k)),2n) : Nat}:
  +span = L.pow2(k)
  +step = L.pow2(1n+gap)
  +prod = Nat.mul(step,span)
  +eq = Equal.trans(Nat,base,L.pow2(32n),prod,Equal.sym(Nat,L.pow2(32n),base,word),
    (%count : {L.pow2(_) == prod : Nat}; Field.pow2_add(1n+gap,k)))
  %Equal.sym(Nat,base,prod,eq) : {Nat.mod(Nat.div(Q.push(_,h,l),span),2n) == Nat.mod(Nat.div(l,span),2n) : Nat}
  %Equal.sym(Nat,Nat.div(Q.push(prod,h,l),span),Q.push(step,h,Nat.div(l,span)),low_prefix(h,l,span,step,Field.pow2_pos(k))) :
    {Nat.mod(_,2n) == Nat.mod(Nat.div(l,span),2n) : Nat}
  even_mod(h,Nat.div(l,span),L.pow2(gap))

def rank_prefix_high(+base: Nat,+h: U32,+l: U32,+k: Nat,+j: Nat,+word: {L.pow2(32n) == base : Nat},
    shift: {Nat.add(j,32n) == k : Nat}) -> {Nat.div(W.rank(base,F.W2{h,l}),L.pow2(k)) == Nat.div(U32.to_nat(h),L.pow2(j)) : Nat}:
  +x = W.rank(base,F.W2{h,l})
  +s = L.pow2(j)
  +bp : N.lt(0n,base) = (%word : N.lt(0n,_); Field.pow2_pos(32n))
  +one = L.div_unique(base,U32.to_nat(h),U32.to_nat(l),x,bp,WordOps.word_below(l,base,word),{==})
  %shift : {Nat.div(x,L.pow2(_)) == Nat.div(U32.to_nat(h),s) : Nat}
  %Equal.sym(Nat,L.pow2(Nat.add(j,32n)),Nat.mul(s,L.pow2(32n)),Field.pow2_add(j,32n)) : {Nat.div(x,_) == Nat.div(U32.to_nat(h),s) : Nat}
  %Equal.sym(Nat,L.pow2(32n),base,word) : {Nat.div(x,Nat.mul(s,_)) == Nat.div(U32.to_nat(h),s) : Nat}
  %Equal.sym(Nat,U32.to_nat(h),Nat.div(x,base),one) : {Nat.div(x,Nat.mul(s,base)) == Nat.div(_,s) : Nat}
  P.div_product(x,s,base,Field.pow2_pos(j),bp)

def subtract_rank(+n: U32,+cut: U32,+a: Nat,+b: Nat,+ne: {U32.to_nat(n) == a : Nat},+ce: {U32.to_nat(cut) == b : Nat},+le: N.le(b,a)) ->
    {U32.to_nat(U32.sub(n,cut)) == Nat.sub(a,b) : Nat}:
  %ne : {U32.to_nat(U32.sub(n,cut)) == Nat.sub(_,b) : Nat}
  %ce : {U32.to_nat(U32.sub(n,cut)) == Nat.sub(U32.to_nat(n),_) : Nat}
  L.u32_sub_nat(n,cut,(%Equal.sym(Nat,U32.to_nat(n),a,ne) : N.le(U32.to_nat(cut),_);
    %Equal.sym(Nat,U32.to_nat(cut),b,ce) : N.le(_,a); le))

def word_bit_at(low: Bool,+base: Nat,+h: U32,+l: U32,+n: U32,+k: Nat,+word: {L.pow2(32n) == base : Nat},
    +index: {U32.to_nat(n) == k : Nat},test: {Nat.is_lt(k,32n) == low : Bool}) ->
    {U32.to_nat(F.W2.bit.at(low,n,h,l)) == Nat.mod(Nat.div(W.rank(base,F.W2{h,l}),L.pow2(k)),2n) : Nat}:
  match low:
    case True{}:
      +g = Nat.sub(32n,1n+k)
      +inside = N.succ_le_of_lt(k,32n,test)
      +count : {Nat.add(1n+g,k) == 32n : Nat} =
        Equal.trans(Nat,Nat.add(1n+g,k),Nat.add(g,1n+k),32n,N.add_succ_sym(g,k),N.sub_add_cancel(32n,1n+k,inside))
      +eq = rank_parity_low(base,U32.to_nat(h),U32.to_nat(l),k,g,word,count)
      %Equal.sym(Nat,Nat.mod(Nat.div(W.rank(base,F.W2{h,l}),L.pow2(k)),2n),Nat.mod(Nat.div(U32.to_nat(l),L.pow2(k)),2n),eq) :
        {U32.to_nat(F.W2.bit.at(True{},n,h,l)) == _ : Nat}
      %Equal.sym(Nat,U32.to_nat(n),k,index) : {U32.to_nat(U32.and(U32.shrn(l,_),1)) == Nat.mod(Nat.div(U32.to_nat(l),L.pow2(k)),2n) : Nat}
      word_nat(l,k)
    case False{}:
      +j = Nat.sub(k,32n)
      +le = N.le_of_not_lt(k,32n,test)
      +eq = rank_prefix_high(base,h,l,k,j,word,N.sub_add_cancel(k,32n,le))
      %Equal.sym(Nat,Nat.div(W.rank(base,F.W2{h,l}),L.pow2(k)),Nat.div(U32.to_nat(h),L.pow2(j)),eq) :
        {U32.to_nat(F.W2.bit.at(False{},n,h,l)) == Nat.mod(_,2n) : Nat}
      %Equal.sym(Nat,U32.to_nat(U32.sub(n,32)),j,subtract_rank(n,32,k,32n,index,{==},le)) :
        {U32.to_nat(U32.and(U32.shrn(h,_),1)) == Nat.mod(Nat.div(U32.to_nat(h),L.pow2(j)),2n) : Nat}
      word_nat(h,j)

def word_bit(+base: Nat,w: F.W2,+n: U32,+k: Nat,word: {L.pow2(32n) == base : Nat},+index: {U32.to_nat(n) == k : Nat}) ->
    {U32.to_nat(F.W2.bit(w,n)) == Nat.mod(Nat.div(W.rank(base,w),L.pow2(k)),2n) : Nat}:
  match w:
    case F.W2{+h,+l}:
      +flag = Equal.trans(Bool,Nat.is_lt(k,32n),Nat.is_lt(U32.to_nat(n),32n),U32.is_lt(n,32),
        Equal.cong(Nat,Bool,x => Nat.is_lt(x,32n),k,U32.to_nat(n),Equal.sym(Nat,U32.to_nat(n),k,index)),
        Equal.sym(Bool,U32.is_lt(n,32),Nat.is_lt(U32.to_nat(n),32n),L.u32_is_lt_nat(n,32)))
      word_bit_at(U32.is_lt(n,32),base,h,l,n,k,word,index,flag)

def compare_nat(+n: U32,+k: Nat,+cut: U32,+m: Nat,
    index: {U32.to_nat(n) == k : Nat},ce: {U32.to_nat(cut) == m : Nat}) ->
    {U32.is_lt(n,cut) == Nat.is_lt(k,m) : Bool}:
  %ce : {U32.is_lt(n,cut) == Nat.is_lt(k,_) : Bool}
  %index : {U32.is_lt(n,cut) == Nat.is_lt(_,U32.to_nat(cut)) : Bool}
  L.u32_is_lt_nat(n,cut)

def scale_factor(+scale: Nat,+k: Nat,+p: Nat,powers: {L.pow2(116n) == scale : Nat},
    sum: {Nat.add(k,p) == 116n : Nat}) -> {scale == Nat.mul(L.pow2(k),L.pow2(p)) : Nat}:
  %powers : {_ == Nat.mul(L.pow2(k),L.pow2(p)) : Nat}
  %sum : {L.pow2(_) == Nat.mul(L.pow2(k),L.pow2(p)) : Nat}
  Field.pow2_add(k,p)

def multiple(+a: Nat,+d: Nat,+pos: N.lt(0n,d)) -> {Nat.div(Nat.mul(a,d),d) == a : Nat}:
  +t = Nat.mul(a,d)
  +eq = N.add_zero(t)
  Equal.sym(Nat,a,Nat.div(t,d),L.div_unique(d,a,0n,t,pos,pos,eq))

def even_product(+a: Nat,+g: Nat) -> {Nat.mod(Nat.mul(a,L.pow2(1n+g)),2n) == 0n : Nat}:
  +v = Nat.mul(a,L.pow2(1n+g))
  %N.add_zero(v) : {Nat.mod(_,2n) == 0n : Nat}
  even_mod(a,0n,L.pow2(g))

def scaled_low(+a: Nat,+p: Nat,+g: Nat,+s: Nat,scale: {s == Nat.mul(L.pow2(1n+g),L.pow2(p)) : Nat}) ->
    {Nat.mod(Nat.div(Nat.mul(a,s),L.pow2(p)),2n) == 0n : Nat}:
  +span = L.pow2(p)
  +f = L.pow2(1n+g)
  +u = Nat.mul(a,f)
  %Equal.sym(Nat,s,Nat.mul(f,span),scale) : {Nat.mod(Nat.div(Nat.mul(a,_),span),2n) == 0n : Nat}
  %N.mul_assoc(a,f,span) : {Nat.mod(Nat.div(_,span),2n) == 0n : Nat}
  %Equal.sym(Nat,Nat.div(Nat.mul(u,span),span),u,multiple(u,span,Field.pow2_pos(p))) : {Nat.mod(_,2n) == 0n : Nat}
  even_product(a,g)

def scaled_high(+a: Nat,+p: Nat,+k: Nat,+s: Nat,+sc: {L.pow2(116n) == s : Nat},sum: {Nat.add(k,116n) == p : Nat}) ->
    {Nat.div(Nat.mul(a,s),L.pow2(p)) == Nat.div(a,L.pow2(k)) : Nat}:
  +factor = L.pow2(k)
  %sum : {Nat.div(Nat.mul(a,s),L.pow2(_)) == Nat.div(a,factor) : Nat}
  %Equal.sym(Nat,L.pow2(Nat.add(k,116n)),Nat.mul(factor,L.pow2(116n)),Field.pow2_add(k,116n)) :
    {Nat.div(Nat.mul(a,s),_) == Nat.div(a,factor) : Nat}
  %Equal.sym(Nat,L.pow2(116n),s,sc) : {Nat.div(Nat.mul(a,s),Nat.mul(factor,_)) == Nat.div(a,factor) : Nat}
  P.div_scaled(a,factor,s,Field.pow2_pos(k),(%sc : N.lt(0n,_); Field.pow2_pos(116n)))

def native_bit(+p: Nat,+ma: F.W2,+x: Nat,+b: U32,shape: {F.div.bit(p,ma) == b : U32},
    eq: {U32.to_nat(b) == Nat.mod(Nat.div(x,L.pow2(p)),2n) : Nat},model: P.LowBit<Nat.mod(Nat.div(x,L.pow2(p)),2n)>) -> Div.InputBit<p,ma,x>:
  P.LowBit{+bit,+rank} = model
  +n = Nat.mod(Nat.div(x,L.pow2(p)),2n)
  +e = Equal.trans(Nat,U32.to_nat(b),n,U32.to_nat(F.u01(bit)),eq,
    Equal.sym(Nat,U32.to_nat(F.u01(bit)),n,Equal.trans(Nat,U32.to_nat(F.u01(bit)),L.scale(bit,1n),n,Q.one_value(bit),rank)))
  Div.InputBit{bit,Equal.trans(U32,F.div.bit(p,ma),b,F.u01(bit),shape,L.u32_to_nat_inj(b,F.u01(bit),e)),rank}

def at(small: Bool,+p: Nat,+ma: F.W2,+n: U32,+base: Nat,+scale: Nat,+width: {L.pow2(32n) == base : Nat},
    +power: {L.pow2(116n) == scale : Nat},+nr: {U32.to_nat(n) == p : Nat},
    +test: {Nat.is_lt(p,116n) == small : Bool},shape: {F.div.bit(p,ma) == F.div.bit.small(small,n,ma) : U32}) ->
    Div.InputBit<p,ma,Nat.mul(W.rank(base,ma),scale)>:
  match small:
    case True{}:
      +g = Nat.sub(116n,1n+p)
      +a = W.rank(base,ma)
      +x = Nat.mul(a,scale)
      +sum : {Nat.add(1n+g,p) == 116n : Nat} =
        Equal.trans(Nat,Nat.add(1n+g,p),Nat.add(g,1n+p),116n,N.add_succ_sym(g,p),N.sub_add_cancel(116n,1n+p,N.succ_le_of_lt(p,116n,test)))
      +mod = scaled_low(a,p,g,scale,scale_factor(scale,1n+g,p,power,sum))
      Div.InputBit{False{},shape,Equal.sym(Nat,Nat.mod(Nat.div(x,L.pow2(p)),2n),0n,mod)}
    case False{}:
      +k = Nat.sub(p,116n)
      +j = U32.sub(n,116)
      +a = W.rank(base,ma)
      +x = Nat.mul(a,scale)
      +t = F.W2.bit(ma,j)
      +le = N.le_of_not_lt(p,116n,test)
      +mod = Equal.cong(Nat,Nat,z => Nat.mod(z,2n),Nat.div(x,L.pow2(p)),Nat.div(a,L.pow2(k)),
        scaled_high(a,p,k,scale,power,N.sub_add_cancel(p,116n,le)))
      +rank = Equal.trans(Nat,U32.to_nat(t),Nat.mod(Nat.div(a,L.pow2(k)),2n),Nat.mod(Nat.div(x,L.pow2(p)),2n),
        word_bit(base,ma,j,k,width,subtract_rank(n,116,p,116n,nr,{==},le)),
        Equal.sym(Nat,Nat.mod(Nat.div(x,L.pow2(p)),2n),Nat.mod(Nat.div(a,L.pow2(k)),2n),mod))
      native_bit(p,ma,x,t,shape,rank,P.bit(Nat.div(x,L.pow2(p))))

def digit(+p: Nat,+ma: F.W2,+base: Nat,+scale: Nat,+width: {L.pow2(32n) == base : Nat},
    power: {L.pow2(116n) == scale : Nat},room: N.lt(p,base)) -> Div.InputBit<p,ma,Nat.mul(W.rank(base,ma),scale)>:
  +n = U32.from_nat(p)
  +b = U32.is_lt(n,116)
  +nr = L.u32_to_from_nat(p,(%Equal.sym(Nat,L.pow2(32n),base,width) : N.lt(p,_); room))
  at(b,p,ma,n,base,scale,width,power,nr,Equal.sym(Bool,b,Nat.is_lt(p,116n),compare_nat(n,p,116,116n,nr,{==})),{==})

def source(k: Nat,+ma: F.W2,+base: Nat,+scale: Nat,+width: {L.pow2(32n) == base : Nat},+power: {L.pow2(116n) == scale : Nat},
    fit: N.le(k,base)) -> Div.Source(k,ma,Nat.mul(W.rank(base,ma),scale)):
  match k:
    case 0n: Unit{}
    case 1n+ +p:
      +room = N.lt_of_lt_of_le(p,1n+p,base,N.lt_succ_self(p),fit)
      (digit(p,ma,base,scale,width,power,room),source(p,ma,base,scale,width,power,N.le_of_lt(p,base,room)))
