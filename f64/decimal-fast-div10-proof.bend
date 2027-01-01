import Base
import ./f64.bend as F
import ./decimal-bit-spill-proof.bend as Spill
import ./decimal-add-proof.bend as Add
import ./decimal-limb-proof.bend as Big
import ./decimal-nearest-proof.bend as W
import ./decimal-right-bits-proof.bend as Right
import ../bits/huff-pack-proof.bend as Mask
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def push(+base: Nat,+hi: Nat,+lo: Nat) -> Nat: Nat.add(Nat.mul(hi,base),lo)

def low16(+w: U32) -> U32: U32.and(w,65535)
def high16(+w: U32) -> U32: U32.shrn(w,16n)
def pack(+h: U32,+l: U32) -> U32: U32.or(U32.shln(h,16n),l)
def q(+w: U32) -> U32: U32.div(w,10)
def r(+w: U32) -> U32: U32.mod(w,10)

def extend(+base: Nat,+v: Nat,+uq: Nat,+ur: Nat,+a: Nat,+dq: Nat,+dr: Nat,
    prior: {push(10n,uq,ur) == v : Nat},next: {push(10n,dq,dr) == push(base,ur,a) : Nat}) ->
    {push(10n,push(base,uq,dq),dr) == push(base,v,a) : Nat}:
  +x = Nat.mul(uq,10n)
  +h = Nat.mul(x,base)
  +y = Nat.mul(ur,base)
  +z = Nat.mul(dq,10n)
  +out = push(base,v,a)
  %Equal.sym(Nat,Nat.mul(Nat.add(Nat.mul(uq,base),dq),10n),Nat.add(Nat.mul(Nat.mul(uq,base),10n),z),N.add_mul(Nat.mul(uq,base),dq,10n)) :
    {Nat.add(_,dr) == out : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.mul(uq,base),10n),h,Big.product_order(uq,base,10n)) : {Nat.add(Nat.add(_,z),dr) == out : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(h,z),dr),Nat.add(h,Nat.add(z,dr)),N.add_assoc(h,z,dr)) : {_ == out : Nat}
  %Equal.sym(Nat,Nat.add(z,dr),Nat.add(y,a),next) : {Nat.add(h,_) == out : Nat}
  %N.add_assoc(h,y,a) : {_ == out : Nat}
  %N.add_mul(x,ur,base) : {Nat.add(_,a) == out : Nat}
  Equal.cong(Nat,Nat,j => push(base,j,a),Nat.add(x,ur),v,prior)

def divided(+w: U32) -> {push(10n,U32.to_nat(q(w)),U32.to_nat(r(w))) == U32.to_nat(w) : Nat} & N.lt(U32.to_nat(r(w)),10n):
  L.u32_divmod_nat(w,10,{==})

def WordDivision(+w: U32) -> Type:
  {push(10n,U32.to_nat(q(w)),U32.to_nat(r(w))) == U32.to_nat(w) : Nat}

def packed_at(+size: U32,+h: U32,+l: U32,+width: N.le(U32.to_nat(size),32n),
    +sum: {Nat.add(U32.to_nat(size),U32.to_nat(size)) == 32n : Nat},
    okh: N.lt(U32.to_nat(h),L.pow2(U32.to_nat(size))),okl: N.lt(U32.to_nat(l),L.pow2(U32.to_nat(size)))) ->
    {U32.to_nat(U32.or(U32.shln(h,U32.to_nat(size)),l)) == push(L.pow2(U32.to_nat(size)),U32.to_nat(h),U32.to_nat(l)) : Nat}:
  +k = U32.to_nat(size)
  +m = U32.shln(l,k)
  +s = U32.shrn(m,k)
  +a = U32.shln(h,k)
  +lh : U32 = U32{Field.low(32n,k,Field.word(h))}
  +ll : U32 = U32{Field.low(32n,k,Field.word(l))}
  +s_eq = Equal.trans(U32,s,ll,l,Field.u32_shr_shl(k,k,l,sum),Mask.low_is(l,size,width,okl))
  +x = U32.to_nat(h)
  +y = U32.to_nat(l)
  +xl = Right.low(k,h)
  +yh = Right.high(k,m)
  +e1 = Equal.cong(U32,Nat,U32.to_nat,lh,h,Mask.low_is(h,size,width,okh))
  +e2 = Equal.trans(Nat,yh,U32.to_nat(s),y,
    Equal.sym(Nat,U32.to_nat(s),yh,Field.shrn_high(k,m)),Equal.cong(U32,Nat,U32.to_nat,s,l,s_eq))
  +p = L.pow2(k)
  Equal.trans(Nat,U32.to_nat(U32.or(a,l)),U32.to_nat(U32.or(a,s)),push(p,x,y),
    Equal.cong(U32,Nat,j => U32.to_nat(U32.or(a,j)),l,s,Equal.sym(U32,s,l,s_eq)),
    Equal.trans(Nat,U32.to_nat(U32.or(a,s)),push(p,xl,yh),push(p,x,y),Spill.join_u32(k,k,h,m,sum),
      Equal.trans(Nat,push(p,xl,yh),push(p,x,yh),push(p,x,y),
        Equal.cong(Nat,Nat,j => push(p,j,yh),xl,x,e1),Equal.cong(Nat,Nat,j => push(p,x,j),yh,y,e2))))

def lt_at(+a: Nat,+b: Nat,+c: Nat,e: {a == b : Nat},bound: N.lt(b,c)) -> N.lt(a,c):
  %Equal.sym(Nat,a,b,e) : N.lt(_,c)
  bound

def pack_bound(+h: Nat,+l: Nat,+base: Nat,h_fit: N.lt(h,10n),l_fit: N.lt(l,base)) -> N.lt(push(base,h,l),Nat.mul(base,10n)):
  +a = Nat.mul(h,base)
  +b = Nat.mul(1n+h,base)
  +c = Nat.mul(10n,base)
  +sum = push(base,h,l)
  +next = Equal.sym(Nat,b,Nat.add(a,base),N.succ_mul(h,base))
  +first : N.lt(sum,b) = (%next : N.lt(sum,_); N.add_lt_add_left(l,base,a,l_fit))
  +step = N.lt_of_lt_of_le(sum,b,c,first,N.mul_le_mul_right(1n+h,10n,base,N.succ_le_of_lt(h,10n,h_fit)))
  %N.mul_comm(10n,base) : N.lt(sum,_)
  step

def quotient_fit(+w: U32,+base: Nat,rank: {push(10n,U32.to_nat(q(w)),U32.to_nat(r(w))) == U32.to_nat(w) : Nat},
    bound: N.lt(U32.to_nat(w),Nat.mul(base,10n))) -> N.lt(U32.to_nat(q(w)),base):
  +v = U32.to_nat(q(w))
  +s = U32.to_nat(r(w))
  +a = Nat.mul(v,10n)
  +b = push(10n,v,s)
  N.lt_of_mul_lt_mul_right(v,base,10n,N.lt_of_le_of_lt(a,b,Nat.mul(base,10n),N.le_add_right(a,s),lt_at(b,U32.to_nat(w),Nat.mul(base,10n),rank,bound)))

def rank_width(+size: U32,+h: U32,+l: U32,+base: Nat,+e: {L.pow2(U32.to_nat(size)) == base : Nat},
    width: N.le(U32.to_nat(size),32n),sum: {Nat.add(U32.to_nat(size),U32.to_nat(size)) == 32n : Nat},
    hh: N.lt(U32.to_nat(h),base),ll: N.lt(U32.to_nat(l),base)) ->
    {U32.to_nat(U32.or(U32.shln(h,U32.to_nat(size)),l)) == push(base,U32.to_nat(h),U32.to_nat(l)) : Nat}:
  +p = L.pow2(U32.to_nat(size))
  %e : {U32.to_nat(U32.or(U32.shln(h,U32.to_nat(size)),l)) == push(_,U32.to_nat(h),U32.to_nat(l)) : Nat}
  packed_at(size,h,l,width,sum,(%Equal.sym(Nat,p,base,e) : N.lt(U32.to_nat(h),_); hh),
    (%Equal.sym(Nat,p,base,e) : N.lt(U32.to_nat(l),_); ll))

def width_eq(+x: Nat,+y: Nat,+base: Nat,k: {x == y : Nat},e: {L.pow2(y) == base : Nat}) -> {L.pow2(x) == base : Nat}:
  Equal.trans(Nat,L.pow2(x),L.pow2(y),base,Equal.cong(Nat,Nat,L.pow2,x,y,k),e)

def rank_at(+h: U32,+l: U32,+base: Nat,e: {L.pow2(16n) == base : Nat},
    hh: N.lt(U32.to_nat(h),base),ll: N.lt(U32.to_nat(l),base)) -> {U32.to_nat(pack(h,l)) == push(base,U32.to_nat(h),U32.to_nat(l)) : Nat}:
  rank_width(16,h,l,base,width_eq(U32.to_nat(16),16n,base,{==},e),{==},{==},hh,ll)

type PackedDigit<-base: Nat,-rem: U32,-limb: U32> is Data:
  PackedDigit{input: {U32.to_nat(pack(rem,limb)) == push(base,U32.to_nat(rem),U32.to_nat(limb)) : Nat},
    quotient: N.lt(U32.to_nat(q(pack(rem,limb))),base)}

def packed_digit_at(+rem: U32,+limb: U32,+base: Nat,+input: {U32.to_nat(pack(rem,limb)) == push(base,U32.to_nat(rem),U32.to_nat(limb)) : Nat},
    r_fit: N.lt(U32.to_nat(rem),10n),l_fit: N.lt(U32.to_nat(limb),base),
    proof: {push(10n,U32.to_nat(q(pack(rem,limb))),U32.to_nat(r(pack(rem,limb)))) == U32.to_nat(pack(rem,limb)) : Nat} & N.lt(U32.to_nat(r(pack(rem,limb))),10n)) ->
    PackedDigit<base,rem,limb>:
  (rank,_) = proof
  +w = pack(rem,limb)
  +value = push(base,U32.to_nat(rem),U32.to_nat(limb))
  PackedDigit{input,quotient_fit(w,base,rank,lt_at(U32.to_nat(w),value,Nat.mul(base,10n),input,pack_bound(U32.to_nat(rem),U32.to_nat(limb),base,r_fit,l_fit)))}

def packed_digit(+rem: U32,+limb: U32,+base: Nat,+word: {L.pow2(16n) == base : Nat},ten: N.le(10n,base),+rem_ok: N.lt(U32.to_nat(rem),10n),
    +limb_ok: N.lt(U32.to_nat(limb),base)) -> PackedDigit<base,rem,limb>:
  +r_fit = N.lt_of_lt_of_le(U32.to_nat(rem),10n,base,rem_ok,ten)
  packed_digit_at(rem,limb,base,rank_at(rem,limb,base,word,r_fit,limb_ok),rem_ok,limb_ok,divided(pack(rem,limb)))

def join_halves(+base: Nat,+cap: Nat,+hi: Nat,+mh: Nat,+ml: Nat,square: {cap == Nat.mul(base,base) : Nat}) ->
    {push(base,push(base,hi,mh),ml) == push(cap,hi,push(base,mh,ml)) : Nat}:
  Right.spill_balance(cap,base,base,mh,ml,hi,push(base,hi,mh),push(base,mh,ml),Equal.sym(Nat,cap,Nat.mul(base,base),square),{==},{==})

def middle(+h: U32,+l: U32) -> U32: pack(r(h),high16(l))
def bottom(+h: U32,+l: U32) -> U32: pack(r(middle(h,l)),low16(l))
def quotient(+h: U32,+l: U32) -> F.W2: F.W2{q(h),pack(q(middle(h,l)),q(bottom(h,l)))}

def assemble(+h: U32,+l: U32,+base: Nat,+cap: Nat,+word: {L.pow2(16n) == base : Nat},+square: {cap == Nat.mul(base,base) : Nat},
    first: PackedDigit<base,r(h),high16(l)>,second: PackedDigit<base,r(pack(r(h),high16(l))),low16(l)>,
    initial: {push(10n,U32.to_nat(q(h)),U32.to_nat(r(h))) == U32.to_nat(h) : Nat},
    mid_div: WordDivision(middle(h,l)),low_div: WordDivision(bottom(h,l)),
    second_input: {push(base,U32.to_nat(high16(l)),U32.to_nat(low16(l))) == U32.to_nat(l) : Nat}) ->
    {push(10n,W.rank(cap,quotient(h,l)),U32.to_nat(r(bottom(h,l)))) == W.rank(cap,F.W2{h,l}) : Nat}:
  PackedDigit{mid_rank,mid_fit} = first
  PackedDigit{low_rank0,low_fit} = second
  +mid = pack(r(h),high16(l))
  +low = pack(r(mid),low16(l))
  +qh = U32.to_nat(q(h))
  +qm = U32.to_nat(q(mid))
  +ql = U32.to_nat(q(low))
  +s = U32.to_nat(r(low))
  +mh = U32.to_nat(high16(l))
  +ml = U32.to_nat(low16(l))
  +hi = U32.to_nat(h)
  +lo = U32.to_nat(l)
  +step1 = extend(base,hi,qh,U32.to_nat(r(h)),mh,qm,U32.to_nat(r(mid)),initial,
    Equal.trans(Nat,push(10n,qm,U32.to_nat(r(mid))),U32.to_nat(mid),push(base,U32.to_nat(r(h)),mh),mid_div,mid_rank))
  +step2 = extend(base,push(base,hi,mh),push(base,qh,qm),U32.to_nat(r(mid)),ml,ql,s,step1,
    Equal.trans(Nat,push(10n,ql,s),U32.to_nat(low),push(base,U32.to_nat(r(mid)),ml),low_div,low_rank0))
  +qout = push(cap,qh,U32.to_nat(pack(q(mid),q(low))))
  +qa = push(cap,qh,push(base,qm,ql))
  +qb = push(base,push(base,qh,qm),ql)
  +rank = rank_at(q(mid),q(low),base,word,mid_fit,low_fit)
  +left = Equal.trans(Nat,qout,qa,qb,Equal.cong(Nat,Nat,j => push(cap,qh,j),U32.to_nat(pack(q(mid),q(low))),push(base,qm,ql),rank),
    Equal.sym(Nat,qb,qa,join_halves(base,cap,qh,qm,ql,square)))
  +right = Equal.trans(Nat,push(base,push(base,hi,mh),ml),push(cap,hi,push(base,mh,ml)),push(cap,hi,lo),
    join_halves(base,cap,hi,mh,ml,square),Equal.cong(Nat,Nat,j => push(cap,hi,j),push(base,mh,ml),lo,second_input))
  Equal.trans(Nat,push(10n,qout,s),push(10n,qb,s),push(cap,hi,lo),Equal.cong(Nat,Nat,j => push(10n,j,s),qout,qb,left),
    Equal.trans(Nat,push(10n,qb,s),push(base,push(base,hi,mh),ml),push(cap,hi,lo),step2,right))

def Exact(+cap: Nat,+before: F.W2,out: F.W2 & U32) -> Type:
  (after,d) = out
  {push(10n,W.rank(cap,after),U32.to_nat(d)) == W.rank(cap,before) : Nat} & N.lt(U32.to_nat(d),10n)

def exact_at(+h: U32,+l: U32,+base: Nat,+cap: Nat,+word: {L.pow2(16n) == base : Nat},
    square: {cap == Nat.mul(base,base) : Nat},+ten: N.le(10n,base),halves: Add.Split(base,l,U32.to_nat(l)),
    high_input: {push(10n,U32.to_nat(q(h)),U32.to_nat(r(h))) == U32.to_nat(h) : Nat} & N.lt(U32.to_nat(r(h)),10n),
    mid_input: WordDivision(middle(h,l)) & N.lt(U32.to_nat(r(middle(h,l))),10n),
    low_input: WordDivision(bottom(h,l)) & N.lt(U32.to_nat(r(bottom(h,l))),10n)) -> Exact(cap,F.W2{h,l},F.Fast.div10(F.W2{h,l})):
  (hr,lr,split) = halves
  (first,rh_fit) = high_input
  (mid_div,rm_fit) = mid_input
  (low_div,digit) = low_input
  +mid = middle(h,l)
  (assemble(h,l,base,cap,word,square,packed_digit(r(h),high16(l),base,word,ten,rh_fit,hr),
    packed_digit(r(mid),low16(l),base,word,ten,rm_fit,lr),first,mid_div,low_div,split),digit)

def exact_words(+base: Nat,+cap: Nat,+h: U32,+l: U32,+radix: Add.Radix<base,cap>,ten: N.le(10n,base)) ->
    Exact(cap,F.W2{h,l},F.Fast.div10(F.W2{h,l})):
  Add.Radix{word,_,square,_} = radix
  exact_at(h,l,base,cap,word,square,ten,Add.split(base,cap,l,U32.to_nat(l),radix,{==}),divided(h),divided(middle(h,l)),divided(bottom(h,l)))

def exact(+base: Nat,+cap: Nat,x: F.W2,radix: Add.Radix<base,cap>,ten: N.le(10n,base)) -> Exact(cap,x,F.Fast.div10(x)):
  match x:
    case F.W2{h,l}: exact_words(base,cap,h,l,radix,ten)

def exact_on(+cap: Nat,+old: F.W2,qr: F.W2 & U32,same: {F.Fast.div10(old) == qr : F.W2 & U32},e: Exact(cap,old,F.Fast.div10(old))) -> Exact(cap,old,qr):
  %same : Exact(cap,old,_)
  e
