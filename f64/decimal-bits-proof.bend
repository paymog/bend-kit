import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./round-remainder-proof.bend as Round
import ./decimal-div-proof.bend as Digit
import ./round-clz-proof.bend as Clz
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Top<-base: Nat,-xs: List<&2,U32>> is Type:
  Top{lower_limbs: Nat,residue: Nat,
    length: {List.length(&2,U32,xs) == 1n+lower_limbs : Nat},
    equation: {Big.value(base,xs) == Nat.add(Nat.mul(U32.to_nat(F.Big.top(xs)),Nat.pow(base,lower_limbs)),residue) : Nat},
    room: N.lt(residue,Nat.pow(base,lower_limbs)),
    positive: N.lt(0n,U32.to_nat(F.Big.top(xs))),digit: N.lt(U32.to_nat(F.Big.top(xs)),base)}

def place(+base: Nat,+w: Nat,+q: Nat,+r: Nat,+n: Nat,+a: Nat,eq: {a == Nat.add(Nat.mul(q,w),r) : Nat}) ->
    {Nat.add(Nat.mul(a,base),n) == Nat.add(Nat.mul(q,Nat.mul(base,w)),Nat.add(Nat.mul(r,base),n)) : Nat}:
  +p = Nat.mul(q,w)
  +h = Nat.mul(q,Nat.mul(base,w))
  +u = Nat.mul(r,base)
  +same = Equal.trans(Nat,Nat.mul(p,base),Nat.mul(q,Nat.mul(w,base)),h,N.mul_assoc(q,w,base),
    Equal.cong(Nat,Nat,x => Nat.mul(q,x),Nat.mul(w,base),Nat.mul(base,w),N.mul_comm(w,base)))
  %Equal.sym(Nat,a,Nat.add(p,r),eq) : {Nat.add(Nat.mul(_,base),n) == Nat.add(h,Nat.add(u,n)) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(p,r),base),Nat.add(Nat.mul(p,base),u),N.add_mul(p,r,base)) : {Nat.add(_,n) == Nat.add(h,Nat.add(u,n)) : Nat}
  %Equal.sym(Nat,Nat.mul(p,base),h,same) : {Nat.add(Nat.add(_,u),n) == Nat.add(h,Nat.add(u,n)) : Nat}
  N.add_assoc(h,u,n)

def top_cons(+x: U32,+tail: List<&2,U32>,+base: Nat,+head: {F.Big.top(Con{x,tail}) == F.Big.top(tail) : U32},
    fit: N.lt(U32.to_nat(x),base),top: Top<base,tail>) -> Top<base,Con{x,tail}>:
  Top{+k,+r,length,source,room,positive,digit} = top
  +w = Nat.pow(base,k)
  +next = Nat.pow(base,1n+k)
  +d = U32.to_nat(x)
  +old = Big.value(base,tail)
  +q = U32.to_nat(F.Big.top(tail))
  +rem = Nat.add(Nat.mul(r,base),d)
  +bound : N.lt(rem,next) = (%N.mul_comm(w,base) : N.lt(rem,_); Round.rem_lt(base,r,d,w,room,fit))
  +one = Equal.cong(Nat,Nat,n => 1n+n,List.length(&2,U32,tail),1n+k,length)
  +move = Equal.sym(U32,F.Big.top(Con{x,tail}),F.Big.top(tail),head)
  Top{1n+k,rem,one,
    (%move : {Big.value(base,Con{x,tail}) == Nat.add(Nat.mul(U32.to_nat(_),next),rem) : Nat}; place(base,w,q,r,d,old,source)),
    bound,(%move : N.lt(0n,U32.to_nat(_)); positive),(%move : N.lt(U32.to_nat(_),base); digit)}

def singleton(+x: U32,+base: Nat,+fit: N.lt(U32.to_nat(x),base),pos: N.lt(0n,Big.value(base,Con{x,Nil{}}))) -> Top<base,Con{x,Nil{}}>:
  +v = U32.to_nat(x)
  +p = Nat.mul(v,1n)
  +eq = Equal.trans(Nat,Big.value(base,Con{x,Nil{}}),v,Nat.add(p,0n),Big.limb(base,x),
    Equal.sym(Nat,Nat.add(p,0n),v,Equal.trans(Nat,Nat.add(p,0n),p,v,N.add_zero(p),N.mul_one(v))))
  Top{0n,0n,{==},eq,{==},(%Big.limb(base,x) : N.lt(0n,_); pos),fit}

def top(tail: List<&2,U32>,+x: U32,+base: Nat,c: Canon.canonical(Con{x,tail},base)) -> Top<base,Con{x,tail}>:
  match tail:
    case Nil{}:
      (digit,pos,rest) = c
      singleton(x,base,digit,pos)
    case Con{+y,+ys}:
      (digit,pos,rest) = c
      top_cons(x,Con{y,ys},base,{==},digit,top(ys,y,base,rest))

type Band<-v: Nat,-cap: Nat> is Type:
  Band{floor: Nat,lower: N.le(L.pow2(floor),v),upper: N.lt(v,L.pow2(1n+floor)),fit: N.lt(floor,cap)}

def widen_band(+v: Nat,+cap: Nat,band: Band<v,cap>) -> Band<v,1n+cap>:
  Band{+k,lo,hi,room} = band
  Band{k,lo,hi,N.lt_of_lt_of_le(k,cap,1n+cap,room,N.le_succ(cap))}

def choose_band(b: Bool,+v: Nat,+cap: Nat,test: {Nat.is_lt(v,L.pow2(cap)) == b : Bool},hi: N.lt(v,L.pow2(1n+cap)),
    go: N.lt(v,L.pow2(cap)) -> Band<v,cap>) -> Band<v,1n+cap>:
  match b:
    case True{}: widen_band(v,cap,go(test))
    case False{}: Band{cap,N.le_of_not_lt(v,L.pow2(cap),test),hi,N.lt_succ_self(cap)}

def band(f: Nat,+v: Nat,+pos: N.lt(0n,v),fit: N.lt(v,L.pow2(f))) -> Band<v,f>:
  match f:
    case 0n:
      Empty.absurd(Band<v,0n>,N.lt_irrefl(1n)(N.lt_of_le_of_lt(1n,v,1n,N.succ_le_of_lt(0n,v,pos),fit)))
    case 1n+ +p:
      choose_band(Nat.is_lt(v,L.pow2(p)),v,p,{==},fit,h => band(p,v,pos,h))

def group_interval(+k: Nat,+g: Nat,+head: Nat,+r: Nat,+v: Nat,
    +e: {v == Nat.add(Nat.mul(head,L.pow2(k)),r) : Nat},r_fit: N.lt(r,L.pow2(k)),
    lo: N.le(L.pow2(g),head),hi: N.lt(head,L.pow2(1n+g))) ->
    N.le(L.pow2(Nat.add(g,k)),v) & N.lt(v,L.pow2(Nat.add(1n+g,k))):
  +w = L.pow2(k)
  +p = Nat.mul(head,w)
  ((%Equal.sym(Nat,L.pow2(Nat.add(g,k)),Nat.mul(L.pow2(g),w),Field.pow2_add(g,k)) : N.le(_,v)
    %Equal.sym(Nat,v,Nat.add(p,r),e) : N.le(Nat.mul(L.pow2(g),w),_)
    N.le_trans(Nat.mul(L.pow2(g),w),p,Nat.add(p,r),N.mul_le_mul_right(L.pow2(g),head,w,lo),N.le_add_right(p,r))),
   (%Equal.sym(Nat,L.pow2(Nat.add(1n+g,k)),Nat.mul(L.pow2(1n+g),w),Field.pow2_add(1n+g,k)) : N.lt(v,_)
    %Equal.sym(Nat,v,Nat.add(p,r),e) : N.lt(_,Nat.mul(L.pow2(1n+g),w))
    Round.rem_lt(w,head,r,L.pow2(1n+g),hi,r_fit)))

def count_rank(k: Nat,+c: U32,+cap: Nat,+width: {L.pow2(32n) == cap : Nat},+room: N.lt(Nat.add(k,U32.to_nat(c)),cap)) ->
    {U32.to_nat(Clz.count(k,c)) == Nat.add(k,U32.to_nat(c)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+ +p:
      +n = U32.to_nat(c)
      +v = U32.to_nat(U32.add(c,1))
      +top = Nat.add(1n+p,n)
      +le : N.le(1n+n,top) = N.le_add_left(n,p)
      +inc = Digit.inc_with_room(c,cap,width,N.lt_of_le_of_lt(1n+n,top,cap,le,room))
      +e : {Nat.add(p,v) == top : Nat} =
        (%Equal.sym(Nat,v,1n+n,inc) : {Nat.add(p,_) == top : Nat}; N.add_succ(p,n))
      Equal.trans(Nat,U32.to_nat(Clz.count(p,U32.add(c,1))),Nat.add(p,v),top,
        count_rank(p,U32.add(c,1),cap,width,(%Equal.sym(Nat,Nat.add(p,v),top,e) : N.lt(_,cap); room)),e)

def clz_at(+w: U32,+g: Nat,+gap: Nat,+cap: Nat,width: {L.pow2(32n) == cap : Nat},
    +sum: {Nat.add(gap,g) == 31n : Nat},gap_fit: N.lt(gap,cap),lo: N.le(L.pow2(g),U32.to_nat(w)),hi: N.lt(U32.to_nat(w),L.pow2(1n+g))) ->
    {U32.to_nat(F.clz(w)) == gap : Nat}:
  +total = Nat.add(gap,1n+g)
  +go_eq : {total == 32n : Nat} = Equal.trans(Nat,total,1n+Nat.add(gap,g),32n,N.add_succ(gap,g),
    Equal.cong(Nat,Nat,n => 1n+n,Nat.add(gap,g),31n,sum))
  +r = Clz.count(gap,0)
  +w_bit = U32.is_zero(U32.and(w,2147483648))
  +run : {F.clz(w) == r : U32} =
    (%go_eq : {F.clz.go(_,w_bit,0,w) == r : U32};
     Clz.go(gap,g,g,31n,L.pow2(31n),U32.shln(1,31n),w,0,{==},{==},Field.shln_one_nat(31n,{==}),sum,lo,hi))
  Equal.trans(Nat,U32.to_nat(F.clz(w)),U32.to_nat(r),gap,
    Equal.cong(U32,Nat,U32.to_nat,F.clz(w),r,run),
    Equal.trans(Nat,U32.to_nat(r),Nat.add(gap,0n),gap,
      count_rank(gap,0,cap,width,(%Equal.sym(Nat,Nat.add(gap,0n),gap,N.add_zero(gap)) : N.lt(_,cap); gap_fit)),N.add_zero(gap)))

def total(+n: Nat) -> Nat:
  Nat.add(Nat.mul(n,16n),16n)

def length_word(+n: Nat) -> U32:
  U32.add(U32.mul(U32.from_nat(n),16),16)

def eval_length(+a: U32,+m: U32,+n: Nat,+factor: Nat,+cap: Nat,width: {L.pow2(32n) == cap : Nat},
    +ea: {U32.to_nat(a) == n : Nat},+em: {U32.to_nat(m) == factor : Nat},room: N.lt(Nat.add(Nat.mul(n,factor),factor),cap)) ->
    {U32.to_nat(U32.add(U32.mul(a,m),m)) == Nat.add(Nat.mul(n,factor),factor) : Nat}:
  +p = Nat.add(Nat.mul(U32.to_nat(a),U32.to_nat(m)),U32.to_nat(m))
  +q = Nat.add(Nat.mul(n,factor),factor)
  +e : {p == q : Nat} =
    (%Equal.sym(Nat,U32.to_nat(a),n,ea) : {Nat.add(Nat.mul(_,U32.to_nat(m)),U32.to_nat(m)) == q : Nat}
     %Equal.sym(Nat,U32.to_nat(m),factor,em) : {Nat.add(Nat.mul(n,_),_) == q : Nat}
     {==})
  Equal.trans(Nat,U32.to_nat(U32.add(U32.mul(a,m),m)),p,q,
    Big.mul_add_at(a,m,m,cap,width,(%Equal.sym(Nat,p,q,e) : N.lt(_,cap); room)),e)

def length_exact(+n: Nat,+cap: Nat,+width: {L.pow2(32n) == cap : Nat},+room: N.lt(total(n),cap)) ->
    {U32.to_nat(length_word(n)) == total(n) : Nat}:
  +p = Nat.mul(n,16n)
  +s = total(n)
  +small : N.lt(p,cap) = N.lt_of_le_of_lt(p,s,cap,N.le_add_right(p,16n),room)
  +nl : N.le(n,p) = (%N.mul_one(n) : N.le(_,p); N.mul_le_mul_left(1n,16n,n,{==}))
  +len = L.u32_to_from_nat(n,Big.below_word(n,cap,width,N.lt_of_le_of_lt(n,p,cap,nl,small)))
  eval_length(U32.from_nat(n),16,n,16n,cap,width,len,{==},room)

def width_sum(+k: Nat,+g: Nat,+gap: Nat,e: {Nat.add(gap,g) == 31n : Nat}) ->
    {Nat.add(1n+Nat.add(g,Nat.mul(k,16n)),gap) == total(1n+k) : Nat}:
  +p = Nat.mul(k,16n)
  +sum = Equal.trans(Nat,Nat.add(g,gap),Nat.add(gap,g),31n,N.add_comm(g,gap),e)
  +group = Equal.trans(Nat,Nat.add(Nat.add(g,p),gap),Nat.add(Nat.add(p,g),gap),Nat.add(p,Nat.add(g,gap)),
    Equal.cong(Nat,Nat,n => Nat.add(n,gap),Nat.add(g,p),Nat.add(p,g),N.add_comm(g,p)),N.add_assoc(p,g,gap))
  +top = Equal.trans(Nat,1n+Nat.add(Nat.add(g,p),gap),1n+Nat.add(p,Nat.add(g,gap)),1n+Nat.add(p,31n),
    Equal.cong(Nat,Nat,n => 1n+n,Nat.add(Nat.add(g,p),gap),Nat.add(p,Nat.add(g,gap)),group),
    Equal.cong(Nat,Nat,n => 1n+Nat.add(p,n),Nat.add(g,gap),31n,sum))
  +total_eq : {total(1n+k) == Nat.add(p,32n) : Nat} =
    (%Equal.sym(Nat,Nat.mul(1n+k,16n),Nat.add(p,16n),N.succ_mul(k,16n)) : {Nat.add(_,16n) == Nat.add(p,32n) : Nat}
     N.add_assoc(p,16n,16n))
  Equal.trans(Nat,Nat.add(1n+Nat.add(g,p),gap),1n+Nat.add(p,31n),total(1n+k),top,
    Equal.trans(Nat,1n+Nat.add(p,31n),Nat.add(p,32n),total(1n+k),
      Equal.sym(Nat,Nat.add(p,32n),1n+Nat.add(p,31n),N.add_succ(p,31n)),
      Equal.sym(Nat,total(1n+k),Nat.add(p,32n),total_eq)))

def subtract_width(+w: U32,+hi: U32,+n: Nat,+m: Nat,+out: Nat,
    +total: {U32.to_nat(w) == n : Nat},+gap: {U32.to_nat(hi) == m : Nat},+balance: {Nat.add(out,m) == n : Nat}) ->
    {U32.to_nat(U32.sub(w,hi)) == out : Nat}:
  +room : N.le(U32.to_nat(hi),U32.to_nat(w)) =
    (%Equal.sym(Nat,U32.to_nat(hi),m,gap) : N.le(_,U32.to_nat(w))
     %Equal.sym(Nat,U32.to_nat(w),n,total) : N.le(m,_)
     %balance : N.le(m,_)
     N.le_add_left(m,out))
  Equal.trans(Nat,U32.to_nat(U32.sub(w,hi)),Nat.sub(U32.to_nat(w),U32.to_nat(hi)),out,L.u32_sub_nat(w,hi,room),
    (%Equal.sym(Nat,U32.to_nat(w),n,total) : {Nat.sub(_,U32.to_nat(hi)) == out : Nat}
     %Equal.sym(Nat,U32.to_nat(hi),m,gap) : {Nat.sub(n,_) == out : Nat}
     %balance : {Nat.sub(_,m) == out : Nat}
     N.add_sub_cancel(out,m)))

type Bits<-base: Nat,-xs: List<&2,U32>> is Type:
  Bits{floor: Nat,width: {U32.to_nat(F.Big.bits(xs)) == 1n+floor : Nat},
    lower: N.le(L.pow2(floor),Big.value(base,xs)),upper: N.lt(Big.value(base,xs),L.pow2(1n+floor))}

def bits_interval(+xs: List<&2,U32>,+base: Nat,+g: Nat,e: {U32.to_nat(F.Big.bits(xs)) == 1n+g : Nat},
    span: N.le(L.pow2(g),Big.value(base,xs)) & N.lt(Big.value(base,xs),L.pow2(1n+g))) -> Bits<base,xs>:
  (lo,hi) = span
  Bits{g,e,lo,hi}

def finish_bits(+xs: List<&2,U32>,+base: Nat,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},
    +k: Nat,+r: Nat,+g: Nat,+gap: Nat,
    +room: N.lt(total(1n+k),cap),+length: {List.length(&2,U32,xs) == 1n+k : Nat},
    +band_lo: N.le(L.pow2(g),U32.to_nat(F.Big.top(xs))),+band_hi: N.lt(U32.to_nat(F.Big.top(xs)),L.pow2(1n+g)),
    +sum: {Nat.add(gap,g) == 31n : Nat},
    value: {Big.value(base,xs) == Nat.add(Nat.mul(U32.to_nat(F.Big.top(xs)),L.pow2(Nat.mul(k,16n))),r) : Nat},
    fit: N.lt(r,L.pow2(Nat.mul(k,16n)))) -> Bits<base,xs>:
  +rest = Nat.mul(k,16n)
  +exp = Nat.add(g,rest)
  +h = F.Big.top(xs)
  +n = total(1n+k)
  +sum_nat = width_sum(k,g,gap,sum)
  +enough : N.le(gap,n) = (%sum_nat : N.le(gap,_); N.le_add_left(gap,1n+exp))
  +gap_fit = N.lt_of_le_of_lt(gap,n,cap,enough,room)
  +clz = clz_at(h,g,gap,cap,word,sum,gap_fit,band_lo,band_hi)
  +e : {U32.to_nat(F.Big.bits(xs)) == 1n+exp : Nat} =
    (%Equal.sym(Nat,List.length(&2,U32,xs),1n+k,length) : {U32.to_nat(U32.sub(length_word(_),F.clz(h))) == 1n+exp : Nat};
     subtract_width(length_word(1n+k),F.clz(h),n,gap,1n+exp,length_exact(1n+k,cap,word,room),clz,sum_nat))
  bits_interval(xs,base,exp,e,group_interval(rest,g,U32.to_nat(h),r,Big.value(base,xs),value,fit,band_lo,band_hi))

def from_band(+xs: List<&2,U32>,+base: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},+radix: {L.pow2(16n) == base : Nat},
    +k: Nat,+r: Nat,room: N.lt(total(List.length(&2,U32,xs)),cap),+len: {List.length(&2,U32,xs) == 1n+k : Nat},
    value: {Big.value(base,xs) == Nat.add(Nat.mul(U32.to_nat(F.Big.top(xs)),Nat.pow(base,k)),r) : Nat},
    r_fit: N.lt(r,Nat.pow(base,k)),band: Band<U32.to_nat(F.Big.top(xs)),16n>) -> Bits<base,xs>:
  Band{+g,lo,hi,finite} = band
  +z = Nat.mul(k,16n)
  +p = Nat.pow(base,k)
  +weight : {p == L.pow2(z) : Nat} = (%radix : {Nat.pow(_,k) == L.pow2(z) : Nat}; Big.block_power(k,16n))
  +ok = N.le_trans(g,16n,31n,N.le_of_lt(g,16n,finite),{==})
  +gap = Nat.sub(31n,g)
  finish_bits(xs,base,cap,word,k,r,g,gap,(%len : N.lt(total(_),cap); room),len,lo,hi,N.sub_add_cancel(31n,g,ok),
    (%weight : {Big.value(base,xs) == Nat.add(Nat.mul(U32.to_nat(F.Big.top(xs)),_),r) : Nat}; value),
    (%weight : N.lt(r,_); r_fit))

def from_top(+xs: List<&2,U32>,+base: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},+radix: {L.pow2(16n) == base : Nat},
    room: N.lt(total(List.length(&2,U32,xs)),cap),t: Top<base,xs>) -> Bits<base,xs>:
  Top{+k,+r,len,value,r_fit,pos,digit} = t
  +h = U32.to_nat(F.Big.top(xs))
  +fit : N.lt(h,L.pow2(16n)) = (%Equal.sym(Nat,L.pow2(16n),base,radix) : N.lt(h,_); digit)
  from_band(xs,base,cap,word,radix,k,r,room,len,value,r_fit,band(16n,h,pos,fit))

def bits(+x: U32,+tail: List<&2,U32>,+base: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},radix: {L.pow2(16n) == base : Nat},
    room: N.lt(total(List.length(&2,U32,Con{x,tail})),cap),canonical: Canon.canonical(Con{x,tail},base)) ->
    Bits<base,Con{x,tail}>:
  from_top(Con{x,tail},base,cap,word,radix,room,top(tail,x,base,canonical))
