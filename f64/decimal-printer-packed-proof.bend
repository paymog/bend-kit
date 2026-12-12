import Base
import ./f64.bend as F
import ./decimal-bits-proof.bend as Bits
import ./decimal-estimate-room-proof.bend as Powers
import ./decimal-fix-proof.bend as Fix
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-printer-fields-proof.bend as Field
import ./decimal-printer-mantissa-proof.bend as Mantissa
import ./decimal-printer-shifts-proof.bend as Shift
import ./decimal-printer-start-proof.bend as Start
import ./decimal-fallback-shape-proof.bend as Shape
import ./round-significand-proof.bend as Sig
import ./round-unit-add-proof.bend as U
import ./trunc-proof.bend as Trunc
import ../bits/field-proof.bend as B
import ./decimal-power-comparison-proof.bend as Cross
import ./decimal-positive-cut-proof.bend as Pow
import ./decimal-large-shift-proof.bend as Large
import ./decimal-print-pick-proof.bend as Pick
import ./decimal-estimate-slope-proof.bend as Word
import ./decimal-width-limit-proof.bend as Limit
import ./decimal-printer-band-proof.bend as Index
import ./decimal-div-proof.bend as Digit
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def coeff(+w: U32,+lo: U32) -> List<&2,U32>: Mantissa.limbs(Field.high(w),lo)
def adjust(+w: U32,+lo: U32) -> U32: F.u01(Field.near(w,lo))
def parity(+lo: U32) -> Bool: U32.is_zero(U32.and(lo,1))
def zero(+w: U32,+lo: U32) -> Bool: Bool.and(U32.is_zero(Field.exponent(w)),Bool.and(U32.is_zero(Sig.fraction(w)),U32.is_zero(lo)))

def lt_top(+x: Nat,+y: Nat,+z: Nat,eq: {y == z : Nat},p: N.lt(x,y)) -> N.lt(x,z):
  %eq : N.lt(x,_)
  p

def rank_room(+h: Nat,+l: Nat,+cap: Nat,+high: Nat,+limit: Nat,
    low: N.lt(l,cap),hi: N.lt(h,high),eq: {Nat.mul(high,cap) == limit : Nat}) -> N.lt(Nat.add(Nat.mul(h,cap),l),limit):
  +p = Nat.mul(h,cap)
  +r = Nat.mul(1n+h,cap)
  %eq : N.lt(Nat.add(p,l),_)
  N.lt_of_lt_of_le(Nat.add(p,l),r,Nat.mul(high,cap),
    lt_top(Nat.add(p,l),Nat.add(p,cap),r,
      Equal.sym(Nat,r,Nat.add(p,cap),N.succ_mul(h,cap)),
      N.add_lt_add_left(l,cap,p,low)),
    N.mul_le_mul_right(1n+h,high,cap,N.succ_le_of_lt(h,high,hi)))

def le_transport(+a: Nat,+b: Nat,+c: Nat,+d: Nat,x: {a == c : Nat},y: {b == d : Nat},h: N.le(a,b)) -> N.le(c,d):
  %x : N.le(_,d)
  %y : N.le(a,_)
  h

def pow_le(+a: Nat,+b: Nat,h: N.le(a,b)) -> N.le(L.pow2(a),L.pow2(b)):
  le_transport(Nat.pow(2n,a),Nat.pow(2n,b),L.pow2(a),L.pow2(b),Cross.binary(a),Cross.binary(b),Pow.power_mono(a,b,2n,{==},h))

def width_contra(large: Bool,+floor: Nat,+m: Nat,test: {Nat.is_lt(floor,53n) == large : Bool},lo: N.le(L.pow2(floor),m),hi: N.lt(m,L.pow2(53n))) -> N.le(1n+floor,53n):
  match large:
    case True{}: N.succ_le_of_lt(floor,53n,test)
    case False{}:
      +q = N.le_of_not_lt(floor,53n,test)
      Empty.absurd(N.le(1n+floor,53n),N.lt_irrefl(L.pow2(53n))(N.lt_of_le_of_lt(L.pow2(53n),m,L.pow2(53n),
        N.le_trans(L.pow2(53n),L.pow2(floor),m,pow_le(53n,floor,q),lo),hi)))
def rank_nz(zero: Bool,+w: U32,eq: {U32.is_zero(w) == False{} : Bool},test: {Nat.is_lt(0n,U32.to_nat(w)) == zero : Bool}) -> N.lt(0n,U32.to_nat(w)):
  match zero:
    case True{}: test
    case False{}:
      +n = U32.to_nat(w)
      +e = L.u32_to_nat_inj(w,0,N.le_antisymm(n,0n,N.le_of_not_lt(0n,n,test),N.zero_le(n)))
      Empty.absurd(N.lt(0n,n),Trunc.false_true(Equal.trans(Bool,False{},U32.is_zero(w),True{},Equal.sym(Bool,U32.is_zero(w),False{},eq),
        Equal.cong(U32,Bool,U32.is_zero,w,0,e))))

def rank_positive(+a: Nat,+cap: Nat,+b: Nat,p: N.lt(0n,a),positive: N.lt(0n,cap)) -> N.lt(0n,Nat.add(Nat.mul(a,cap),b)):
  +x = Nat.mul(a,cap)
  N.lt_of_lt_of_le(0n,x,Nat.add(x,b),Large.product_positive(a,cap,p,positive),N.le_add_right(x,b))

def sum_positive(hi_zero: Bool,lo_zero: Bool,+h: U32,+lo: U32,+cap: Nat,
    hz: {U32.is_zero(h) == hi_zero : Bool},lz: {U32.is_zero(lo) == lo_zero : Bool},
    not_both: {Bool.and(hi_zero,lo_zero) == False{} : Bool},pos: N.lt(0n,cap)) -> N.lt(0n,Nat.add(Nat.mul(U32.to_nat(h),cap),U32.to_nat(lo))):
  match hi_zero lo_zero:
    case False{} _:
      rank_positive(U32.to_nat(h),cap,U32.to_nat(lo),rank_nz(Nat.is_lt(0n,U32.to_nat(h)),h,hz,{==}),pos)
    case True{} False{}:
      +l = U32.to_nat(lo)
      +p = Nat.mul(U32.to_nat(h),cap)
      N.lt_of_lt_of_le(0n,l,Nat.add(p,l),rank_nz(Nat.is_lt(0n,l),lo,lz,{==}),N.le_add_left(l,p))
    case True{} True{}: Empty.absurd(N.lt(0n,Nat.add(Nat.mul(U32.to_nat(h),cap),U32.to_nat(lo))),Trunc.false_true(Equal.sym(Bool,True{},False{},not_both)))

def normal_positive(+w: U32,+lo: U32,+cap: Nat,pos: N.lt(0n,cap),span: N.le(L.pow2(20n),U32.to_nat(U.sig_word(w))) & N.lt(U32.to_nat(U.sig_word(w)),L.pow2(21n))) ->
    N.lt(0n,Nat.add(Nat.mul(U32.to_nat(U.sig_word(w)),cap),U32.to_nat(lo))):
  (fit,_) = span
  +n = U32.to_nat(U.sig_word(w))
  rank_positive(n,cap,U32.to_nat(lo),N.lt_of_lt_of_le(0n,L.pow2(20n),n,B.pow2_pos(20n),fit),pos)

def positive(tiny: Bool,+w: U32,+lo: U32,+cap: Nat,pos: N.lt(0n,cap),test: {U32.is_lt(Field.exponent(w),1) == tiny : Bool},
    sig: {Field.high(w) == Bool.pick(U32,tiny,Sig.fraction(w),U.sig_word(w)) : U32},nz: {zero(w,lo) == False{} : Bool}) ->
    N.lt(0n,Nat.add(Nat.mul(U32.to_nat(Field.high(w)),cap),U32.to_nat(lo))):
  match tiny:
    case True{}:
      +e = Field.exponent(w)
      +z = Field.zero_eq(e,(%L.u32_is_lt_nat(e,1) : {_ == True{} : Bool}; test))
      +h = Sig.fraction(w)
      +no : {Bool.and(U32.is_zero(h),U32.is_zero(lo)) == False{} : Bool} =
        (%Equal.cong(U32,Bool,j => Bool.and(U32.is_zero(j),Bool.and(U32.is_zero(h),U32.is_zero(lo))),e,0,z) : {_ == False{} : Bool}; nz)
      %Equal.sym(U32,Field.high(w),h,sig) : N.lt(0n,Nat.add(Nat.mul(U32.to_nat(_),cap),U32.to_nat(lo)))
      sum_positive(U32.is_zero(h),U32.is_zero(lo),h,lo,cap,{==},{==},no,pos)
    case False{}:
      %Equal.sym(U32,Field.high(w),U.sig_word(w),sig) : N.lt(0n,Nat.add(Nat.mul(U32.to_nat(_),cap),U32.to_nat(lo)))
      normal_positive(w,lo,cap,pos,Sig.sig_range(w))


def lone_length(z: Bool,+x: U32) -> N.le(List.length(&2,U32,F.Big.lone(z,x)),1n):
  match z:
    case False{}: {==}
    case True{}: {==}

def cons_length(+x: U32,xs: List<&2,U32>) -> N.le(List.length(&2,U32,F.Big.cons(x,xs)),1n+List.length(&2,U32,xs)):
  match xs:
    case Nil{}: lone_length(U32.is_zero(x),x)
    case Con{+h,+t}: N.le_refl(2n+List.length(&2,U32,t))

def norm_length(xs: List<&2,U32>) -> N.le(List.length(&2,U32,F.Big.norm(xs)),List.length(&2,U32,xs)):
  match xs:
    case Nil{}: {==}
    case Con{+h,+t}:
      +n = List.length(&2,U32,t)
      +p = F.Big.norm(t)
      +m = List.length(&2,U32,p)
      N.le_trans(List.length(&2,U32,F.Big.cons(h,p)),1n+m,1n+n,cons_length(h,p),N.succ_le_succ(m,n,norm_length(t)))

def count_room(+xs: List<&2,U32>,+cap: Nat,word: {L.pow2(32n) == cap : Nat},fit: N.le(List.length(&2,U32,xs),4n)) -> N.lt(Bits.total(List.length(&2,U32,xs)),cap):
  +n = List.length(&2,U32,xs)
  +k = Bits.total(n)
  +bound = N.add_le_add_right(Nat.mul(n,16n),64n,16n,N.mul_le_mul_right(n,4n,16n,fit))
  N.lt_of_le_of_lt(k,2099n,cap,N.le_trans(k,80n,2099n,bound,{==}),Index.word_fit(2099n,cap,word,{==}))

def u01_fit(b: Bool) -> N.le(U32.to_nat(F.u01(b)),1n):
  match b:
    case False{}: {==}
    case True{}: {==}

def asym_rank(+h: U32,+lo: U32,+m: Nat,+cap: Nat,+hidden: U32,+target: Nat,
    words: {h == hidden : U32} & {lo == 0 : U32},e: {m == Nat.add(Nat.mul(U32.to_nat(h),cap),U32.to_nat(lo)) : Nat},
    product: {Nat.mul(U32.to_nat(hidden),cap) == target : Nat}) -> {m == target : Nat}:
  (he,le) = words
  +p = Nat.add(Nat.mul(U32.to_nat(h),cap),U32.to_nat(lo))
  +q = Nat.mul(U32.to_nat(hidden),cap)
  +shaped : {p == q : Nat} = (
    %Equal.sym(U32,h,hidden,he) : {Nat.add(Nat.mul(U32.to_nat(_),cap),U32.to_nat(lo)) == q : Nat};
    %Equal.sym(U32,lo,0,le) : {Nat.add(Nat.mul(U32.to_nat(hidden),cap),U32.to_nat(_)) == q : Nat};
    N.add_zero(q))
  Equal.trans(Nat,m,p,target,e,Equal.trans(Nat,p,q,target,shaped,product))

def product_at(+a: Nat,+b: Nat,+h: Nat,+w: Nat,+target: Nat,
    x: {a == h : Nat},y: {b == w : Nat},z: {Nat.mul(h,w) == target : Nat}) -> {Nat.mul(a,b) == target : Nat}:
  %Equal.sym(Nat,a,h,x) : {Nat.mul(_,b) == target : Nat}
  %Equal.sym(Nat,b,w,y) : {Nat.mul(h,_) == target : Nat}
  z

def shape(near: Bool,+w: U32,+lo: U32,+m: Nat,+cap: Nat,+half: Nat,+top: Nat,tag: {Field.near(w,lo) == near : Bool},
    +word: {L.pow2(32n) == cap : Nat},eq: {m == Nat.add(Nat.mul(U32.to_nat(Field.high(w)),cap),U32.to_nat(lo)) : Nat},
    bound: N.lt(m,top),hidden: {Nat.mul(U32.to_nat(1048576),cap) == half : Nat}) ->
    Shape.Limit(near,m,Shift.before(Field.biased(w)),Shift.mp(Field.biased(w),F.u01(near)),half,top):
  match near:
    case False{}:
      +a = Shift.before(Field.biased(w))
      +value = U32.to_nat(a)
      (bound,Equal.sym(U32,U32.add(a,0),a,Pick.zero_add(a,cap,word,
        (%word : N.lt(value,_); L.u32_to_nat_lt(a)))))
    case True{}:
      asym_rank(Field.high(w),lo,m,cap,1048576,half,Field.near_exact(w,lo,tag),eq,hidden)

def hidden_power(+cap: Nat,+word: {L.pow2(32n) == cap : Nat}) ->
    {Nat.mul(U32.to_nat(1048576),cap) == L.pow2(52n) : Nat}:
  product_at(U32.to_nat(1048576),cap,L.pow2(20n),L.pow2(32n),L.pow2(52n),
    Word.shifted(20n,1048576,{==},{==}),Equal.sym(Nat,L.pow2(32n),cap,word),Powers.split_power(20n,32n,52n,{==}))

def power_double(+k: Nat) -> {Nat.double(L.pow2(k)) == L.pow2(1n+k) : Nat}:
  {==}

def width_fit(+f: List<&2,U32>,+base: Nat,+floor: Nat,+width: {U32.to_nat(F.Big.bits(f)) == 1n+floor : Nat},
    low: N.le(L.pow2(floor),Big.value(base,f)),room: N.lt(Big.value(base,f),L.pow2(53n))) -> N.le(U32.to_nat(F.Big.bits(f)),53n):
  le_transport(1n+floor,53n,U32.to_nat(F.Big.bits(f)),53n,Equal.sym(Nat,U32.to_nat(F.Big.bits(f)),1n+floor,width),{==},
    width_contra(Nat.is_lt(floor,53n),floor,Big.value(base,f),{==},low,room))

def start_at(+w: U32,+lo: U32,+f: List<&2,U32>,+base: Nat,+cap: Nat,+q: Nat,+hal: Nat,+top: Nat,
    +radix: Fix.Radix<base,cap>,+word: {L.pow2(32n) == cap : Nat},doubled: {Nat.double(hal) == top : Nat},wide: N.lt(top,q),
    be: N.le(U32.to_nat(Field.biased(w)),2046n),room: N.lt(Big.value(base,f),top),hidden: {Nat.mul(U32.to_nat(1048576),cap) == hal : Nat},
    rank: {Big.value(base,f) == Nat.add(Nat.mul(U32.to_nat(Field.high(w)),cap),U32.to_nat(lo)) : Nat},
    width: N.le(U32.to_nat(F.Big.bits(f)),53n),valid: Canon.canonical(f,base),proof: Bits.Bits<base,f>) ->
    Start.Ready(base,Big.value(base,f),q,Start.init(f,Field.biased(w),adjust(w,lo))):
  +near = Field.near(w,lo)
  Start.start(f,Field.biased(w),adjust(w,lo),near,base,cap,hal,top,q,radix,word,doubled,wide,
    shape(near,w,lo,Big.value(base,f),cap,hal,top,{==},word,rank,room,hidden),be,u01_fit(near),width,proof,valid)

type Prepared<-base: Nat,-f: List<&2,U32>,-be: U32,-t: U32,-q: Nat> is Type:
  Prepared{be_room: N.le(U32.to_nat(be),2046n),bits_room: N.le(U32.to_nat(F.Big.bits(f)),53n),
    started: Start.Ready(base,Big.value(base,f),q,Start.init(f,be,t))}

def with_bits(+w: U32,+lo: U32,+f: List<&2,U32>,+base: Nat,+cap: Nat,+q: Nat,+radix: Fix.Radix<base,cap>,+word: {L.pow2(32n) == cap : Nat},
    power: {Nat.pow(10n,16n) == q : Nat},+be: N.le(U32.to_nat(Field.biased(w)),2046n),
    +room: N.lt(Big.value(base,f),L.pow2(53n)),rank: {Big.value(base,f) == Nat.add(Nat.mul(U32.to_nat(Field.high(w)),cap),U32.to_nat(lo)) : Nat},
    valid: Canon.canonical(f,base),proof: Bits.Bits<base,f>) -> Prepared<base,f,Field.biased(w),adjust(w,lo),q>:
  Bits.Bits{+floor,+width,+low,+high} = proof
  +b_fit = width_fit(f,base,floor,width,low,room)
  Prepared{be,b_fit,start_at(w,lo,f,base,cap,q,L.pow2(52n),L.pow2(53n),radix,word,power_double(52n),
    lt_top(L.pow2(53n),Nat.pow(10n,16n),q,power,Limit.limit(base,cap,radix)),be,room,hidden_power(cap,word),rank,
    b_fit,valid,Bits.Bits{floor,width,low,high})}

def bits_nonzero(f: List<&2,U32>,+base: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},half: {L.pow2(16n) == base : Nat},
    length: N.lt(Bits.total(List.length(&2,U32,f)),cap),nonzero: N.lt(0n,Big.value(base,f)),proof: Canon.canonical(f,base)) -> Bits.Bits<base,f>:
  match f:
    case Nil{}: Empty.absurd(Bits.Bits<base,Nil{}>,N.lt_irrefl(0n)(nonzero))
    case Con{+h,+t}: Bits.bits(h,t,base,cap,word,half,length,proof)

def with_list(+w: U32,+lo: U32,+f: List<&2,U32>,+base: Nat,+cap: Nat,+q: Nat,+radix: Fix.Radix<base,cap>,+word: {L.pow2(32n) == cap : Nat},half: {L.pow2(16n) == base : Nat},
    power: {Nat.pow(10n,16n) == q : Nat},be: N.le(U32.to_nat(Field.biased(w)),2046n),room: N.lt(Big.value(base,f),L.pow2(53n)),nonzero: N.lt(0n,Big.value(base,f)),
    rank: {Big.value(base,f) == Nat.add(Nat.mul(U32.to_nat(Field.high(w)),cap),U32.to_nat(lo)) : Nat},length: N.lt(Bits.total(List.length(&2,U32,f)),cap),
    proof: Canon.canonical(f,base) & Canon.canonical(f,base) & Big.limbs(f,base)) ->
    Prepared<base,f,Field.biased(w),adjust(w,lo),q>:
  (first,second,_) = proof
  with_bits(w,lo,f,base,cap,q,radix,word,power,be,room,rank,first,bits_nonzero(f,base,cap,word,half,length,nonzero,second))

def lt_left(+x: Nat,+y: Nat,+z: Nat,eq: {x == y : Nat},p: N.lt(x,z)) -> N.lt(y,z):
  %eq : N.lt(_,z)
  p

def ready_at(+w: U32,+lo: U32,+base: Nat,+cap: Nat,+q: Nat,+radix: Fix.Radix<base,cap>,
    +word: {L.pow2(32n) == cap : Nat},half: {L.pow2(16n) == base : Nat},+cap_pos: N.lt(0n,cap),power: {Nat.pow(10n,16n) == q : Nat},
    +nz: {zero(w,lo) == False{} : Bool},+limit: {Nat.mul(L.pow2(21n),cap) == L.pow2(53n) : Nat},
    field: Field.FieldProof<w,U32.is_lt(Field.exponent(w),1)>,
    source: {Big.value(base,coeff(w,lo)) == Nat.add(Nat.mul(U32.to_nat(Field.high(w)),cap),U32.to_nat(lo)) : Nat} & Canon.canonical(coeff(w,lo),base)) ->
    Prepared<base,coeff(w,lo),Field.biased(w),adjust(w,lo),q>:
  Field.FieldProof{high,be,sig} = field
  (+rank,canonical) = source
  +f = coeff(w,lo)
  +h = U32.to_nat(Field.high(w))
  +l = U32.to_nat(lo)
  +n = Nat.add(Nat.mul(h,cap),l)
  +m = Big.value(base,f)
  +lo_fit : N.lt(l,cap) = lt_top(l,L.pow2(32n),cap,word,L.u32_to_nat_lt(lo))
  +room : N.lt(m,L.pow2(53n)) = lt_left(n,m,L.pow2(53n),Equal.sym(Nat,m,n,rank),
    rank_room(h,l,cap,L.pow2(21n),L.pow2(53n),lo_fit,high,limit))
  +nonzero : N.lt(0n,m) = lt_top(0n,n,m,Equal.sym(Nat,m,n,rank),
    positive(U32.is_lt(Field.exponent(w),1),w,lo,cap,cap_pos,{==},sig,nz))
  with_list(w,lo,f,base,cap,q,radix,word,half,power,be,room,nonzero,rank,
    count_room(f,cap,word,norm_length(Mantissa.pair(lo,Mantissa.pair(Field.high(w),Nil{})))),Digit.split(f,base,canonical))

def from_words(+w: U32,+lo: U32,+base: Nat,+cap: Nat,+q: Nat,+radix: Fix.Radix<base,cap>,power: {Nat.pow(10n,16n) == q : Nat},
    finite: {U32.is_eq(Field.exponent(w),2047) == False{} : Bool},nz: {zero(w,lo) == False{} : Bool}) ->
    Prepared<base,coeff(w,lo),Field.biased(w),adjust(w,lo),q>:
  Fix.Radix{+half,+word,+square,_,base_pos} = radix
  +c : N.lt(0n,cap) = (%word : N.lt(0n,_); B.pow2_pos(32n))
  +e = Equal.trans(Nat,Nat.mul(L.pow2(21n),cap),Nat.mul(L.pow2(21n),L.pow2(32n)),L.pow2(53n),
    Equal.cong(Nat,Nat,k => Nat.mul(L.pow2(21n),k),cap,L.pow2(32n),Equal.sym(Nat,L.pow2(32n),cap,word)),Powers.split_power(21n,32n,53n,{==}))
  ready_at(w,lo,base,cap,q,radix,word,half,c,power,nz,e,Field.exact(w,finite),
    Mantissa.exact(Field.high(w),lo,base,cap,half,word,Equal.sym(Nat,cap,Nat.mul(base,base),square),base_pos))

def actual(+w: U32,+lo: U32) ->
    {F.Sh.finite(Field.exponent(w),Sig.fraction(w),lo) == F.Sh.fin(parity(lo),Start.finished(coeff(w,lo),Field.biased(w),adjust(w,lo),parity(lo))) : String}:
  Start.actual_render(coeff(w,lo),Field.biased(w),adjust(w,lo),parity(lo))
