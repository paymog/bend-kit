import Base
import ./pure.bend as R
import ./decimal-div10-proof.bend as D
import ./decimal-negate-proof.bend as Neg
import ./decimal-parse-proof.bend as Parse
import ./decimal-width-proof.bend as Width
import ./length-range-proof.bend as Range
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def not_true(yes: Bool,eq: {yes == True{} : Bool},no: {yes == False{} : Bool}) -> Empty:
  B.false_ne_true()(Equal.trans(Bool,False{},yes,True{},Equal.sym(Bool,yes,False{},no),eq))

def below(flag: Bool,+x: Nat,+y: Nat,seen: {Nat.is_lt(y,x) == flag : Bool},impossible: N.lt(y,x) -> Empty) -> N.le(x,y):
  match flag:
    case False{}: N.le_of_not_lt(y,x,seen)
    case True{}: Empty.absurd(N.le(x,y),impossible(seen))

def upper_lt(+cap: Nat,+top: Nat,+hi: Nat,+lo: Nat,high: N.lt(hi,top),low: N.lt(lo,cap)) -> N.lt(D.pair(cap,hi,lo),Nat.mul(top,cap)):
  +p = Nat.mul(hi,cap)
  N.lt_of_lt_of_le(Nat.add(p,lo),Nat.add(p,cap),Nat.mul(top,cap),N.add_lt_add_left(lo,cap,p,low),
    (%N.succ_mul(hi,cap) : N.le(_,Nat.mul(top,cap)); N.mul_le_mul_right(1n+hi,top,cap,N.succ_le_of_lt(hi,top,high))))

def rank_lower(+cap: Nat,+top: Nat,+hi: Nat,+lo: Nat,h: N.le(top,hi)) -> N.le(Nat.mul(top,cap),D.pair(cap,hi,lo)):
  N.le_trans(Nat.mul(top,cap),Nat.mul(hi,cap),D.pair(cap,hi,lo),N.mul_le_mul_right(top,hi,cap,h),N.le_add_right(Nat.mul(hi,cap),lo))

def next_pow(+n: Nat,+top: Nat,eq: {L.pow2(n) == top : Nat}) -> {L.pow2(1n+n) == Nat.double(top) : Nat}:
  Equal.cong(Nat,Nat,Nat.double,L.pow2(n),top,eq)

def cap_double(+cap: Nat,+top: Nat,word: {U32.to_nat(2147483648) == top : Nat},width: {L.pow2(32n) == cap : Nat}) -> {cap == Nat.add(top,top) : Nat}:
  +e : {L.pow2(31n) == top : Nat} = Equal.trans(Nat,L.pow2(31n),U32.to_nat(2147483648),top,Equal.sym(Nat,U32.to_nat(2147483648),L.pow2(31n),Range.half()),word)
  Equal.trans(Nat,cap,Nat.double(top),Nat.add(top,top),
    Equal.trans(Nat,cap,L.pow2(32n),Nat.double(top),Equal.sym(Nat,L.pow2(32n),cap,width),
      next_pow(31n,top,e)),N.double_eq_add(top))

def positive_of_sum(y: Nat,+x: Nat,+cap: Nat,room: N.lt(x,cap),sum: {Nat.add(y,x) == cap : Nat}) -> N.lt(0n,y):
  match y:
    case 0n: Empty.absurd(N.lt(0n,0n),N.lt_irrefl(x)((%Equal.sym(Nat,x,cap,sum) : N.lt(x,_); room)))
    case 1n+p: {==}

def max_rank(+cap: Nat,+top: Nat,+orig: Nat,+mag: Nat,+twice: {cap == Nat.add(top,top) : Nat},
    +low: N.le(Nat.mul(top,cap),orig),sum: {Nat.add(mag,orig) == Nat.mul(cap,cap) : Nat}) -> N.le(mag,Nat.mul(top,cap)):
  +m = Nat.mul(top,cap)
  +both : {Nat.add(mag,orig) == Nat.add(m,m) : Nat} =
    Equal.trans(Nat,Nat.add(mag,orig),Nat.mul(cap,cap),Nat.add(m,m),sum,
      Equal.trans(Nat,Nat.mul(cap,cap),Nat.mul(Nat.add(top,top),cap),Nat.add(m,m),
        Equal.cong(Nat,Nat,x => Nat.mul(x,cap),cap,Nat.add(top,top),twice),N.add_mul(top,top,cap)))
  below(Nat.is_lt(m,mag),mag,m,{==},greater =>
    +bad = N.lt_of_lt_of_le(Nat.add(m,m),Nat.add(mag,m),Nat.add(mag,orig),
      N.add_lt_add_right(m,mag,m,greater),N.add_le_add_left(m,orig,mag,low))
    N.lt_irrefl(Nat.add(m,m))((%both : N.lt(Nat.add(m,m),_); bad)))

def neg_value(+cap: Nat,+h: U32,+l: U32) -> Nat:
  D.number(cap,Neg.n_hi(R.i64.neg(h,l)),Neg.n_lo(R.i64.neg(h,l)))

def pair_equal(p: U32 & U32,+h: U32,+l: U32,hi: {Neg.n_hi(p) == h : U32},lo: {Neg.n_lo(p) == l : U32}) -> {p == (h,l) : U32 & U32}:
  (a,b) = p
  %hi : {(a,b) == (_,l) : U32 & U32}
  %lo : {(a,b) == (a,_) : U32 & U32}
  {==}

def double_neg(+cap: Nat,+h: U32,+l: U32,+width: Neg.WordWidth<cap>,+cap_pos: N.lt(0n,cap),positive: N.lt(0n,D.number(cap,h,l))) ->
    {R.i64.neg(Neg.n_hi(R.i64.neg(h,l)),Neg.n_lo(R.i64.neg(h,l))) == (h,l) : U32 & U32}:
  +a = Neg.n_hi(R.i64.neg(h,l))
  +b = Neg.n_lo(R.i64.neg(h,l))
  +aa = Neg.n_hi(R.i64.neg(a,b))
  +bb = Neg.n_lo(R.i64.neg(a,b))
  +x = D.number(cap,h,l)
  +y = D.number(cap,a,b)
  +z = D.number(cap,aa,bb)
  +sum : {Nat.add(y,x) == Nat.mul(cap,cap) : Nat} = Neg.sum_total(cap,h,l,Neg.width_of(cap,width),positive)
  +nonzero = positive_of_sum(y,x,Nat.mul(cap,cap),Neg.rank_lt(cap,h,l,Neg.width_of(cap,width)),sum)
  +second : {Nat.add(z,y) == Nat.mul(cap,cap) : Nat} = Neg.sum_total(cap,a,b,Neg.width_of(cap,width),nonzero)
  +tot = Equal.trans(Nat,Nat.add(z,y),Nat.mul(cap,cap),Nat.add(x,y),second,
    Equal.trans(Nat,Nat.mul(cap,cap),Nat.add(y,x),Nat.add(x,y),Equal.sym(Nat,Nat.add(y,x),Nat.mul(cap,cap),sum),N.add_comm(y,x)))
  +same = N.add_right_cancel(z,y,x,tot)
  +eh = Parse.hi_inj(cap,aa,bb,h,l,Neg.width_of(cap,width),cap_pos,same)
  +el = Parse.lo_inj(cap,aa,bb,h,l,Neg.width_of(cap,width),same)
  pair_equal(R.i64.neg(a,b),h,l,eh,el)

def hi_at_most(+cap: Nat,+top: Nat,+hi: Nat,+lo: Nat,+pos: N.lt(0n,cap),+bound: N.le(D.pair(cap,hi,lo),Nat.mul(top,cap))) -> N.le(hi,top):
  +p = Nat.mul(hi,cap)
  +m = Nat.mul(top,cap)
  +used = N.le_trans(p,D.pair(cap,hi,lo),m,N.le_add_right(p,lo),bound)
  below(Nat.is_lt(top,hi),hi,top,{==},greater =>
    not_true(Nat.is_lt(m,p),D.mul_lt_pos_right(top,hi,cap,greater,pos),N.not_lt_of_le(p,m,used)))

def lower_zero(+cap: Nat,+lo: Nat,+top: Nat,bound: N.le(D.pair(cap,top,lo),Nat.mul(top,cap))) -> {lo == 0n : Nat}:
  +m = Nat.mul(top,cap)
  Width.le_zero(lo,below(Nat.is_lt(0n,lo),lo,0n,{==},pos =>
    +p : N.lt(m,Nat.add(m,lo)) = (%N.add_zero(m) : N.lt(_,Nat.add(m,lo)); N.add_lt_add_left(0n,lo,m,pos))
    not_true(Nat.is_lt(m,Nat.add(m,lo)),p,N.not_lt_of_le(Nat.add(m,lo),m,bound))))

def int_limit(+cap: Nat,+hi: U32,+lo: U32,+top: Nat) -> Data:
  N.le(D.number(cap,hi,lo),Nat.mul(top,cap))

def or_true(a: Bool) -> {Bool.or(a,True{}) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def allowed_at(small: Bool,+cap: Nat,+top: Nat,+word: U32,+hi: U32,+lo: U32,+top_word: {U32.to_nat(word) == top : Nat},+pos: N.lt(0n,cap),
    +bound: int_limit(cap,hi,lo,top),test: {U32.is_lt(hi,word) == small : Bool}) ->
    {Bool.or(U32.is_lt(hi,word),Bool.and(U32.is_eq(hi,word),U32.is_eq(lo,0))) == True{} : Bool}:
  match small:
    case True{}:
      %Equal.sym(Bool,U32.is_lt(hi,word),True{},test) : {Bool.or(_,Bool.and(U32.is_eq(hi,word),U32.is_eq(lo,0))) == True{} : Bool}
      {==}
    case False{}:
      +x = U32.to_nat(hi)
      +y = U32.to_nat(lo)
      +below_top : {Nat.is_lt(x,top) == False{} : Bool} = (
        %top_word : {Nat.is_lt(x,_) == False{} : Bool}
        %L.u32_is_lt_nat(hi,word) : {_ == False{} : Bool}
        test)
      +h = N.le_antisymm(x,top,hi_at_most(cap,top,x,y,pos,bound),N.le_of_not_lt(x,top,below_top))
      +he = L.u32_to_nat_inj(hi,word,Equal.trans(Nat,x,top,U32.to_nat(word),h,Equal.sym(Nat,U32.to_nat(word),top,top_word)))
      +lz = lower_zero(cap,y,top,(%h : N.le(D.pair(cap,_,y),Nat.mul(top,cap)); bound))
      +le = L.u32_to_nat_inj(lo,0,lz)
      %Equal.sym(U32,hi,word,he) : {Bool.or(U32.is_lt(_,word),Bool.and(U32.is_eq(_,word),U32.is_eq(lo,0))) == True{} : Bool}
      %Equal.sym(U32,lo,0,le) : {Bool.or(U32.is_lt(word,word),Bool.and(U32.is_eq(word,word),U32.is_eq(_,0))) == True{} : Bool}
      +refl = L.u32_is_eq_nat(word,word)
      %Equal.sym(Bool,U32.is_eq(word,word),Nat.is_eq(U32.to_nat(word),U32.to_nat(word)),refl) : {Bool.or(U32.is_lt(word,word),Bool.and(_,True{})) == True{} : Bool}
      %Equal.sym(Bool,Nat.is_eq(U32.to_nat(word),U32.to_nat(word)),True{},N.is_eq_refl(U32.to_nat(word))) :
        {Bool.or(U32.is_lt(word,word),Bool.and(_,True{})) == True{} : Bool}
      or_true(U32.is_lt(word,word))

def allowed(small: Bool,+cap: Nat,+top: Nat,+hi: U32,+lo: U32,top_word: {U32.to_nat(2147483648) == top : Nat},pos: N.lt(0n,cap),
    bound: int_limit(cap,hi,lo,top),test: {U32.is_lt(hi,2147483648) == small : Bool}) ->
    {Bool.or(U32.is_lt(hi,2147483648),Bool.and(U32.is_eq(hi,2147483648),U32.is_eq(lo,0))) == True{} : Bool}:
  allowed_at(small,cap,top,2147483648,hi,lo,top_word,pos,bound,test)
