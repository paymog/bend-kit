import Base
import ./pure.bend as R
import ./decimal-div10-proof.bend as D
import ./decimal-string-proof.bend as S
import ./decimal-width-proof.bend as Width
import ./decimal-parse-proof.bend as Parse
import ./decimal-negate-proof.bend as Neg
import ./decimal-signed-proof.bend as Signed
import ./decode-wire-num-proof.bend as Num
import ./length-range-proof.bend as Range
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def shrink_one(f: Nat,+x: Nat) -> {S.shrink(1n+f,x) == Nat.div(S.shrink(f,x),10n) : Nat}:
  match f:
    case 0n: {==}
    case 1n+g: shrink_one(g,Nat.div(x,10n))

def pad(+f: Nat,+x: Nat,h: {S.shrink(f,x) == 0n : Nat}) -> {S.shrink(1n+f,x) == 0n : Nat}:
  %Equal.sym(Nat,S.shrink(1n+f,x),Nat.div(S.shrink(f,x),10n),shrink_one(f,x)) : {_ == 0n : Nat}
  Equal.cong(Nat,Nat,n => Nat.div(n,10n),S.shrink(f,x),0n,h)

def magnitude(+neg: Bool,+hi: U32,+lo: U32) -> U32 & U32:
  Bool.pick(U32 & U32,neg,R.i64.neg(hi,lo),(hi,lo))

def digits(+neg: Bool,+hi: U32,+lo: U32) -> String:
  R.u64.show(Neg.n_hi(magnitude(neg,hi,lo)),Neg.n_lo(magnitude(neg,hi,lo)))

def signed_text(neg: Bool,+hi: U32,+lo: U32,test: {U32.is_le(2147483648,hi) == neg : Bool}) ->
    {R.i64.show(hi,lo) == Bool.pick(String,neg,"-" ++ digits(neg,hi,lo),digits(neg,hi,lo)) : String}:
  match neg:
    case True{}:
      %Equal.sym(Bool,U32.is_le(2147483648,hi),True{},test) : {R.i64.show.of(magnitude(_,hi,lo),_) == "-" ++ digits(True{},hi,lo) : String}
      {==}
    case False{}:
      %Equal.sym(Bool,U32.is_le(2147483648,hi),False{},test) : {R.i64.show.of(magnitude(_,hi,lo),_) == digits(False{},hi,lo) : String}
      {==}

def at_least_at(+cap: Nat,+top: Nat,+word: U32,+h: U32,+l: U32,top_word: {U32.to_nat(word) == top : Nat},test: {U32.is_le(word,h) == True{} : Bool}) ->
    N.le(Nat.mul(top,cap),D.number(cap,h,l)):
  Signed.rank_lower(cap,top,U32.to_nat(h),U32.to_nat(l),
    (%top_word : N.le(_,U32.to_nat(h)); %L.u32_is_le_nat(word,h) : {_ == True{} : Bool}; test))

def at_least(+cap: Nat,+top: Nat,+h: U32,+l: U32,top_word: {U32.to_nat(2147483648) == top : Nat},test: {U32.is_le(2147483648,h) == True{} : Bool}) ->
    N.le(Nat.mul(top,cap),D.number(cap,h,l)):
  at_least_at(cap,top,2147483648,h,l,top_word,test)

def hi_small_at(+hi: U32,+word: U32,test: {U32.is_le(word,hi) == False{} : Bool}) -> {U32.is_lt(hi,word) == True{} : Bool}:
  +h = U32.to_nat(hi)
  +top = U32.to_nat(word)
  %Equal.sym(Bool,U32.is_lt(hi,word),Nat.is_lt(h,top),L.u32_is_lt_nat(hi,word)) : {_ == True{} : Bool}
  N.lt_of_not_le(top,h,(%L.u32_is_le_nat(word,hi) : {_ == False{} : Bool}; test))

def hi_small(+hi: U32,test: {U32.is_le(2147483648,hi) == False{} : Bool}) -> {U32.is_lt(hi,2147483648) == True{} : Bool}:
  hi_small_at(hi,2147483648,test)

def prod_pos(a: Nat,+b: Nat,pa: N.lt(0n,a),pb: N.lt(0n,b)) -> N.lt(0n,Nat.mul(a,b)):
  match a:
    case 0n: Empty.absurd(N.lt(0n,Nat.mul(0n,b)),N.lt_zero(0n,pa))
    case 1n+ +p:
      %Equal.sym(Nat,Nat.mul(1n+p,b),Nat.add(Nat.mul(p,b),b),N.succ_mul(p,b)) : N.lt(0n,_)
      N.lt_of_lt_of_le(0n,b,Nat.add(Nat.mul(p,b),b),pb,N.le_add_left(b,Nat.mul(p,b)))

def nonzero_high(+hi: U32,+lo: U32,+cap: Nat,+top: Nat,+word: {U32.to_nat(2147483648) == top : Nat},pos: N.lt(0n,cap),
    test: {U32.is_le(2147483648,hi) == True{} : Bool}) -> N.lt(0n,D.number(cap,hi,lo)):
  N.lt_of_lt_of_le(0n,Nat.mul(top,cap),D.number(cap,hi,lo),
    prod_pos(top,cap,Range.word_lt(0,2147483648,top,word,{==}),pos),at_least(cap,top,hi,lo,word,test))

def bound(neg: Bool,+hi: U32,+lo: U32,+top: Nat,+cap: Nat,+word: {U32.to_nat(2147483648) == top : Nat},
    +width: Neg.WordWidth<cap>,pos: N.lt(0n,cap),+test: {U32.is_le(2147483648,hi) == neg : Bool}) ->
    Signed.int_limit(cap,Neg.n_hi(magnitude(neg,hi,lo)),Neg.n_lo(magnitude(neg,hi,lo)),top):
  match neg:
    case True{}:
      +pow = Neg.width_of(cap,width)
      Signed.max_rank(cap,top,D.number(cap,hi,lo),Signed.neg_value(cap,hi,lo),Signed.cap_double(cap,top,word,pow),at_least(cap,top,hi,lo,word,test),
        Neg.sum_total(cap,hi,lo,pow,nonzero_high(hi,lo,cap,top,word,pos,test)))
    case False{}:
      +x = D.number(cap,hi,lo)
      N.le_of_lt(x,Nat.mul(top,cap),Signed.upper_lt(cap,top,U32.to_nat(hi),U32.to_nat(lo),Range.word_lt(hi,2147483648,top,word,hi_small(hi,test)),Parse.word_lt(lo,cap,Neg.width_of(cap,width))))

def render_at(+h: U32,+l: U32,+k: U32,+b: Nat,+cap: Nat,+max: Nat,+bits: {k == 16 : U32},+env: D.Radix<k,b,cap>,+pos: N.lt(0n,cap),
    small: N.le(D.number(cap,h,l),max),max_fuel: {S.shrink(19n,max) == 0n : Nat}) ->
    S.Chain(R.u64.show(h,l),0n,D.number(cap,h,l)) & N.le(String.length(R.u64.show(h,l)),19n):
  +x = D.number(cap,h,l)
  +fuel = Width.enough(19n,x,max,small,max_fuel)
  (S.go(20n,False{},h,l,cap,k,b,bits,env,"",x,Unit{},pad(19n,x,fuel),{==},S.division(cap,h,l,k,b,bits,env)),
    Width.at_most(h,l,cap,k,b,bits,env,pos,fuel))

def top_rank(+cap: Nat,+w: U32,+top: Nat,eq: {U32.to_nat(w) == top : Nat}) -> {D.number(cap,w,0) == Nat.mul(top,cap) : Nat}:
  %Equal.sym(Nat,U32.to_nat(w),top,eq) : {D.pair(cap,_,0n) == Nat.mul(top,cap) : Nat}
  N.add_zero(Nat.mul(top,cap))

def render(+h: U32,+l: U32,+k: U32,+b: Nat,+cap: Nat,+top: Nat,+bits: {k == 16 : U32},+env: D.Radix<k,b,cap>,+pos: N.lt(0n,cap),
    top_word: {U32.to_nat(2147483648) == top : Nat},bounded: Signed.int_limit(cap,h,l,top)) ->
    S.Chain(R.u64.show(h,l),0n,D.number(cap,h,l)) & N.le(String.length(R.u64.show(h,l)),19n):
  +x = D.number(cap,h,l)
  +max = D.number(cap,2147483648,0)
  +as_max = top_rank(cap,2147483648,top,top_word)
  +small : N.le(x,max) = (%Equal.sym(Nat,max,Nat.mul(top,cap),as_max) : N.le(x,_); bounded)
  render_at(h,l,k,b,cap,max,bits,env,pos,small,Width.enough_max(cap,k,b,bits,env))

def into_int(neg: Bool,+hi: U32,+lo: U32,+cap: Nat,+top: Nat,+top_word: {U32.to_nat(2147483648) == top : Nat},
    width: Neg.WordWidth<cap>,+pos: N.lt(0n,cap),bounded: Signed.int_limit(cap,Neg.n_hi(magnitude(neg,hi,lo)),Neg.n_lo(magnitude(neg,hi,lo)),top),
    test: {U32.is_le(2147483648,hi) == neg : Bool}) ->
    {R.int.of(R.Num{neg,Neg.n_hi(magnitude(neg,hi,lo)),Neg.n_lo(magnitude(neg,hi,lo)),True{}}) == Some{R.Int{hi,lo}} : Maybe<&1,R.Val>}:
  match neg:
    case False{}: Num.positive_int(hi,lo,hi_small(hi,test))
    case True{}:
      +h = Neg.n_hi(R.i64.neg(hi,lo))
      +l = Neg.n_lo(R.i64.neg(hi,lo))
      Equal.trans(Maybe<&1,R.Val>,R.int.of(R.Num{True{},h,l,True{}}),Some{R.int.mk(R.i64.neg(h,l))},Some{R.Int{hi,lo}},
        Num.negative_int(h,l,Signed.allowed(U32.is_lt(h,2147483648),cap,top,h,l,top_word,pos,bounded,{==})),
        Equal.cong(U32 & U32,Maybe<&1,R.Val>,p => Some{R.int.mk(p)},R.i64.neg(h,l),(hi,lo),
          Signed.double_neg(cap,hi,lo,width,pos,nonzero_high(hi,lo,cap,top,top_word,pos,test))))
