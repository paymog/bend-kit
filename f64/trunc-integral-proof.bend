import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./trunc-proof.bend as T
import ./trunc-mask-proof.bend as Mask
import ./trunc-order-bits.bend as B
import ../bits/field-proof.bend as W
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def keep_high(+n: Nat, +skip: Nat, +cut: Nat, w: Word(n), h: N.le(cut,skip)) ->
    {W.high(n,skip,W.clear_low(n,cut,w)) == W.high(n,skip,w) : Nat}:
  match n skip cut w:
    case 0n _ _ WNil{}:
      {==}
    case 1n+p _ 0n WCon{b,t}:
      {==}
    case 1n+ +p 0n 1n+ +c WCon{+b,+t}:
      Empty.absurd({W.high(1n+p,0n,W.clear_low(1n+p,1n+c,WCon{b,t})) == W.high(1n+p,0n,WCon{b,t}) : Nat},T.false_true(h))
    case 1n+ +p 1n+ +s 1n+ +c WCon{b,+t}:
      keep_high(p,s,c,t,h)

def shift_trim(+skip: Nat, +cut: Nat, hi: U32, h: N.le(cut,skip)) ->
    {U32.shrn(B.trim_word(cut,hi),skip) == U32.shrn(hi,skip) : U32}:
  match hi:
    case U32{+w}:
      +z = W.clear_low(32n,cut,w)
      L.u32_to_nat_inj(U32.shrn(U32{z},skip),U32.shrn(U32{w},skip),
        Equal.trans(Nat,U32.to_nat(U32.shrn(U32{z},skip)),W.high(32n,skip,z),U32.to_nat(U32.shrn(U32{w},skip)),
          W.shrn_high(skip,U32{z}),Equal.trans(Nat,W.high(32n,skip,z),W.high(32n,skip,w),U32.to_nat(U32.shrn(U32{w},skip)),
            keep_high(32n,skip,cut,w,h),Equal.sym(Nat,U32.to_nat(U32.shrn(U32{w},skip)),W.high(32n,skip,w),W.shrn_high(skip,U32{w})))))

def exponent_trim(+cut: Nat, +hi: U32, h: N.le(cut,20n)) -> {M.exponent(B.trim_word(cut,hi)) == M.exponent(hi) : Nat}:
  Equal.cong(U32,Nat,u => U32.to_nat(U32.and(u,2047)),U32.shrn(B.trim_word(cut,hi),20n),U32.shrn(hi,20n),shift_trim(20n,cut,hi,h))

def clear_again(+n: Nat, +k: Nat, w: Word(n)) -> {W.clear_low(n,k,W.clear_low(n,k,w)) == W.clear_low(n,k,w) : Word(n)}:
  match n k w:
    case 0n _ WNil{}:
      {==}
    case 1n+p 0n WCon{b,t}:
      {==}
    case 1n+ +p 1n+ +q WCon{b,+t}:
      Mask.cons(p,False{},W.clear_low(p,q,W.clear_low(p,q,t)),W.clear_low(p,q,t),clear_again(p,q,t))

def trim_again(+k: Nat, w: U32) -> {B.trim_word(k,B.trim_word(k,w)) == B.trim_word(k,w) : U32}:
  match w:
    case U32{+bits}:
      +t = W.clear_low(32n,k,bits)
      Equal.cong(Word(32n),U32,v => U32{v},W.clear_low(32n,k,t),t,clear_again(32n,k,bits))

def cut_again(+k: Nat, +hi: U32, +lo: U32) ->
    {M.cut(k,B.trim_word(Nat.sub(k,32n),hi),B.trim_word(k,lo)) == M.cut(k,hi,lo) : F.F64}:
  +h = B.trim_word(Nat.sub(k,32n),hi)
  +l = B.trim_word(k,lo)
  %Equal.sym(U32,B.trim_word(Nat.sub(k,32n),h),h,trim_again(Nat.sub(k,32n),hi)) : {F.F64{_,B.trim_word(k,l)} == F.F64{h,l} : F.F64}
  Equal.cong(U32,F.F64,v => F.F64{h,v},B.trim_word(k,l),l,trim_again(k,lo))

def sign_only(bit: Bool, n: Nat) -> Word(1n+n):
  match n:
    case 0n:
      WCon{bit,WNil{}}
    case 1n+p:
      WCon{False{},sign_only(bit,p)}

def keep_only_sign(+n: Nat, w: Word(1n+n)) -> {W.clear_low(1n+n,n,w) == sign_only(B.top(n,w),n) : Word(1n+n)}:
  match n w:
    case 0n WCon{b,WNil{}}:
      {==}
    case 1n+ +p WCon{b,+t}:
      Mask.cons(1n+p,False{},W.clear_low(1n+p,p,t),sign_only(B.top(p,t),p),keep_only_sign(p,t))

def sign_only_fixed(bit: Bool) -> {M.truncate(F.F64{U32{sign_only(bit,31n)},0}) == F.F64{U32{sign_only(bit,31n)},0} : F.F64}:
  match bit:
    case False{}:
      {==}
    case True{}:
      {==}

def small_fixed(hi: U32) -> {M.truncate(F.F64{B.trim_word(31n,hi),0}) == F.F64{B.trim_word(31n,hi),0} : F.F64}:
  match hi:
    case U32{+w}:
      %Equal.sym(Word(32n),W.clear_low(32n,31n,w),sign_only(B.top(31n,w),31n),keep_only_sign(31n,w)) :
        {M.truncate(F.F64{U32{_},0}) == F.F64{U32{_},0} : F.F64}
      sign_only_fixed(B.top(31n,w))

def normal_fixed(+e: Nat, +hi: U32, +lo: U32, +h: {Nat.is_lt(e,1023n) == False{} : Bool}, ee: {M.exponent(hi) == e : Nat}) ->
    {M.truncate(M.cut(Nat.sub(1075n,e),hi,lo)) == M.cut(Nat.sub(1075n,e),hi,lo) : F.F64}:
  +k = Nat.sub(1075n,e)
  +kh = Nat.sub(k,32n)
  +a = B.trim_word(kh,hi)
  +b = B.trim_word(k,lo)
  +hk : N.le(k,52n) = N.sub_le_sub_left(1023n,e,N.le_of_not_lt(e,1023n,h),1075n)
  +eq = Equal.trans(Nat,M.exponent(a),M.exponent(hi),e,exponent_trim(kh,hi,N.sub_le_sub_right(k,52n,hk,32n)),ee)
  %Equal.sym(Nat,M.exponent(a),e,eq) : {M.choose(Nat.is_lt(_,1023n),_,a,b) == M.cut(k,hi,lo) : F.F64}
  %Equal.sym(Bool,Nat.is_lt(e,1023n),False{},h) : {M.choose(_,e,a,b) == M.cut(k,hi,lo) : F.F64}
  cut_again(k,hi,lo)

def model_case(small: Bool, +hi: U32, +lo: U32, h: {Nat.is_lt(M.exponent(hi),1023n) == small : Bool}) ->
    {M.truncate(M.choose(small,M.exponent(hi),hi,lo)) == M.choose(small,M.exponent(hi),hi,lo) : F.F64}:
  match small:
    case True{}:
      small_fixed(hi)
    case False{}:
      normal_fixed(M.exponent(hi),hi,lo,h,{==})

def model_fixed(x: F.F64) -> {M.truncate(M.truncate(x)) == M.truncate(x) : F.F64}:
  match x:
    case F.F64{+hi,+lo}:
      model_case(Nat.is_lt(M.exponent(hi),1023n),hi,lo,{==})

def integral(+x: F.F64, nn: {F.F64.is_nan(x) == False{} : Bool}) -> {M.truncate(F.F64.trunc(x)) == F.F64.trunc(x) : F.F64}:
  %Equal.sym(F.F64,F.F64.trunc(x),M.truncate(x),T.exact(x,nn)) : {M.truncate(_) == _ : F.F64}
  model_fixed(x)
