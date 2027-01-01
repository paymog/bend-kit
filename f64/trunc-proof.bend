import Base
import ./f64.bend as F
import ./trunc-model.bend as M
import ./trunc-mask-proof.bend as Mask
import ../bits/field-proof.bend as W
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Impossible(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def false_true(e: {False{} == True{} : Bool}) -> Empty:
  %e : Impossible(_)
  Unit{}

def zero_clear(+n: Nat, +k: Nat, w: Word(n), h: N.le(n,k)) -> {W.clear_low(n,k,w) == Word.zero(n) : Word(n)}:
  match n k w:
    case 0n _ WNil{}:
      {==}
    case 1n+ +p 0n WCon{+b,+t}:
      Empty.absurd({W.clear_low(1n+p,0n,WCon{b,t}) == Word.zero(1n+p) : Word(1n+p)},false_true(h))
    case 1n+ +p 1n+ +q WCon{b,+t}:
      Mask.cons(p,False{},W.clear_low(p,q,t),Word.zero(p),zero_clear(p,q,t,h))

def word_clear_all(+k: Nat, w: U32, h: N.le(32n,k)) -> {U32{W.clear_low(32n,k,W.word(w))} == 0 : U32}:
  match w:
    case U32{+bits}:
      Equal.cong(Word(32n),U32,v => U32{v},W.clear_low(32n,k,bits),Word.zero(32n),zero_clear(32n,k,bits,h))

def clear_none(w: U32) -> {U32{W.clear_low(32n,0n,W.word(w))} == w : U32}:
  match w:
    case U32{bits}:
      {==}

def signed_zero(hi: U32) -> {U32.shln(U32.shrn(hi,31n),31n) == U32{W.clear_low(32n,31n,W.word(hi))} : U32}:
  match hi:
    case U32{+w}:
      %Equal.sym(U32,U32.shrn(U32{w},31n),U32{W.wshr(31n,32n,w)},W.shrn_word(31n,U32{w})) :
        {U32.shln(_,31n) == U32{W.clear_low(32n,31n,w)} : U32}
      Equal.trans(U32,U32.shln(U32{W.wshr(31n,32n,w)},31n),U32{W.wshl(31n,32n,W.wshr(31n,32n,w))},U32{W.clear_low(32n,31n,w)},
        W.shln_word(31n,U32{W.wshr(31n,32n,w)}),
        Equal.cong(Word(32n),U32,v => U32{v},W.wshl(31n,32n,W.wshr(31n,32n,w)),W.clear_low(32n,31n,w),W.shl_shr(32n,31n,w)))

def zero_bits(+hi: U32) -> {F.F64.zero.sign(U32.shrn(hi,31n)) == F.F64{U32{W.clear_low(32n,31n,W.word(hi))},0} : F.F64}:
  Equal.cong(U32,F.F64,v => F.F64{v,0},U32.shln(U32.shrn(hi,31n),31n),U32{W.clear_low(32n,31n,W.word(hi))},signed_zero(hi))

def pieces_zero(+hi: U32, +lo: U32, +k: Nat, e: {k == 0n : Nat}) -> {F.F64{hi,lo} == M.cut(k,hi,lo) : F.F64}:
  %Equal.sym(Nat,k,0n,e) : {F.F64{hi,lo} == M.cut(_,hi,lo) : F.F64}
  %clear_none(hi) : {F.F64{_,lo} == M.cut(0n,hi,lo) : F.F64}
  %clear_none(lo) : {F.F64{U32{W.clear_low(32n,0n,W.word(hi))},_} == M.cut(0n,hi,lo) : F.F64}
  {==}

def sub_cut(+e: Nat) -> {Nat.sub(Nat.sub(1075n,e),32n) == Nat.sub(1043n,e) : Nat}:
  Equal.trans(Nat,Nat.sub(Nat.sub(1075n,e),32n),Nat.sub(1075n,Nat.add(e,32n)),Nat.sub(1043n,e),
    N.sub_sub(1075n,e,32n),Equal.trans(Nat,Nat.sub(1075n,Nat.add(e,32n)),Nat.sub(1075n,Nat.add(32n,e)),Nat.sub(1043n,e),
      Equal.cong(Nat,Nat,k => Nat.sub(1075n,k),Nat.add(e,32n),Nat.add(32n,e),N.add_comm(e,32n)),
      Equal.sym(Nat,Nat.sub(Nat.sub(1075n,32n),e),Nat.sub(1075n,Nat.add(32n,e)),N.sub_sub(1075n,32n,e))))

def high_cut(+e: U32, +hi: U32, +lo: U32, +h: N.le(U32.to_nat(e),1043n)) ->
    {F.trunc.mask(True{},e,hi,lo) == M.cut(Nat.sub(1075n,U32.to_nat(e)),hi,lo) : F.F64}:
  +ne = U32.to_nat(e)
  +k = Nat.sub(1075n,ne)
  +ku = U32.to_nat(U32.sub(1043,e))
  +kh = Nat.sub(1043n,ne)
  +masked = U32.and(hi,U32.shln(4294967295,ku))
  %Equal.sym(Nat,Nat.sub(k,32n),kh,sub_cut(ne)) : {F.F64{masked,0} == F.F64{U32{W.clear_low(32n,_,W.word(hi))},U32{W.clear_low(32n,k,W.word(lo))}} : F.F64}
  %Equal.sym(U32,U32{W.clear_low(32n,k,W.word(lo))},0,word_clear_all(k,lo,N.sub_le_sub_left(ne,1043n,h,1075n))) :
    {F.F64{masked,0} == F.F64{U32{W.clear_low(32n,kh,W.word(hi))},_} : F.F64}
  %Equal.sym(Nat,ku,kh,L.u32_sub_nat(1043,e,h)) : {F.F64{U32.and(hi,U32.shln(4294967295,_)),0} == F.F64{U32{W.clear_low(32n,kh,W.word(hi))},0} : F.F64}
  Equal.cong(U32,F.F64,v => F.F64{v,0},U32.and(hi,U32.shln(4294967295,kh)),U32{W.clear_low(32n,kh,W.word(hi))},Mask.trunc_word(kh,hi))

def low_cut(+e: U32, +hi: U32, +lo: U32, lower: N.le(1043n,U32.to_nat(e)), upper: N.le(U32.to_nat(e),1075n)) ->
    {F.trunc.mask(False{},e,hi,lo) == M.cut(Nat.sub(1075n,U32.to_nat(e)),hi,lo) : F.F64}:
  +ne = U32.to_nat(e)
  +k = Nat.sub(1075n,ne)
  +ku = U32.to_nat(U32.sub(1075,e))
  +masked = U32.and(lo,U32.shln(4294967295,ku))
  %Equal.sym(Nat,Nat.sub(k,32n),0n,N.sub_eq_zero_of_le(k,32n,N.sub_le_sub_left(1043n,ne,lower,1075n))) :
    {F.F64{hi,masked} == F.F64{U32{W.clear_low(32n,_,W.word(hi))},U32{W.clear_low(32n,k,W.word(lo))}} : F.F64}
  %Equal.sym(U32,U32{W.clear_low(32n,0n,W.word(hi))},hi,clear_none(hi)) :
    {F.F64{hi,masked} == F.F64{_,U32{W.clear_low(32n,k,W.word(lo))}} : F.F64}
  %Equal.sym(Nat,ku,k,L.u32_sub_nat(1075,e,upper)) : {F.F64{hi,U32.and(lo,U32.shln(4294967295,_))} == F.F64{hi,U32{W.clear_low(32n,k,W.word(lo))}} : F.F64}
  Equal.cong(U32,F.F64,v => F.F64{hi,v},U32.and(lo,U32.shln(4294967295,k)),U32{W.clear_low(32n,k,W.word(lo))},Mask.trunc_word(k,lo))

def mask_case(high: Bool, +e: U32, +hi: U32, +lo: U32, h: {Nat.is_le(U32.to_nat(e),1043n) == high : Bool}, upper: N.le(U32.to_nat(e),1075n)) ->
    {F.trunc.mask(high,e,hi,lo) == M.cut(Nat.sub(1075n,U32.to_nat(e)),hi,lo) : F.F64}:
  match high:
    case True{}:
      high_cut(e,hi,lo,h)
    case False{}:
      low_cut(e,hi,lo,N.le_of_lt(1043n,U32.to_nat(e),N.lt_of_not_le(U32.to_nat(e),1043n,h)),upper)

def integral_case(integral: Bool, +e: U32, +hi: U32, +lo: U32, h: {Nat.is_le(1075n,U32.to_nat(e)) == integral : Bool}) ->
    {F.trunc.integral(integral,e,hi,lo) == M.cut(Nat.sub(1075n,U32.to_nat(e)),hi,lo) : F.F64}:
  match integral:
    case True{}:
      pieces_zero(hi,lo,Nat.sub(1075n,U32.to_nat(e)),N.sub_eq_zero_of_le(1075n,U32.to_nat(e),h))
    case False{}:
      %Equal.sym(Bool,U32.is_le(e,1043),Nat.is_le(U32.to_nat(e),1043n),L.u32_is_le_nat(e,1043)) :
        {F.trunc.mask(_,e,hi,lo) == M.cut(Nat.sub(1075n,U32.to_nat(e)),hi,lo) : F.F64}
      mask_case(Nat.is_le(U32.to_nat(e),1043n),e,hi,lo,{==},N.le_of_lt(U32.to_nat(e),1075n,N.lt_of_not_le(1075n,U32.to_nat(e),h)))

def small_case(small: Bool, +e: U32, +hi: U32, +lo: U32) ->
    {F.trunc.small(small,e,hi,lo) == M.choose(small,U32.to_nat(e),hi,lo) : F.F64}:
  match small:
    case True{}:
      zero_bits(hi)
    case False{}:
      %Equal.sym(Bool,U32.is_ge(e,1075),Nat.is_le(1075n,U32.to_nat(e)),L.u32_ge_le(e,1075)) :
        {F.trunc.integral(_,e,hi,lo) == M.cut(Nat.sub(1075n,U32.to_nat(e)),hi,lo) : F.F64}
      integral_case(Nat.is_le(1075n,U32.to_nat(e)),e,hi,lo,{==})

def exact(x: F.F64, nn: {F.F64.is_nan(x) == False{} : Bool}) -> {F.F64.trunc(x) == M.truncate(x) : F.F64}:
  match x:
    case F.F64{+hi,+lo}:
      +e = U32.and(U32.shrn(hi,20n),2047)
      %Equal.sym(Bool,F.F64.nan.bits(hi,lo),False{},nn) : {F.trunc.nan(_,hi,lo) == M.truncate(F.F64{hi,lo}) : F.F64}
      %Equal.sym(Bool,U32.is_lt(e,1023),Nat.is_lt(U32.to_nat(e),1023n),L.u32_is_lt_nat(e,1023)) :
        {F.trunc.small(_,e,hi,lo) == M.truncate(F.F64{hi,lo}) : F.F64}
      small_case(Nat.is_lt(U32.to_nat(e),1023n),e,hi,lo)
