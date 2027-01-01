import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as Near
import ./round-increment-proof.bend as Inc
import ./round-normal-proof.bend as Pack
import ./decimal-reader-repack-proof.bend as Repack
import ./decimal-reader-left-proof.bend as Word
import ./trunc-proof.bend as T
import ./round-unit-add-proof.bend as U
import ./round-significand-proof.bend as Sig
import ../bits/field-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def keep_at(flag: Bool,+s: U32,+e: U32,+a: U32,+b: U32,test: {flag == True{} : Bool}) ->
    {Near.carry_of(s,e,F.W2{a,b},flag) == F.round.pack(s,e,a,b) : F.F64}:
  match flag:
    case True{}: {==}
    case False{}: Empty.absurd({Near.carry_of(s,e,F.W2{a,b},False{}) == F.round.pack(s,e,a,b) : F.F64},T.false_true(test))

def keep(+base: Nat,+lim: Nat,+s: U32,+e: U32,+a: U32,+b: U32,
    test: N.lt(Inc.decode(base,F.W2{a,b}),Nat.mul(lim,base))) ->
    {Near.carry_of(s,e,F.W2{a,b},Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(lim,base))) == F.round.pack(s,e,a,b) : F.F64}:
  keep_at(Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(lim,base)),s,e,a,b,test)

def normal(+base: Nat,+lim: Nat,+e: U32,+h: U32,+l: U32,
    top: N.lt(Inc.decode(base,F.W2{U.sig_word(h),l}),Nat.mul(lim,base)),nonzero: {U32.is_zero(U.sig_word(h)) == False{} : Bool},
    hidden: {U32.is_lt(U.sig_word(h),1048576) == False{} : Bool},finite: {U32.is_ge(U32.sub(e,4096),2047) == False{} : Bool},
    exponent: {U32.sub(e,4096) == U.exp_word(h) : U32}) ->
    {Near.carry_of(Repack.sign(h),e,F.W2{U.sig_word(h),l},Nat.is_lt(Inc.decode(base,F.W2{U.sig_word(h),l}),Nat.mul(lim,base))) == F.F64{h,l} : F.F64}:
  +s = Repack.sign(h)
  +a = U.sig_word(h)
  +b = U32.sub(e,4096)
  +f : F.F64 = F.F64{h,l}
  Equal.trans(F.F64,Near.carry_of(s,e,F.W2{a,l},Nat.is_lt(Inc.decode(base,F.W2{a,l}),Nat.mul(lim,base))),F.round.pack(s,e,a,l),f,
    keep(base,lim,s,e,a,l,top),
    Equal.trans(F.F64,F.round.pack(s,e,a,l),F.F64.pack(s,b,a,l),f,Pack.packed(s,e,a,l,nonzero,hidden,finite),
      (%Equal.sym(U32,b,U.exp_word(h),exponent) : {F.F64.pack(s,_,a,l) == f : F.F64}; Repack.normal(h,l))))

def or_zero(+w: U32) -> {U32.or(w,0) == w : U32}:
  Equal.trans(U32,U32.or(w,0),U32.or(0,w),w,W.u32_or_comm(w,0),W.u32_zero_or(w))

def zero_pack(+s: U32) -> {F.F64.zero.sign(s) == F.F64.pack(s,0,0,0) : F.F64}:
  +w = U32.shln(s,31n)
  +v = U32.or(w,0)
  +z = U32.or(v,0)
  Equal.cong(U32,F.F64,t => F.F64{t,0},w,z,
    Equal.sym(U32,z,w,Equal.trans(U32,z,v,w,or_zero(v),or_zero(w))))

def sub_pack(za: Bool,zb: Bool,+s: U32,+a: U32,+b: U32,pa: {U32.is_zero(a) == za : Bool},pb: {U32.is_zero(b) == zb : Bool},
    low: {U32.is_lt(a,1048576) == True{} : Bool}) -> {F.round.zero(za,zb,s,4097,a,b) == F.F64.pack(s,0,a,b) : F.F64}:
  match za zb:
    case False{} _:
      %Equal.sym(Bool,U32.is_lt(a,1048576),True{},low) : {F.round.sub(_,s,1,a,b) == F.F64.pack(s,0,a,b) : F.F64}
      {==}
    case True{} False{}:
      %Equal.sym(Bool,U32.is_lt(a,1048576),True{},low) : {F.round.sub(_,s,1,a,b) == F.F64.pack(s,0,a,b) : F.F64}
      {==}
    case True{} True{}:
      %Equal.sym(U32,a,0,Word.zero_word(a,pa)) : {F.F64.zero.sign(s) == F.F64.pack(s,0,_,b) : F.F64}
      %Equal.sym(U32,b,0,Word.zero_word(b,pb)) : {F.F64.zero.sign(s) == F.F64.pack(s,0,0,_) : F.F64}
      zero_pack(s)

def subnormal(+base: Nat,+lim: Nat,+h: U32,+l: U32,
    top: N.lt(Inc.decode(base,F.W2{Sig.fraction(h),l}),Nat.mul(lim,base)),low: {U32.is_lt(Sig.fraction(h),1048576) == True{} : Bool},
    zero_exp: {U.exp_word(h) == 0 : U32}) ->
    {Near.carry_of(Repack.sign(h),4097,F.W2{Sig.fraction(h),l},Nat.is_lt(Inc.decode(base,F.W2{Sig.fraction(h),l}),Nat.mul(lim,base))) == F.F64{h,l} : F.F64}:
  +s = Repack.sign(h)
  +a = Sig.fraction(h)
  +f : F.F64 = F.F64{h,l}
  Equal.trans(F.F64,Near.carry_of(s,4097,F.W2{a,l},Nat.is_lt(Inc.decode(base,F.W2{a,l}),Nat.mul(lim,base))),F.round.pack(s,4097,a,l),f,
    keep(base,lim,s,4097,a,l,top),Equal.trans(F.F64,F.round.pack(s,4097,a,l),F.F64.pack(s,0,a,l),f,
      sub_pack(U32.is_zero(a),U32.is_zero(l),s,a,l,{==},{==},low),Repack.low(h,l,zero_exp)))

def carry_at(flag: Bool,+s: U32,+e: U32,+a: U32,+b: U32,test: {flag == False{} : Bool}) ->
    {Near.carry_of(s,e,F.W2{a,b},flag) == F.round.pack(s,U32.add(e,1),1048576,0) : F.F64}:
  match flag:
    case False{}: {==}
    case True{}: Empty.absurd({Near.carry_of(s,e,F.W2{a,b},True{}) == F.round.pack(s,U32.add(e,1),1048576,0) : F.F64},
      T.false_true(Equal.sym(Bool,True{},False{},test)))

def carried(+base: Nat,+lim: Nat,+s: U32,+e: U32,+a: U32,+b: U32,
    test: {Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(lim,base)) == False{} : Bool},
    finite: {U32.is_ge(U32.sub(U32.add(e,1),4096),2047) == False{} : Bool}) ->
    {Near.carry_of(s,e,F.W2{a,b},Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(lim,base))) == F.F64.pack(s,U32.sub(U32.add(e,1),4096),1048576,0) : F.F64}:
  +x = U32.add(e,1)
  +flag = Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(lim,base))
  Equal.trans(F.F64,Near.carry_of(s,e,F.W2{a,b},flag),F.round.pack(s,x,1048576,0),F.F64.pack(s,U32.sub(x,4096),1048576,0),
    carry_at(flag,s,e,a,b,test),Pack.packed(s,x,1048576,0,{==},{==},finite))
