import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as Near
import ./round-increment-proof.bend as Inc
import ./round-normal-proof.bend as Pack
import ./decimal-reader-left-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def keep(+base: Nat,+limit: Nat,+s: U32,+e: U32,+a: U32,+b: U32,+c: U32,word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(c) == limit : Nat},
    test: {U32.is_lt(a,c) == True{} : Bool}) ->
    {Near.carry_of(s,e,F.W2{a,b},Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(limit,base))) == F.round.pack(s,e,a,b) : F.F64}:
  +lt = Near.rank_cut(a,b,c,limit,base,word,cut)
  +small = Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(limit,base))
  +ready = Equal.trans(Bool,small,U32.is_lt(a,c),True{},Equal.sym(Bool,U32.is_lt(a,c),small,lt),test)
  %Equal.sym(Bool,small,True{},ready) : {Near.carry_of(s,e,F.W2{a,b},_) == F.round.pack(s,e,a,b) : F.F64}
  {==}

def normal(+base: Nat,+lim: Nat,+s: U32,+e: U32,+a: U32,+b: U32,word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(2097152) == lim : Nat},
    top: {U32.is_lt(a,2097152) == True{} : Bool},nonzero: {U32.is_zero(a) == False{} : Bool},
    hidden: {U32.is_lt(a,1048576) == False{} : Bool},finite: {U32.is_ge(U32.sub(e,4096),2047) == False{} : Bool}) ->
    {Near.carry_of(s,e,F.W2{a,b},Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(lim,base))) == F.F64.pack(s,U32.sub(e,4096),a,b) : F.F64}:
  Equal.trans(F.F64,Near.carry_of(s,e,F.W2{a,b},Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(lim,base))),F.round.pack(s,e,a,b),
    F.F64.pack(s,U32.sub(e,4096),a,b),keep(base,lim,s,e,a,b,2097152,word,cut,top),Pack.packed(s,e,a,b,nonzero,hidden,finite))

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
      {==}

def subnormal(+base: Nat,+lim: Nat,+s: U32,+a: U32,+b: U32,word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(2097152) == lim : Nat},
    top: {U32.is_lt(a,2097152) == True{} : Bool},low: {U32.is_lt(a,1048576) == True{} : Bool}) ->
    {Near.carry_of(s,4097,F.W2{a,b},Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(lim,base))) == F.F64.pack(s,0,a,b) : F.F64}:
  Equal.trans(F.F64,Near.carry_of(s,4097,F.W2{a,b},Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(lim,base))),F.round.pack(s,4097,a,b),
    F.F64.pack(s,0,a,b),keep(base,lim,s,4097,a,b,2097152,word,cut,top),sub_pack(U32.is_zero(a),U32.is_zero(b),s,a,b,{==},{==},low))

def carry_at(+base: Nat,+lim: Nat,+s: U32,+e: U32,+a: U32,+b: U32,+c: U32,word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(c) == lim : Nat},
    ge: {U32.is_lt(a,c) == False{} : Bool},finite: {U32.is_ge(U32.sub(U32.add(e,1),4096),2047) == False{} : Bool}) ->
    {Near.carry_of(s,e,F.W2{a,b},Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(lim,base))) ==
      F.F64.pack(s,U32.sub(U32.add(e,1),4096),1048576,0) : F.F64}:
  %Near.rank_cut(a,b,c,lim,base,word,cut) :
    {Near.carry_of(s,e,F.W2{a,b},_) == F.F64.pack(s,U32.sub(U32.add(e,1),4096),1048576,0) : F.F64}
  %Equal.sym(Bool,U32.is_lt(a,c),False{},ge) :
    {Near.carry_of(s,e,F.W2{a,b},_) == F.F64.pack(s,U32.sub(U32.add(e,1),4096),1048576,0) : F.F64}
  Pack.packed(s,U32.add(e,1),1048576,0,{==},{==},finite)
