import Base
import ./f64.bend as F
import ./decimal-pack-proof.bend as Pack
import ./decimal-nearest-proof.bend as Near
import ./decimal-retained-proof.bend as Round
import ./decimal-reader-align-proof.bend as Word
import ./round-increment-proof.bend as Inc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def model(+s: U32,+e: U32,+a: U32,+b: U32,+base: Nat,+hidden: Nat) -> F.F64:
  +sig = Near.rank(base,F.W2{a,b})
  Pack.finish(Bool.not(Nat.is_lt(Nat.sub(U32.to_nat(e),4096n),2047n)),Nat.is_eq(sig,0n),Nat.is_lt(sig,Nat.mul(hidden,base)),s,e,a,b)

type Fields is Data:
  Fields{exponent: U32,high: U32,low: U32}

def fields_at(keep: Bool,+e: U32,+a: U32,+b: U32) -> Fields:
  match keep:
    case True{}: Fields{e,a,b}
    case False{}: Fields{U32.add(e,1),1048576,0}

def fields(+keep: Bool,+e: U32,w: F.W2) -> Fields:
  match w:
    case F.W2{a,b}: fields_at(keep,e,a,b)

def emit(s: U32,f: Fields) -> F.F64:
  Fields{e,a,b} = f
  F.round.pack(s,e,a,b)

def decoded(s: U32,f: Fields,base: Nat,hidden: Nat) -> F.F64:
  Fields{e,a,b} = f
  model(s,e,a,b,base,hidden)

def model_carry(keep: Bool,s: U32,e: U32,w: F.W2,base: Nat,hidden: Nat) -> F.F64:
  decoded(s,fields(keep,e,w),base,hidden)

def ExpRange(+base: Nat,+e: U32) -> Type:
  N.le(4096n,U32.to_nat(e)) & N.lt(1n+U32.to_nat(e),base)

def increment_floor(+e: U32,+base: Nat,word: {L.pow2(32n) == base : Nat},lo: N.le(4096n,U32.to_nat(e)),
    fit: N.lt(1n+U32.to_nat(e),base)) -> N.le(4096n,U32.to_nat(U32.add(e,1))):
  +n = U32.to_nat(e)
  +nf = Word.add_width(e,1,n,1n,base,word,{==},{==},(%N.add_comm(1n,n) : N.lt(_,base); fit))
  %Equal.sym(Nat,U32.to_nat(U32.add(e,1)),Nat.add(n,1n),nf) : N.le(4096n,_)
  N.le_trans(4096n,n,Nat.add(n,1n),lo,N.le_add_right(n,1n))

def exact_model(+s: U32,+e: U32,+a: U32,+b: U32,+base: Nat,+hidden: Nat,word: {L.pow2(32n) == base : Nat},
    cut: {U32.to_nat(1048576) == hidden : Nat},pos: N.lt(0n,base),lo: N.le(4096n,U32.to_nat(e))) ->
    {F.round.pack(s,e,a,b) == model(s,e,a,b,base,hidden) : F.F64}:
  Pack.exact(s,e,a,b,base,hidden,4096n,2047n,Round.local_width(32n,base,word),cut,pos,{==},{==},lo)

def field_emit(keep: Bool,+s: U32,+e: U32,+a: U32,+b: U32) ->
    {Near.carry(s,e,a,b,keep) == emit(s,fields_at(keep,e,a,b)) : F.F64}:
  match keep:
    case True{}: {==}
    case False{}: {==}

def carry_emit(+keep: Bool,+s: U32,+e: U32,w: F.W2) -> {Near.carry_of(s,e,w,keep) == emit(s,fields(keep,e,w)) : F.F64}:
  match w:
    case F.W2{a,b}: field_emit(keep,s,e,a,b)

def field_exp(f: Fields) -> U32:
  Fields{e,a,b} = f
  e

def selected_floor(keep: Bool,+e: U32,+a: U32,+b: U32,+base: Nat,word: {L.pow2(32n) == base : Nat},range: ExpRange(base,e)) ->
    N.le(4096n,U32.to_nat(field_exp(fields_at(keep,e,a,b)))):
  match keep:
    case True{}:
      (lo,hi) = range
      lo
    case False{}:
      (lo,hi) = range
      increment_floor(e,base,word,lo,hi)

def carry_floor(+keep: Bool,+e: U32,w: F.W2,+base: Nat,word: {L.pow2(32n) == base : Nat},range: ExpRange(base,e)) ->
    N.le(4096n,U32.to_nat(field_exp(fields(keep,e,w)))):
  match w:
    case F.W2{a,b}: selected_floor(keep,e,a,b,base,word,range)

def decode_fields(+s: U32,f: Fields,+base: Nat,+hidden: Nat,word: {L.pow2(32n) == base : Nat},
    cut: {U32.to_nat(1048576) == hidden : Nat},pos: N.lt(0n,base),lo: N.le(4096n,U32.to_nat(field_exp(f)))) ->
    {emit(s,f) == decoded(s,f,base,hidden) : F.F64}:
  Fields{e,a,b} = f
  exact_model(s,e,a,b,base,hidden,word,cut,pos,lo)

def exact_carry(+keep: Bool,+s: U32,+e: U32,+w: F.W2,+base: Nat,+hidden: Nat,+word: {L.pow2(32n) == base : Nat},
    cut: {U32.to_nat(1048576) == hidden : Nat},pos: N.lt(0n,base),range: ExpRange(base,e)) ->
    {Near.carry_of(s,e,w,keep) == model_carry(keep,s,e,w,base,hidden) : F.F64}:
  +f = fields(keep,e,w)
  Equal.trans(F.F64,Near.carry_of(s,e,w,keep),emit(s,f),decoded(s,f,base,hidden),carry_emit(keep,s,e,w),
    decode_fields(s,f,base,hidden,word,cut,pos,carry_floor(keep,e,w,base,word,range)))

type Packed<-base: Nat,-limit: Nat,-hidden: Nat,-s: U32,-e: U32,-w: F.W4,-sticky: Bool> is Type:
  Packed{up: Bool,whole: F.W2,
    step: {F.round.go(s,e,w,sticky) == model_carry(Nat.is_lt(Inc.decode(base,whole),Nat.mul(limit,base)),s,e,whole,base,hidden) : F.F64}}

def from_round(+base: Nat,+limit: Nat,+hidden: Nat,+s: U32,+e: U32,+sticky: Bool,+a: U32,+b: U32,+c: U32,+d: U32,
    word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(1048576) == hidden : Nat},pos: N.lt(0n,base),range: ExpRange(base,e),
    result: Near.Replay<s,e,a,b,c,d,sticky,base,limit>) -> Packed<base,limit,hidden,s,e,F.W4{a,b,c,d},sticky>:
  Near.Replay{+up,decision,integer,bound,out} = result
  +whole = Near.bumped(up,F.W2{a,b})
  +keep = Nat.is_lt(Inc.decode(base,whole),Nat.mul(limit,base))
  Packed{up,whole,Equal.trans(F.F64,F.round.go(s,e,F.W4{a,b,c,d},sticky),Near.carry_of(s,e,whole,keep),
    model_carry(keep,s,e,whole,base,hidden),out,exact_carry(keep,s,e,whole,base,hidden,word,cut,pos,range))}

def pack_round(+base: Nat,+limit: Nat,+hidden: Nat,+s: U32,+e: U32,+sticky: Bool,w: F.W4,
    word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(1048576) == hidden : Nat},pos: N.lt(0n,base),range: ExpRange(base,e),
    result: Round.Rounded(s,e,sticky,base,limit,w)) -> Packed<base,limit,hidden,s,e,w,sticky>:
  match w:
    case F.W4{a,b,c,d}: from_round(base,limit,hidden,s,e,sticky,a,b,c,d,word,cut,pos,range,result)
