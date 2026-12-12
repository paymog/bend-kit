import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as Near
import ./decimal-pack-proof.bend as Packed
import ./decimal-reader-align-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def out_exp(keep: Bool,+e: U32) -> U32:
  match keep:
    case True{}: e
    case False{}: U32.add(e,1)

def out_whole(keep: Bool,+w: F.W2) -> F.W2:
  match keep:
    case True{}: w
    case False{}: F.W2{1048576,0}

def carry(keep: Bool,+s: U32,+e: U32,w: F.W2) -> F.F64:
  match w:
    case F.W2{a,b}: F.round.pack(s,out_exp(keep,e),a,b)

def carried(keep: Bool,+s: U32,+e: U32,+a: U32,+b: U32) ->
    {Near.carry_of(s,e,F.W2{a,b},keep) == carry(keep,s,e,out_whole(keep,F.W2{a,b})) : F.F64}:
  match keep:
    case True{}: {==}
    case False{}: {==}

def bump_rank(+base: Nat,+e: U32,word: {L.pow2(32n) == base : Nat},room: N.lt(1n+U32.to_nat(e),base)) ->
    {U32.to_nat(U32.add(e,1)) == 1n+U32.to_nat(e) : Nat}:
  +x = U32.to_nat(e)
  +start = Nat.add(x,1n)
  +fit : N.lt(start,base) = (%N.add_comm(1n,x) : N.lt(_,base); room)
  Equal.trans(Nat,U32.to_nat(U32.add(e,1)),start,1n+x,Word.add_width(e,1,x,1n,base,word,{==},{==},fit),N.add_comm(x,1n))

def encoding(+e: U32,+offset: U32,span: N.le(U32.to_nat(offset),U32.to_nat(e))) ->
    {Nat.add(U32.to_nat(offset),U32.to_nat(U32.sub(e,offset))) == U32.to_nat(e) : Nat}:
  L.u32_sub_prefix(e,offset,U32.to_nat(e),span,{==})

def finish_flags(+s: U32,+e: U32,+a: U32,+b: U32,+B: Bool,+Z: Bool,+T: Bool,+big: Bool,+zero: Bool,+sub: Bool,
    high: {B == big : Bool},z: {Z == zero : Bool},tiny: {T == sub : Bool}) ->
    {Packed.finish(B,Z,T,s,e,a,b) == Packed.finish(big,zero,sub,s,e,a,b) : F.F64}:
  %high : {Packed.finish(B,Z,T,s,e,a,b) == Packed.finish(_,zero,sub,s,e,a,b) : F.F64}
  %z : {Packed.finish(B,Z,T,s,e,a,b) == Packed.finish(B,_,sub,s,e,a,b) : F.F64}
  %tiny : {Packed.finish(B,Z,T,s,e,a,b) == Packed.finish(B,Z,_,s,e,a,b) : F.F64}
  {==}

def select(+s: U32,+e: U32,+a: U32,+b: U32,+big: Bool,+zero: Bool,+sub: Bool,
    high: {U32.is_ge(U32.sub(e,4096),2047) == big : Bool},
    z: {Bool.and(U32.is_zero(a),U32.is_zero(b)) == zero : Bool},tiny: {U32.is_lt(a,1048576) == sub : Bool}) ->
    {F.round.pack(s,e,a,b) == Packed.finish(big,zero,sub,s,e,a,b) : F.F64}:
  +ov = U32.is_ge(U32.sub(e,4096),2047)
  +Z = Bool.and(U32.is_zero(a),U32.is_zero(b))
  +T = U32.is_lt(a,1048576)
  Equal.trans(F.F64,F.round.pack(s,e,a,b),Packed.finish(ov,Z,T,s,e,a,b),Packed.finish(big,zero,sub,s,e,a,b),
    Packed.dispatch_inf(ov,s,e,a,b),finish_flags(s,e,a,b,ov,Z,T,big,zero,sub,high,z,tiny))
