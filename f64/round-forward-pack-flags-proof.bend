import Base
import ./f64.bend as F
import ./decimal-pack-proof.bend as Pack
import ./decimal-nearest-proof.bend as Near
import ./round-increment-proof.bend as Inc
import ./decimal-retained-proof.bend as Retained
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cut_rank(+m: Nat,+cap: Nat,le: N.le(m,cap),test: {Nat.is_lt(m,cap) == False{} : Bool}) -> {m == cap : Nat}:
  N.le_antisymm(m,cap,le,N.le_of_not_lt(m,cap,test))

def zero_flag(+base: Nat,+a: U32,+b: U32,+m: Nat,+zero: Bool,pos: N.lt(0n,base),
    rank: {Near.rank(base,F.W2{a,b}) == m : Nat},test: {Nat.is_eq(m,0n) == zero : Bool}) -> {Bool.and(U32.is_zero(a),U32.is_zero(b)) == zero : Bool}:
  +raw = Near.rank(base,F.W2{a,b})
  +z = Bool.and(U32.is_zero(a),U32.is_zero(b))
  Equal.trans(Bool,z,Nat.is_eq(raw,0n),zero,Pack.zero_rank(a,b,base,pos),
    Equal.trans(Bool,Nat.is_eq(raw,0n),Nat.is_eq(m,0n),zero,Equal.cong(Nat,Bool,j => Nat.is_eq(j,0n),raw,m,rank),test))

def less_flag(+base: Nat,+a: U32,+b: U32,+c: U32,+m: Nat,+cap: Nat,+limit: Nat,+lt: Bool,
    word: {L.pow2(32n) == base : Nat},cut: {U32.to_nat(c) == cap : Nat},limit_eq: {Nat.mul(cap,base) == limit : Nat},
    rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},test: {Nat.is_lt(m,limit) == lt : Bool}) -> {U32.is_lt(a,c) == lt : Bool}:
  +raw = Inc.decode(base,F.W2{a,b})
  +full = Nat.mul(cap,base)
  +v = Nat.is_lt(raw,full)
  +proof = Equal.trans(Bool,v,Nat.is_lt(m,full),Nat.is_lt(m,limit),Equal.cong(Nat,Bool,j => Nat.is_lt(j,full),raw,m,rank),
    Equal.cong(Nat,Bool,j => Nat.is_lt(m,j),full,limit,limit_eq))
  Equal.trans(Bool,U32.is_lt(a,c),v,lt,Near.rank_cut(a,b,c,cap,base,Retained.local_width(32n,base,word),cut),Equal.trans(Bool,v,Nat.is_lt(m,limit),lt,proof,test))

def over_flag(+e: U32,+cut: U32,+n: Nat,+max: Nat,+lt: Bool,rank: {U32.to_nat(e) == n : Nat},cut_eq: {U32.to_nat(cut) == max : Nat},
    test: {Nat.is_lt(n,max) == lt : Bool}) -> {U32.is_ge(e,cut) == Bool.not(lt) : Bool}:
  +a = U32.to_nat(e)
  +b = U32.to_nat(cut)
  +native = U32.is_lt(e,cut)
  +k = Nat.is_lt(a,b)
  +test_at = Equal.trans(Bool,k,Nat.is_lt(n,b),lt,Equal.cong(Nat,Bool,j => Nat.is_lt(j,b),a,n,rank),
    Equal.trans(Bool,Nat.is_lt(n,b),Nat.is_lt(n,max),lt,Equal.cong(Nat,Bool,j => Nat.is_lt(n,j),b,max,cut_eq),test))
  +lt_eq = Equal.trans(Bool,native,k,lt,L.u32_is_lt_nat(e,cut),test_at)
  Equal.trans(Bool,U32.is_ge(e,cut),Bool.not(native),Bool.not(lt),Near.ov_equiv(U32.cmp(e,cut)),
    Equal.cong(Bool,Bool,Bool.not,native,lt,lt_eq))
