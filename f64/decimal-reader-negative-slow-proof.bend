import Base
import ./f64.bend as F
import ./decimal-reader-negative-bounds-proof.bend as Bound
import ./decimal-reader-negative-entry-proof.bend as Entry
import ./decimal-reader-denominator-proof.bend as Den
import ./decimal-reader-window-proof.bend as Window
import ./decimal-reader-cache-bound-proof.bend as Cap
import ./decimal-reader-fraction-proof.bend as Raw
import ./decimal-div-proof.bend as Copy
import ./decimal-sub-proof.bend as Sub
import ./decimal-order-proof.bend as Canon
import ./decimal-limb-proof.bend as Big
import ./decimal-bits-proof.bend as Bits
import ./decimal-positive-cut-proof.bend as Pow
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def denominator_bound(+n: Nat,+m: Nat,+end: Nat,+value: Nat,
    radix: {L.pow2(4n) == 16n : Nat},fit: N.le(n,m),end_fit: N.lt(Nat.mul(m,4n),end),
    eq: {value == Nat.pow(5n,n) : Nat}) -> N.lt(value,L.pow2(end)):
  +p = L.pow2(Nat.mul(m,4n))
  +le = N.mul_le_mul_right(n,m,4n,fit)
  %Equal.sym(Nat,value,Nat.pow(5n,n),eq) : N.lt(_,L.pow2(end))
  N.lt_of_le_of_lt(Nat.pow(5n,n),p,L.pow2(end),Cap.radix_cap(n,Nat.mul(m,4n),5n,16n,4n,radix,{==},le),Field.pow2_lt(Nat.mul(m,4n),end,end_fit))

def checked(+base: Nat,+cap: Nat,+half: Nat,+s: U32,+m: U32,+d: List<&2,U32>,+goal: F.F64,+k: Nat,+u: Nat,+blocks: Nat,
    +cfg: Window.Radix<base,cap,half>,+block: {Nat.pow(base,blocks) == L.pow2(k) : Nat},+width: N.lt(Bits.total(blocks),cap),
    space: N.lt(Nat.add(5169n,k),cap),guard: N.lt(Nat.add(k,66n),cap),max: N.le(Nat.add(k,u),5169n),+extent: N.le(U32.to_nat(m),u),
    +dp: N.lt(0n,Big.value(base,d)),dmag: N.lt(Big.value(base,d),L.pow2(k)),+den_span: N.lt(Nat.mul(u,4n),k),
    can: Canon.canonical(d,base),den: Den.Denominator<base,m>,
    round: Raw.Replay(cap,s,Big.value(base,d),Nat.pow(10n,U32.to_nat(m)),5235n,goal)) -> {F.Rd.neg(s,d,m) == goal : F.F64}:
  Window.Radix{Sub.Radix{+bword,concrete,+word,unused,+rp},square,half_word} = cfg
  Den.Denominator{+eq,vcan} = den
  +n = U32.to_nat(m)
  +v = Den.limbs(m)
  +p = Nat.pow(5n,n)
  +q = Big.value(base,v)
  +vp : N.lt(0n,q) = (%Equal.sym(Nat,q,p,eq) : N.lt(0n,_); Pow.power_pos(n,5n,{==}))
  Entry.with_denominator(s,d,m,goal,
    Bound.prepared(base,cap,half,s,m,d,v,goal,k,u,cfg,word,space,guard,max,extent,
      Bound.with_canon(base,cap,d,k,blocks,word,bword,block,rp,dp,width,dmag,Copy.split(d,base,can)),
      Bound.with_canon(base,cap,v,k,blocks,word,bword,block,rp,vp,width,denominator_bound(n,u,k,q,{==},extent,den_span,eq),Copy.split(v,base,vcan)),eq,round))

def exact(+base: Nat,+cap: Nat,+half: Nat,+s: U32,+m: U32,+d: List<&2,U32>,+goal: F.F64,+k: Nat,+u: Nat,+blocks: Nat,
    +cfg: Window.Radix<base,cap,half>,block: {Nat.pow(base,blocks) == L.pow2(k) : Nat},width: N.lt(Bits.total(blocks),cap),
    space: N.lt(Nat.add(5169n,k),cap),guard: N.lt(Nat.add(k,66n),cap),max: N.le(Nat.add(k,u),5169n),extent: N.le(U32.to_nat(m),u),
    dp: N.lt(0n,Big.value(base,d)),dmag: N.lt(Big.value(base,d),L.pow2(k)),den_span: N.lt(Nat.mul(u,4n),k),five: N.le(5n,base),
    can: Canon.canonical(d,base),round: Raw.Replay(cap,s,Big.value(base,d),Nat.pow(10n,U32.to_nat(m)),5235n,goal)) -> {F.Rd.neg(s,d,m) == goal : F.F64}:
  Window.Radix{sub,square,half_word} = cfg
  checked(base,cap,half,s,m,d,goal,k,u,blocks,cfg,block,width,space,guard,max,extent,dp,dmag,den_span,can,Den.exact(base,cap,m,sub,square,five),round)
