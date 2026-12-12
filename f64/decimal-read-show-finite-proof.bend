import Base
import ./f64.bend as F
import ./decimal-read-show-dispatch-proof.bend as Dispatch
import ./decimal-read-show-radix-proof.bend as Radix
import ./decimal-printer-read-route-proof.bend as Route
import ./decimal-fast-certified-power-proof.bend as Power
import ./decimal-fast-finite-proof.bend as Fast
import ./decimal-fast-shift-bound-proof.bend as Bounds
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-normalized-proof.bend as Print
import ./decimal-render-fallback-proof.bend as Render
import ./decimal-render-balance-proof.bend as Balance
import ./decimal-positive-cut-proof.bend as Pos
import ./decimal-fix-proof.bend as Fix
import ./round-significand-proof.bend as Sig
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Scales<-D: Nat,-K: Nat,-A: Nat,-H: Nat,-Q: Nat> is Data:
  Scales{den: {Nat.pow(10n,350n) == D : Nat},key: {L.pow2(2048n) == K : Nat},a: {Nat.pow(10n,698n) == A : Nat},h: {Nat.pow(10n,348n) == H : Nat},
    h_mul: {Nat.mul(H,D) == A : Nat},q: {Nat.pow(10n,16n) == Q : Nat},d_pos: N.lt(0n,D),k_pos: N.lt(0n,K),q_pos: N.lt(0n,Q)}

def h_product(+D: Nat,+A: Nat,+H: Nat,+di: Nat,+hi: Nat,+ai: Nat,
    de: {Nat.pow(10n,di) == D : Nat},he: {Nat.pow(10n,hi) == H : Nat},ae: {Nat.pow(10n,ai) == A : Nat},sum: {Nat.add(hi,di) == ai : Nat}) ->
    {Nat.mul(H,D) == A : Nat}:
  %de : {Nat.mul(H,_) == A : Nat}
  %he : {Nat.mul(_,Nat.pow(10n,di)) == A : Nat}
  %ae : {Nat.mul(Nat.pow(10n,hi),Nat.pow(10n,di)) == _ : Nat}
  Equal.trans(Nat,Nat.mul(Nat.pow(10n,hi),Nat.pow(10n,di)),Nat.pow(10n,Nat.add(hi,di)),Nat.pow(10n,ai),
    Equal.sym(Nat,Nat.pow(10n,Nat.add(hi,di)),Nat.mul(Nat.pow(10n,hi),Nat.pow(10n,di)),Balance.power_add(hi,di)),
    Equal.cong(Nat,Nat,j => Nat.pow(10n,j),Nat.add(hi,di),ai,sum))

def dec_pos(+i: Nat,+x: Nat,e: {Nat.pow(10n,i) == x : Nat}) -> N.lt(0n,x):
  %e : N.lt(0n,_)
  Pos.power_pos(i,10n,{==})

def bin_pos(+i: Nat,+x: Nat,e: {L.pow2(i) == x : Nat}) -> N.lt(0n,x):
  %e : N.lt(0n,_)
  Field.pow2_pos(i)

def scale_at(+D: Nat,+K: Nat,+A: Nat,+H: Nat,+Q: Nat,+den: {Nat.pow(10n,350n) == D : Nat},+key: {L.pow2(2048n) == K : Nat},
    +a: {Nat.pow(10n,698n) == A : Nat},+h: {Nat.pow(10n,348n) == H : Nat},+q: {Nat.pow(10n,16n) == Q : Nat}) -> Scales<D,K,A,H,Q>:
  Scales{den,key,a,h,h_product(D,A,H,350n,348n,698n,den,h,a,{==}),q,dec_pos(350n,D,den),bin_pos(2048n,K,key),dec_pos(16n,Q,q)}

def scale_native() -> Scales<Nat.pow(10n,350n),L.pow2(2048n),Nat.pow(10n,698n),Nat.pow(10n,348n),Nat.pow(10n,16n)>:
  scale_at(Nat.pow(10n,350n),L.pow2(2048n),Nat.pow(10n,698n),Nat.pow(10n,348n),Nat.pow(10n,16n),{==},{==},{==},{==},{==})

type DecimalScales is Data:
  DecimalScales{D: Nat,K: Nat,A: Nat,H: Nat,Q: Nat,proof: Scales<D,K,A,H,Q>}

def decimal_scales() -> DecimalScales:
  DecimalScales{Nat.pow(10n,350n),L.pow2(2048n),Nat.pow(10n,698n),Nat.pow(10n,348n),Nat.pow(10n,16n),scale_native()}

def limit() -> N.lt(10n,Fix.power(5n)):
  N.lt_of_lt_of_le(10n,100n,Fix.power(5n),{==},Pos.power_mono(2n,5n,10n,{==},{==}))

def finite_at(+base: Nat,+cap: Nat,+bias: Nat,+D: Nat,+K: Nat,+A: Nat,+H: Nat,+Q: Nat,+h: U32,+l: U32,
    radix: Radix.Radix<base,cap,U32.to_nat(2147483648),bias>,scales: Scales<D,K,A,H,Q>,lookup: Fast.Provider(cap,D,K),
    +fin: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool},+nz: {Packed.zero(h,l) == False{} : Bool},value: Dispatch.ValueAt(base,h,l)) ->
    {F.F64.read(F.Sh.sign(Dispatch.neg(h),Dispatch.finite_text(h,l))) == Some{F.F64{h,l}} : Maybe<&2,F.F64>}:
  Radix.Radix{+setup,generator,_,half,full} = radix
  Power.Setup{+word,_,bias_eq,ascii,+fix,add,ten,_,_,_,_,_,_,_} = setup
  Scales{den,key,a,h_eq,h_mul,q,d_pos,k_pos,q_pos} = scales
  +sign = Dispatch.neg(h)
  +ex = Fields.exponent(h)
  +m = Sig.fraction(h)
  +even = Packed.parity(l)
  +v = Print.seed(base,Packed.coeff(h,l),Fields.biased(h),Packed.adjust(h,l))
  fallback = Render.packed(base,cap,bias,sign,h,l,word,bias_eq,ascii,fix,ten,
    Print.packed(base,cap,Q,h,l,fix,add,generator,limit(),q,q_pos,fin,nz))
  band : N.le(L.pow2(1156n),H) & N.le(H,L.pow2(1157n)) =
    Bounds.decimal_band(base,cap,1156n,1157n,348n,H,fix,h_eq,Bounds.power_lower(),Bounds.power_upper())
  fast = Fast.fields_at(base,cap,U32.to_nat(2147483648),bias,sign,h,l,D,K,A,H,setup,d_pos,k_pos,den,key,a,h_mul,
    band,half,full,lookup,Fields.exact(h,fin),nz)
  Dispatch.finite(base,h,l,Route.finite(base,sign,even,v,ex,m,l,fallback,fast),value)
