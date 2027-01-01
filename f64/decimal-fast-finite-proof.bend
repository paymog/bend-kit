import Base
import ./f64.bend as F
import ./powers.bend as P
import ./decimal-fast-certified-power-proof.bend as Power
import ./decimal-fast-index-entry-proof.bend as Index
import ./decimal-fast-width-proof.bend as Width
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-fast-table-entry-proof.bend as Adapter
import ./decimal-cache-lookup-proof.bend as Lookup
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-normalized-proof.bend as Print
import ./decimal-printer-mantissa-proof.bend as Mantissa
import ./decimal-printer-read-route-proof.bend as Read
import ./decimal-fix-proof.bend as Fix
import ./decimal-nearest-proof.bend as W
import ./decimal-order-proof.bend as Canon
import ./decimal-limb-proof.bend as Big
import ./round-significand-proof.bend as Sig
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Provider(+cap: Nat,+D: Nat,+K: Nat) -> Type:
  @+i: U32 -> N.le(U32.to_nat(i),700n) -> Lookup.Verified(cap,D,K,U32.to_nat(i),P.get(i))

def coefficient_at(+base: Nat,+cap: Nat,+h: U32,+l: U32,
    proof: {Big.value(base,Packed.coeff(h,l)) == W.rank(cap,F.W2{Fields.high(h),l}) : Nat} & Canon.canonical(Packed.coeff(h,l),base)) ->
    {W.rank(cap,F.W2{Fields.high(h),l}) == Big.value(base,Packed.coeff(h,l)) : Nat}:
  (eq,_) = proof
  Equal.sym(Nat,Big.value(base,Packed.coeff(h,l)),W.rank(cap,F.W2{Fields.high(h),l}),eq)

def coefficient(+base: Nat,+cap: Nat,+h: U32,+l: U32,radix: Fix.Radix<base,cap>) ->
    {W.rank(cap,F.W2{Fields.high(h),l}) == Big.value(base,Packed.coeff(h,l)) : Nat}:
  Fix.Radix{half,word,square,_,pos} = radix
  coefficient_at(base,cap,h,l,Mantissa.exact(Fields.high(h),l,base,cap,half,word,Equal.sym(Nat,cap,Nat.mul(base,base),square),pos))

def selected_at(+base: Nat,+cap: Nat,+hal: Nat,+bias: Nat,+sign: Bool,+h: U32,+l: U32,+D: Nat,+K: Nat,+A: Nat,+H: Nat,
    +setup: Power.Setup<base,cap,hal,bias>,pos: N.lt(0n,W.rank(cap,F.W2{Fields.high(h),l})),be_fit: N.le(U32.to_nat(Fields.biased(h)),2046n),
    d_pos: N.lt(0n,D),k_pos: N.lt(0n,K),den: {Nat.pow(10n,350n) == D : Nat},key: {L.pow2(2048n) == K : Nat},
    a_eq: {Nat.pow(10n,698n) == A : Nat},h_eq: {Nat.mul(H,D) == A : Nat},binary: N.le(L.pow2(1156n),H) & N.le(H,L.pow2(1157n)),
    half: {L.pow2(127n) == Nat.mul(Nat.mul(U32.to_nat(2147483648),cap),Product.block(cap)) : Nat},
    full: {L.pow2(128n) == Nat.mul(Product.block(cap),Product.block(cap)) : Nat},lookup: Provider(cap,D,K),
    +cert: Index.Selected<cap,Fields.biased(h),F.W2{Fields.high(h),l}>) ->
    Read.FastReader(base,sign,Packed.parity(l),Print.seed(base,Packed.coeff(h,l),Fields.biased(h),Packed.adjust(h,l)),F.Fast.show(Fields.exponent(h),Sig.fraction(h),l)):
  Power.Setup{word,_,_,_,radix,_,_,_,_,_,_,_,_,_} = setup
  Index.Selected{_,_,_,_,_,_,_,_,imax} = cert
  +f : F.W2 = F.W2{Fields.high(h),l}
  +be = Fields.biased(h)
  +i = Index.index(be,f)
  +p = P.get(i)
  +range = N.le_trans(U32.to_nat(i),698n,700n,imax,{==})
  Power.window(base,cap,hal,bias,sign,Fields.near(h,l),Packed.parity(l),Packed.coeff(h,l),f,be,p,D,K,A,H,setup,coefficient(base,cap,h,l,radix),
    pos,be_fit,d_pos,k_pos,den,key,a_eq,h_eq,binary,cert,Adapter.certified(cap,D,K,U32.to_nat(i),p,word,half,full,lookup(i,range)))

def fields_at(+base: Nat,+cap: Nat,+hal: Nat,+bias: Nat,+sign: Bool,+h: U32,+l: U32,+D: Nat,+K: Nat,+A: Nat,+H: Nat,
    +setup: Power.Setup<base,cap,hal,bias>,d_pos: N.lt(0n,D),k_pos: N.lt(0n,K),den: {Nat.pow(10n,350n) == D : Nat},key: {L.pow2(2048n) == K : Nat},
    a_eq: {Nat.pow(10n,698n) == A : Nat},h_eq: {Nat.mul(H,D) == A : Nat},binary: N.le(L.pow2(1156n),H) & N.le(H,L.pow2(1157n)),
    half: {L.pow2(127n) == Nat.mul(Nat.mul(U32.to_nat(2147483648),cap),Product.block(cap)) : Nat},
    full: {L.pow2(128n) == Nat.mul(Product.block(cap),Product.block(cap)) : Nat},lookup: Provider(cap,D,K),
    fields: Fields.FieldProof<h,U32.is_lt(Fields.exponent(h),1)>,nz: {Packed.zero(h,l) == False{} : Bool}) ->
    Read.FastReader(base,sign,Packed.parity(l),Print.seed(base,Packed.coeff(h,l),Fields.biased(h),Packed.adjust(h,l)),F.Fast.show(Fields.exponent(h),Sig.fraction(h),l)):
  Power.Setup{+word,_,_,_,_,_,_,cap_pos,_,_,_,_,_,_} = setup
  Fields.FieldProof{hi_fit,+be_fit,mantissa} = fields
  +f : F.W2 = F.W2{Fields.high(h),l}
  +be = Fields.biased(h)
  +pos = Packed.positive(U32.is_lt(Fields.exponent(h),1),h,l,cap,cap_pos,{==},mantissa,nz)
  selected_at(base,cap,hal,bias,sign,h,l,D,K,A,H,setup,pos,be_fit,d_pos,k_pos,den,key,a_eq,h_eq,binary,half,full,lookup,
    Index.at(cap,be,f,word,be_fit,Width.route(U32.is_zero(Fields.high(h)),Fields.high(h),l,cap,word,hi_fit,pos,{==})))
