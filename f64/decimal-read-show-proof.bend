import Base
import ./f64.bend as F
import ./decimal-cache-table-proof.bend as Table
import ./decimal-cache-edge-proof.bend as Cache
import ./decimal-cache-lookup-proof.bend as Lookup
import ./powers.bend as P
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-read-show-dispatch-proof.bend as Dispatch
import ./decimal-read-show-finite-proof.bend as Finite
import ./decimal-read-show-radix-proof.bend as Radix
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Value(+base: Nat) -> Type:
  @+h: U32 -> @+l: U32 -> {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool} -> {Packed.zero(h,l) == False{} : Bool} -> Dispatch.ValueAt(base,h,l)

def Reader() -> Type:
  @+base: Nat -> @+cap: Nat -> @+bias: Nat -> Radix.Radix<base,cap,U32.to_nat(2147483648),bias> -> Value(base)

def lookup(+base: Nat,+cap: Nat,+D: Nat,+K: Nat,r: Cache.Radix<base,cap>,d: {Nat.pow(10n,350n) == D : Nat},k: {L.pow2(2048n) == K : Nat},
    pos: N.lt(0n,D),+i: U32,fit: N.le(U32.to_nat(i),700n)) -> Lookup.Verified(cap,D,K,U32.to_nat(i),P.get(i)):
  Table.verified(base,cap,D,K,i,r,d,k,pos,fit)

def words(+base: Nat,+cap: Nat,+bias: Nat,+D: Nat,+K: Nat,+A: Nat,+H: Nat,+Q: Nat,+h: U32,+l: U32,
    +radix: Radix.Radix<base,cap,U32.to_nat(2147483648),bias>,+scales: Finite.Scales<D,K,A,H,Q>,nn: {F.F64.is_nan(F.F64{h,l}) == False{} : Bool},reader: Value(base)) ->
    Dispatch.RoundTrip(F.F64{h,l}):
  Radix.Radix{_,_,cache,_,_} = radix
  Finite.Scales{den,key,_,_,_,_,d_pos,_,_} = scales
  Dispatch.native(h,l,nn,+fin => +nz => Finite.finite_at(base,cap,bias,D,K,A,H,Q,h,l,radix,scales,
    +i => fit => lookup(base,cap,D,K,cache,den,key,d_pos,i,fit),fin,nz,reader(h,l,fin,nz)))

def with_scales(+h: U32,+l: U32,nn: {F.F64.is_nan(F.F64{h,l}) == False{} : Bool},reader: Reader(),
    radix: Radix.Native,scales: Finite.DecimalScales) -> Dispatch.RoundTrip(F.F64{h,l}):
  Radix.Native{+base,+cap,+bias,+packed} = radix
  Finite.DecimalScales{D,K,A,H,Q,proof} = scales
  words(base,cap,bias,D,K,A,H,Q,h,l,packed,proof,nn,reader(base,cap,bias,packed))

def with_value(+x: F.F64,nn: {F.F64.is_nan(x) == False{} : Bool},reader: Reader()) -> Dispatch.RoundTrip(x):
  match x:
    case F.F64{+h,+l}: with_scales(h,l,nn,reader,Radix.native_basis(),Finite.decimal_scales())
