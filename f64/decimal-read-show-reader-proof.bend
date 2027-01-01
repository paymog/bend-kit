import Base
import ./f64.bend as F
import ./decimal-read-show-proof.bend as Show
import ./decimal-read-show-dispatch-proof.bend as Dispatch
import ./decimal-read-show-finite-proof.bend as Finite
import ./decimal-read-show-radix-proof.bend as Radix
import ./decimal-reader-config-proof.bend as Config
import ./decimal-fast-certified-power-proof.bend as Fast
import ./decimal-generator-proof.bend as Gen
import ./decimal-cache-edge-proof.bend as Cache
import ./decimal-sub-proof.bend as Sub
import ./decimal-reader-value-proof.bend as Value
import ./decimal-read-proof.bend as Read
import ./decimal-render-count-proof.bend as Count
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def configured(+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+bias: Nat,+T0: Nat,+K: Nat,+A: Nat,+H: Nat,+Q: Nat,
    +cfg: Config.ReaderConfig<base,cap,half,lim,bias>,scales: Finite.Scales<T0,K,A,H,Q>) -> Show.Value(base):
  Finite.Scales{den,key,a,h,prod,q,dp,kp,qp} = scales
  +hi => +lo => fin => nz => +acc => +eb => can => width => inside =>
    Value.exact(base,cap,half,lim,bias,hi,lo,Read.coefficient(acc),Count.nd(acc),eb,T0,K,cfg,den,key,dp,fin,nz,width,can,inside)

def at(+base: Nat,+cap: Nat,+bias: Nat,config: Radix.Radix<base,cap,U32.to_nat(2147483648),bias>,scales: Finite.DecimalScales) -> Show.Value(base):
  Radix.Radix{Fast.Setup{word,twice,be,ascii,fix,add,ten,cp,hp,span,wide,block,limfit,small},
    Gen.Radix{pword,digit,adder,sub,bp,ten0},Cache.Radix{rw,cw,square,rp},lower,upper} = config
  Finite.DecimalScales{T0,K,A,H,Q,proof} = scales
  configured(base,cap,U32.to_nat(2147483648),L.pow2(21n),bias,T0,K,A,H,Q,Config.native(base,cap,bias,rw,word,square,bp,cp,hp,ten,sub),proof)

def reader() -> Show.Reader():
  +base => +cap => +bias => config => at(base,cap,bias,config,Finite.decimal_scales())

def exact(+x: F.F64,nn: {F.F64.is_nan(x) == False{} : Bool}) -> Dispatch.RoundTrip(x):
  Show.with_value(x,nn,reader())
