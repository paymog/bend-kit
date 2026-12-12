import Base
import ./f64.bend as F
import ./decimal-reader-align-proof.bend as Align
import ./decimal-reader-negative-scale-proof.bend as X
import ./decimal-reader-negative-ratio-proof.bend as Ratio
import ./decimal-reader-negative-fraction-proof.bend as Fraction
import ./decimal-reader-positive-scale-proof.bend as Decimal
import ./decimal-reader-window-proof.bend as Window
import ./decimal-limb-proof.bend as Big
import ./decimal-sub-proof.bend as Sub
import ./decimal-reader-fraction-proof.bend as Raw
import ./trunc-proof.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def shift_only(+base: Nat,+d: List<&2,U32>,+k: U32,pair:
    {Big.value(base,F.Big.shl(d,k)) == Nat.mul(Big.value(base,d),L.pow2(U32.to_nat(k))) : Nat} & Big.limbs(F.Big.shl(d,k),base)) ->
    {Big.value(base,F.Big.shl(d,k)) == Nat.mul(Big.value(base,d),L.pow2(U32.to_nat(k))) : Nat}:
  (x,unused) = pair
  x

def transport(+base: Nat,+x: U32,+a: List<&2,U32>,+b: List<&2,U32>,+C: Nat,+D: Nat,+new: Nat,+bias: Nat,+fuel: Nat,
    eq: {D == new : Nat},value: Fraction.ratio_at(base,x,a,b,C,new,bias,fuel)) -> Fraction.ratio_at(base,x,a,b,C,D,bias,fuel):
  %Equal.sym(Nat,D,new,eq) : Fraction.ratio_at(base,x,a,b,C,_,bias,fuel)
  value

def ratio_num(+base: Nat,+cap: Nat,+m: U32,+d: List<&2,U32>,+v: List<&2,U32>,+x: U32,+k: U32,+den: Nat,+fuel: Nat,+bias: Nat,
    +radix: {L.pow2(16n) == base : Nat},+word: {L.pow2(32n) == cap : Nat},+square: {cap == Nat.mul(base,base) : Nat},
    +pos: N.lt(0n,base),limbs: Big.limbs(d,base),
    exp: {Nat.add(Nat.add(U32.to_nat(x),U32.to_nat(k)),U32.to_nat(m)) == bias : Nat},
    de: {den == Nat.mul(Big.value(base,v),L.pow2(U32.to_nat(m))) : Nat}) ->
    Fraction.ratio_at(base,x,F.Big.shl(d,k),v,Big.value(base,d),den,bias,fuel):
  +C = Big.value(base,d)
  +P = Big.value(base,v)
  +u = F.Big.shl(d,k)
  +f = L.pow2(fuel)
  +n = U32.to_nat(m)
  shift = shift_only(base,d,k,Big.shl(d,k,base,cap,radix,word,square,pos,limbs))
  transport(base,x,u,v,C,den,Nat.mul(P,L.pow2(n)),bias,fuel,de,
    Ratio.from_left(C,P,f,U32.to_nat(x),U32.to_nat(k),n,bias,Big.value(base,u),shift,exp))

def ratio_den(+base: Nat,+cap: Nat,+m: U32,+d: List<&2,U32>,+v: List<&2,U32>,+x: U32,+k: U32,+den: Nat,+fuel: Nat,+bias: Nat,
    +radix: {L.pow2(16n) == base : Nat},+word: {L.pow2(32n) == cap : Nat},+square: {cap == Nat.mul(base,base) : Nat},
    +pos: N.lt(0n,base),limbs: Big.limbs(v,base),
    exp: {Nat.add(U32.to_nat(x),U32.to_nat(m)) == Nat.add(bias,U32.to_nat(k)) : Nat},
    de: {den == Nat.mul(Big.value(base,v),L.pow2(U32.to_nat(m))) : Nat}) ->
    Fraction.ratio_at(base,x,d,F.Big.shl(v,k),Big.value(base,d),den,bias,fuel):
  +C = Big.value(base,d)
  +P = Big.value(base,v)
  +u = F.Big.shl(v,k)
  +f = L.pow2(fuel)
  +n = U32.to_nat(m)
  shift = shift_only(base,v,k,Big.shl(v,k,base,cap,radix,word,square,pos,limbs))
  transport(base,x,d,u,C,den,Nat.mul(P,L.pow2(n)),bias,fuel,de,
    Ratio.from_right(C,P,f,U32.to_nat(x),U32.to_nat(k),n,bias,Big.value(base,u),shift,exp))

def decimal_den(+m: Nat,+den: Nat,e: {den == Nat.pow(5n,m) : Nat}) -> {Nat.pow(10n,m) == Nat.mul(den,L.pow2(m)) : Nat}:
  +p = Nat.pow(5n,m)
  +v = L.pow2(m)
  Equal.trans(Nat,Nat.pow(10n,m),Nat.mul(p,v),Nat.mul(den,v),Decimal.decimal_power(m),
    Equal.cong(Nat,Nat,t => Nat.mul(t,v),p,den,Equal.sym(Nat,den,p,e)))


def scale_num(+bd: U32,+bs: U32,+m: U32,p: X.Scale<True{},bd,bs,m>) ->
    {Nat.add(Nat.add(U32.to_nat(X.exponent(bd,bs,m)),U32.to_nat(Align.offset(True{},bd,bs))),U32.to_nat(m)) == 5235n : Nat}:
  X.Scale{exp} = p
  exp

def scale_den(+bd: U32,+bs: U32,+m: U32,p: X.Scale<False{},bd,bs,m>) ->
    {Nat.add(U32.to_nat(X.exponent(bd,bs,m)),U32.to_nat(m)) == Nat.add(5235n,U32.to_nat(Align.offset(False{},bd,bs))) : Nat}:
  X.Scale{exp} = p
  exp
def at(left: Bool,+base: Nat,+cap: Nat,+half: Nat,+sign: U32,+d: List<&2,U32>,+v: List<&2,U32>,+m: U32,+goal: F.F64,+n: Nat,+e: Nat,
    +cfg: Window.Radix<base,cap,half>,+bd: U32,+bs: U32,+guards: {U32.is_ge(U32.add(bs,66),bd) == left : Bool},
    ed: {U32.to_nat(bd) == 1n+n : Nat},es: {U32.to_nat(bs) == 1n+e : Nat},+gap: Align.Gap<left,bd,bs,n,e>,
    exp: {Nat.add(Nat.add(U32.to_nat(X.exponent(bd,bs,m)),U32.to_nat(m)),U32.to_nat(bs)) == Nat.add(5169n,U32.to_nat(bd)) : Nat},
    a: Window.Interval<base,d,n>,b: Window.Interval<base,v,e>,d_limbs: Big.limbs(d,base),v_limbs: Big.limbs(v,base),
    den: {Big.value(base,v) == Nat.pow(5n,U32.to_nat(m)) : Nat},
    round: Raw.Replay(cap,sign,Big.value(base,d),Nat.pow(10n,U32.to_nat(m)),5235n,goal)) ->
    {F.Rd.neg.go(U32.is_ge(U32.add(bs,66),bd),d,v,bd,bs,F.Rd.neg.parse(sign,X.exponent(bd,bs,m),68n,67)) == goal : F.F64}:
  match left cfg:
    case True{} Window.Radix{+sub,+square,hword}:
      Sub.Radix{radix,concrete,word,fit,pos} = sub
      +C = Big.value(base,d)
      +D = Nat.pow(10n,U32.to_nat(m))
      +x = X.exponent(bd,bs,m)
      Fraction.replay(base,cap,sign,x,bd,bs,d,v,C,D,goal,5235n,
        Window.prepared(True{},base,cap,half,d,v,bd,bs,n,e,cfg,guards,gap,a,b),
        p => ratio_num(base,cap,m,d,v,x,Align.offset(True{},bd,bs),D,68n,5235n,radix,word,square,pos,d_limbs,
          scale_num(bd,bs,m,X.from_gap(True{},bd,bs,m,n,e,ed,es,gap,exp)),decimal_den(U32.to_nat(m),Big.value(base,v),den)),
        p => Empty.absurd(Fraction.ratio_at(base,x,d,F.Big.shl(v,Align.offset(False{},bd,bs)),C,D,5235n,68n),
          T.false_true(Equal.trans(Bool,False{},U32.is_ge(U32.add(bs,66),bd),True{},Equal.sym(Bool,U32.is_ge(U32.add(bs,66),bd),False{},p),guards))),round)
    case False{} Window.Radix{+sub,+square,hword}:
      Sub.Radix{radix,concrete,word,fit,pos} = sub
      +C = Big.value(base,d)
      +D = Nat.pow(10n,U32.to_nat(m))
      +x = X.exponent(bd,bs,m)
      Fraction.replay(base,cap,sign,x,bd,bs,d,v,C,D,goal,5235n,
        Window.prepared(False{},base,cap,half,d,v,bd,bs,n,e,cfg,guards,gap,a,b),
        p => Empty.absurd(Fraction.ratio_at(base,x,F.Big.shl(d,Align.offset(True{},bd,bs)),v,C,D,5235n,68n),
          T.false_true(Equal.trans(Bool,False{},U32.is_ge(U32.add(bs,66),bd),True{},Equal.sym(Bool,U32.is_ge(U32.add(bs,66),bd),False{},guards),p))),
        p => ratio_den(base,cap,m,d,v,x,Align.offset(False{},bd,bs),D,68n,5235n,radix,word,square,pos,v_limbs,
          scale_den(bd,bs,m,X.from_gap(False{},bd,bs,m,n,e,ed,es,gap,exp)),decimal_den(U32.to_nat(m),Big.value(base,v),den)),round)
