import Base
import ./f64.bend as F
import ./decimal-fallback-seed-proof.bend as Seed
import ./decimal-fallback-generator-proof.bend as Gen
import ./decimal-width-limit-proof.bend as Width
import ./decimal-fix-proof.bend as Fix
import ./decimal-limb-proof.bend as Big
import ./decimal-scale-proof.bend as Scale
import ./decimal-print-scale-proof.bend as S
import ./decimal-positive-cut-proof.bend as Pow
import ../bits/field-proof.bend as Field
import bend-mathlib@0.8.0.0/nat.bend as N

def center(+m: Nat,+p: Nat) -> {Nat.mul(m,Nat.double(p)) == Nat.mul(Nat.double(m),p) : Nat}:
  %Scale.by_two(p) : {Nat.mul(m,_) == Nat.mul(Nat.double(m),p) : Nat}
  %Scale.by_two(m) : {Nat.mul(m,Nat.mul(p,2n)) == Nat.mul(_,p) : Nat}
  Equal.trans(Nat,Nat.mul(m,Nat.mul(p,2n)),Nat.mul(Nat.mul(m,p),2n),Nat.mul(Nat.mul(m,2n),p),
    Equal.sym(Nat,Nat.mul(Nat.mul(m,p),2n),Nat.mul(m,Nat.mul(p,2n)),N.mul_assoc(m,p,2n)),Big.product_order(m,p,2n))

def next_margin(+m: Nat,+r: U32,+mp: U32,eq: {U32.to_nat(r) == 1n+U32.to_nat(mp) : Nat}) ->
    {Nat.mul(m,Seed.power(r)) == Nat.mul(Nat.double(m),Seed.power(mp)) : Nat}:
  +a = Seed.power(r)
  +b = Seed.power(mp)
  +same = Width.binary_index(r,1n+U32.to_nat(mp),eq)
  Equal.trans(Nat,Nat.mul(m,a),Nat.mul(m,Nat.double(b)),Nat.mul(Nat.double(m),b),
    Equal.cong(Nat,Nat,x => Nat.mul(m,x),a,Nat.double(b),same),center(m,b))

def Limit(near: Bool,+m: Nat,+mm: U32,+mp: U32,+half: Nat,+top: Nat) -> Data:
  match near:
    case False{}: +Sigma<N.lt(m,top), _ => {mm == mp : U32}>
    case True{}: {m == half : Nat}

def margin_case(near: Bool,+m: Nat,+mm: U32,+mp: U32,+half: Nat,+top: Nat,+q: Nat,
    power: {Nat.double(half) == top : Nat},cap: N.lt(top,q),limit: Limit(near,m,mm,mp,half,top)) ->
    Gen.Margin<Seed.power(mm),Seed.power(mp),m,q>:
  match near:
    case False{}:
      (fit,same) = limit
      Gen.Ordinary{Equal.cong(U32,Nat,x => Seed.power(x),mm,mp,same),N.lt_trans(m,top,q,fit,cap)}
    case True{}:
      +fit : N.lt(Nat.double(m),q) =
        (%Equal.sym(Nat,m,half,limit) : N.lt(Nat.double(_),q); %Equal.sym(Nat,Nat.double(half),top,power) : N.lt(_,q); cap)
      Gen.Asymmetric{Field.pow2_pos(U32.to_nat(mm)),fit}

def raw(+base: Nat,+f: List<&2,U32>,+r: U32,+s: U32,+mp: U32,+mm: U32,+near: Bool,+half: Nat,+top: Nat,+q: Nat,
    adjacent: {U32.to_nat(r) == 1n+U32.to_nat(mp) : Nat},power: {Nat.double(half) == top : Nat},
    cap: N.lt(top,q),limit: Limit(near,Big.value(base,f),mm,mp,half,top)) ->
    Gen.Shape<Big.value(base,f),q,Seed.at(base,f,r,s,mp,mm)>:
  +m = Big.value(base,f)
  Gen.Shape{Nat.mul(m,Seed.power(r)),Seed.power(s),Seed.power(mp),Seed.power(mm),{==},next_margin(m,r,mp,adjacent),Field.pow2_pos(U32.to_nat(mp)),
    margin_case(near,m,mm,mp,half,top,q,power,cap,limit)}

def scaled(+base: Nat,+f: List<&2,U32>,+r: U32,+s: U32,+mp: U32,+mm: U32,+near: Bool,+half: Nat,+top: Nat,+q: Nat,+dir: Bool,+n: Nat,
    adjacent: {U32.to_nat(r) == 1n+U32.to_nat(mp) : Nat},power: {Nat.double(half) == top : Nat},
    cap: N.lt(top,q),limit: Limit(near,Big.value(base,f),mm,mp,half,top),
    rank: {S.value(base,F.Sh.scale(dir,n,Seed.raw(f,r,s,mp,mm))) == S.ratio_scaled(dir,Fix.power(n),Seed.at(base,f,r,s,mp,mm)) : S.Ratio}) ->
    Gen.Shape<Big.value(base,f),q,S.value(base,F.Sh.scale(dir,n,Seed.raw(f,r,s,mp,mm)))>:
  +v = Seed.at(base,f,r,s,mp,mm)
  +m = Big.value(base,f)
  +u = S.value(base,F.Sh.scale(dir,n,Seed.raw(f,r,s,mp,mm)))
  +p = Fix.power(n)
  Gen.transport(m,q,u,S.ratio_scaled(dir,p,v),rank,
    Gen.scale(dir,m,q,v,p,Pow.power_pos(n,10n,{==}),raw(base,f,r,s,mp,mm,near,half,top,q,adjacent,power,cap,limit)))
