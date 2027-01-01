import Base
import ./f64.bend as F
import ./decimal-fallback-room-bridge-proof.bend as Room
import ./decimal-fallback-seed-proof.bend as Seed
import ./decimal-fallback-shape-proof.bend as Shape
import ./decimal-fallback-generator-proof.bend as Gen
import ./decimal-fallback-entry-proof.bend as Entry
import ./decimal-bits-proof.bend as Bits
import ./decimal-add-proof.bend as Add
import ./decimal-generator-proof.bend as Digits
import ./decimal-estimate-signed-proof.bend as Estimate
import ./decimal-fix-normal-proof.bend as End
import ./decimal-fix-proof.bend as Fix
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-print-pick-proof.bend as Pick
import ./decimal-print-scale-proof.bend as S
import ./decimal-printer-band-proof.bend as Index
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-printer-shifts-proof.bend as Shift
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def init(+f: List<&2,U32>,+be: U32,+t: U32) -> F.St:
  +k = Index.kword(be,F.Big.bits(f))
  F.Sh.scale(U32.is_ge(k,400),Offset.digits(k,400),Seed.raw(f,Shift.r(be,t),Shift.s(be,t),Shift.mp(be,t),Shift.before(be)))

def adjacent(+r: U32,+p: U32,+a: Nat,er: {U32.to_nat(r) == Nat.add(a,1n) : Nat},ep: {U32.to_nat(p) == a : Nat}) ->
    {U32.to_nat(r) == 1n+U32.to_nat(p) : Nat}:
  Equal.trans(Nat,U32.to_nat(r),Nat.add(a,1n),1n+U32.to_nat(p),er,
    Equal.trans(Nat,Nat.add(a,1n),1n+a,1n+U32.to_nat(p),N.add_comm(a,1n),
      Equal.cong(Nat,Nat,k => 1n+k,a,U32.to_nat(p),Equal.sym(Nat,U32.to_nat(p),a,ep))))

def model(+value: S.Ratio,+dir: Bool,+n: Nat,+r: Nat,+s: Nat,+mp: Nat,+mm: Nat,+dp: Nat,+dn: Nat,
    ep: {dp == Bool.pick(Nat,dir,n,0n) : Nat},en: {dn == Bool.pick(Nat,dir,0n,n) : Nat},
    rank: {value == S.ratio_scaled(dir,Fix.power(n),S.Ratio{r,s,mp,mm}) : S.Ratio}) -> {value == Room.scaled(r,s,mp,mm,dp,dn) : S.Ratio}:
  +p = Bool.pick(Nat,dir,n,0n)
  +q = Bool.pick(Nat,dir,0n,n)
  %Equal.sym(Nat,dp,p,ep) : {value == Room.scaled(r,s,mp,mm,_,dn) : S.Ratio}
  %Equal.sym(Nat,dn,q,en) : {value == Room.scaled(r,s,mp,mm,p,_) : S.Ratio}
  Equal.trans(S.Ratio,value,S.ratio_scaled(dir,Fix.power(n),S.Ratio{r,s,mp,mm}),Room.scaled(r,s,mp,mm,p,q),rank,Room.scale(dir,n,r,s,mp,mm))

def Ready(+base: Nat,+m: Nat,+q: Nat,st: F.St) -> Type:
  Pick.Canonical(base,st) & Gen.Shape<m,q,S.value(base,st)> & End.UpRoom(4n,S.value(base,st)) & End.LowerRoom(4n,S.value(base,st))

def ready(+f: List<&2,U32>,+be: U32,+t: U32,+near: Bool,+floor: Nat,+base: Nat,+half: Nat,+top: Nat,+q: Nat,
    doubled: {Nat.double(half) == top : Nat},wide: N.lt(top,q),limit: Shape.Limit(near,Big.value(base,f),Shift.before(be),Shift.mp(be,t),half,top),
    low: N.le(L.pow2(floor),Big.value(base,f)),high: N.lt(Big.value(base,f),L.pow2(1n+floor)),shifts: Shift.Shifts<be,t>,
    placement: Offset.Offset<Index.kword(be,F.Big.bits(f)),400,U32.is_ge(Index.kword(be,F.Big.bits(f)),400)>,
    band: Estimate.Room<Nat.add(Offset.plus(be,1075),1n+floor),Offset.minus(be,1075),Offset.plus(Index.kword(be,F.Big.bits(f)),400),Offset.minus(Index.kword(be,F.Big.bits(f)),400)>,
    seed: Seed.Scaled(U32.is_ge(Index.kword(be,F.Big.bits(f)),400),Offset.digits(Index.kword(be,F.Big.bits(f)),400),base,
      Seed.raw(f,Shift.r(be,t),Shift.s(be,t),Shift.mp(be,t),Shift.before(be)),Seed.at(base,f,Shift.r(be,t),Shift.s(be,t),Shift.mp(be,t),Shift.before(be)))) ->
    Ready(base,Big.value(base,f),q,init(f,be,t)):
  Shift.Shifts{+er,es,+eu} = shifts
  Offset.Offset{_,ep,en} = placement
  (+rank,canonical) = seed
  +st = init(f,be,t)
  +k = Index.kword(be,F.Big.bits(f))
  +m = Big.value(base,f)
  +dir = U32.is_ge(k,400)
  +digits = Offset.digits(k,400)
  +rp = Shift.r(be,t)
  +sp = Shift.s(be,t)
  +pu = Shift.mp(be,t)
  +pl = Shift.before(be)
  +a = Offset.plus(be,1075)
  +b = Offset.minus(be,1075)
  +t0 = U32.to_nat(t)
  +dp = Offset.plus(k,400)
  +dn = Offset.minus(k,400)
  +v = S.value(base,st)
  +eq = model(v,dir,digits,Nat.mul(m,Seed.power(rp)),Seed.power(sp),Seed.power(pu),Seed.power(pl),dp,dn,ep,en,rank)
  +rank_eq : {v == Room.scaled(Nat.mul(m,Seed.power(rp)),Seed.power(sp),L.pow2(Nat.add(a,t0)),Seed.power(pl),dp,dn) : S.Ratio} =
    (%Equal.cong(Nat,Nat,L.pow2,U32.to_nat(pu),Nat.add(a,t0),eu) : {v == Room.scaled(Nat.mul(m,Seed.power(rp)),Seed.power(sp),_,Seed.power(pl),dp,dn) : S.Ratio}; eq)
  (canonical,Shape.scaled(base,f,rp,sp,pu,pl,near,half,top,q,dir,digits,adjacent(rp,pu,Nat.add(a,t0),er,eu),doubled,wide,limit,rank),
    Room.exact(v,m,floor,a,b,t0,U32.to_nat(rp),U32.to_nat(sp),Seed.power(pl),dp,dn,rank_eq,er,es,low,high,band))

def start(+f: List<&2,U32>,+be: U32,+t: U32,+near: Bool,+base: Nat,+cap: Nat,+half: Nat,+top: Nat,+q: Nat,
    +radix: Fix.Radix<base,cap>,+word: {L.pow2(32n) == cap : Nat},
    doubled: {Nat.double(half) == top : Nat},wide: N.lt(top,q),limit: Shape.Limit(near,Big.value(base,f),Shift.before(be),Shift.mp(be,t),half,top),
    +be_fit: N.le(U32.to_nat(be),2046n),t_fit: N.le(U32.to_nat(t),1n),width_fit: N.le(U32.to_nat(F.Big.bits(f)),53n),
    bits: Bits.Bits<base,f>,valid: Canon.canonical(f,base)) ->
    Ready(base,Big.value(base,f),q,init(f,be,t)):
  Bits.Bits{+floor,+width,lo,hi} = bits
  +k = Index.kword(be,F.Big.bits(f))
  +dir = U32.is_ge(k,400)
  +nd = Offset.digits(k,400)
  +r = Shift.r(be,t)
  +s = Shift.s(be,t)
  +p = Shift.mp(be,t)
  +m = Shift.before(be)
  +n = F.Big.bits(f)
  +bf : N.le(1n+floor,53n) = (%width : N.le(_,53n); width_fit)
  ready(f,be,t,near,floor,base,half,top,q,doubled,wide,limit,lo,hi,Shift.exact(be,t,cap,word,be_fit,t_fit),Offset.exact(k,400),
    Index.exact(be,n,floor,base,cap,radix,word,be_fit,bf,width),Seed.scaled(dir,nd,base,cap,f,r,s,p,m,radix,Seed.seed(base,cap,f,r,s,p,m,radix,valid)))

def finished(+f: List<&2,U32>,+be: U32,+t: U32,+even: Bool) -> F.St & U32:
  F.Sh.fix(even,init(f,be,t),Index.kword(be,F.Big.bits(f)))

def generated(+f: List<&2,U32>,+be: U32,+t: U32,+even: Bool,+base: Nat,+cap: Nat,+fuel: Nat,+q: Nat,
    norm: Fix.Radix<base,cap>,add: Add.Radix<base,cap>,radix: Digits.Radix<base,cap>,base_pos: N.lt(0n,base),wide: N.lt(10n,Fix.power(5n)),
    pow: {Nat.pow(10n,fuel) == q : Nat},pos: N.lt(0n,q),started: Ready(base,Big.value(base,f),q,init(f,be,t))) ->
    Digits.ProofAt(fuel,base,even,Fix.state(finished(f,be,t,even))):
  (canonical,shape,hi,lo) = started
  Entry.fixed_digits(fuel,4n,base,cap,even,Big.value(base,f),q,init(f,be,t),Index.kword(be,F.Big.bits(f)),norm,add,radix,base_pos,
    {==},wide,hi,lo,pow,pos,shape,canonical)

def actual_render(+f: List<&2,U32>,+be: U32,+t: U32,+even: Bool) ->
    {F.Sh.finite.go(f,be,t,even) == F.Sh.fin(even,finished(f,be,t,even)) : String}:
  {==}
