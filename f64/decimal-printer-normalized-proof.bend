import Base
import ./f64.bend as F
import ./decimal-fallback-seed-proof.bend as Seed
import ./decimal-fix-proof.bend as Fix
import ./decimal-order-proof.bend as Canon
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-printer-band-proof.bend as Index
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-printer-shifts-proof.bend as Shift
import ./decimal-printer-start-proof.bend as Start
import ./decimal-render-midpoint-proof.bend as Mid
import bend-mathlib@0.8.0.0/nat.bend as N
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-generator-proof.bend as Gen
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-add-proof.bend as Add
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-mantissa-proof.bend as Mantissa
import ./decimal-limb-proof.bend as Big
import ./decimal-render-cursor-proof.bend as Cursor

def seed(+base: Nat,+f: List<&2,U32>,+be: U32,+t: U32) -> Sc.Ratio:
  Seed.at(base,f,Shift.r(be,t),Shift.s(be,t),Shift.mp(be,t),Shift.before(be))

def kword(+f: List<&2,U32>,+be: U32) -> U32: Index.kword(be,F.Big.bits(f))
def num_factor(+k: U32) -> Nat: Fix.power(Offset.minus(k,400))
def den_factor(+k: U32) -> Nat: Fix.power(Offset.plus(k,400))

def seed_rank(+v: Sc.Ratio,+r: Sc.Ratio,+k: U32,
    exact: {r == Sc.ratio_scaled(U32.is_ge(k,400),Fix.power(Offset.digits(k,400)),v) : Sc.Ratio},
    offset: Offset.Offset<k,400,U32.is_ge(k,400)>) -> {r == Mid.scaled(v,num_factor(k),den_factor(k)) : Sc.Ratio}:
  match v:
    case Sc.Ratio{+a,+b,+c,+d}:
      Offset.Offset{_,pos,neg} = offset
      Start.model(r,U32.is_ge(k,400),Offset.digits(k,400),a,b,c,d,Offset.plus(k,400),Offset.minus(k,400),pos,neg,exact)

def factors(+v: Sc.Ratio,+origin: Sc.Ratio,+normalized: Sc.Ratio,+p: Nat,+q: Nat,+u: Nat,+d: Nat,
    exact: {origin == Mid.scaled(v,p,q) : Sc.Ratio},
    moves: {normalized == Sc.ratio_scaled(False{},d,Sc.ratio_scaled(True{},u,origin)) : Sc.Ratio}) ->
    {normalized == Mid.scaled(v,Nat.mul(p,d),Nat.mul(q,u)) : Sc.Ratio}:
  +x = Mid.scaled(v,p,q)
  +a = Sc.ratio_scaled(True{},u,x)
  +b = Mid.scaled(v,p,Nat.mul(q,u))
  +f = Mid.scaled(v,Nat.mul(p,d),Nat.mul(q,u))
  +first = Equal.trans(Sc.Ratio,normalized,Sc.ratio_scaled(False{},d,Sc.ratio_scaled(True{},u,origin)),Sc.ratio_scaled(False{},d,a),moves,
    Equal.cong(Sc.Ratio,Sc.Ratio,v0 => Sc.ratio_scaled(False{},d,Sc.ratio_scaled(True{},u,v0)),origin,x,exact))
  Equal.trans(Sc.Ratio,normalized,Sc.ratio_scaled(False{},d,a),f,first,
    Equal.trans(Sc.Ratio,Sc.ratio_scaled(False{},d,a),Sc.ratio_scaled(False{},d,b),f,
      Equal.cong(Sc.Ratio,Sc.Ratio,v0 => Sc.ratio_scaled(False{},d,v0),a,b,Mid.next_scale(True{},u,v,p,q)),
      Mid.next_scale(False{},d,v,p,Nat.mul(q,u))))

type Normalize<-base: Nat,-f: List<&2,U32>,-be: U32,-t: U32,-even: Bool> is Type:
  Normalize{ups: Nat,downs: Nat,up_room: N.le(ups,4n),down_room: N.le(downs,4n),
    position: {Fix.cursor(Start.finished(f,be,t,even)) == Fix.moved_index(downs,False{},Fix.moved_index(ups,True{},kword(f,be))) : U32},
    ratio: {Fix.at(base,Start.finished(f,be,t,even)) == Mid.scaled(seed(base,f,be,t),
      Nat.mul(num_factor(kword(f,be)),Fix.power(downs)),Nat.mul(den_factor(kword(f,be)),Fix.power(ups))) : Sc.Ratio}}

def finished(+base: Nat,+f: List<&2,U32>,+be: U32,+t: U32,+even: Bool,
    initial: {Sc.value(base,Start.init(f,be,t)) == Mid.scaled(seed(base,f,be,t),num_factor(kword(f,be)),den_factor(kword(f,be))) : Sc.Ratio},
    proof: Fix.Fixed<base,Start.init(f,be,t),kword(f,be),Start.finished(f,be,t,even)>) -> Normalize<base,f,be,t,even>:
  Fix.Fixed{+u,+d,up,down,pos,ratio,_} = proof
  +k = kword(f,be)
  Normalize{u,d,up,down,pos,
    factors(seed(base,f,be,t),Sc.value(base,Start.init(f,be,t)),Fix.at(base,Start.finished(f,be,t,even)),
      num_factor(k),den_factor(k),Fix.power(u),Fix.power(d),initial,ratio)}

def start(+base: Nat,+cap: Nat,+f: List<&2,U32>,+be: U32,+t: U32,+even: Bool,+radix: Fix.Radix<base,cap>,
    output: Seed.Scaled(U32.is_ge(kword(f,be),400),Offset.digits(kword(f,be),400),base,
      Seed.raw(f,Shift.r(be,t),Shift.s(be,t),Shift.mp(be,t),Shift.before(be)),seed(base,f,be,t))) -> Normalize<base,f,be,t,even>:
  (eq,canonical) = output
  +k = kword(f,be)
  +st = Start.init(f,be,t)
  finished(base,f,be,t,even,seed_rank(seed(base,f,be,t),Sc.value(base,st),k,eq,Offset.exact(k,400)),
    Fix.fix(base,cap,even,st,k,radix,Seed.limbs(base,st,canonical)))

def exact(+base: Nat,+cap: Nat,+f: List<&2,U32>,+be: U32,+t: U32,+even: Bool,+radix: Fix.Radix<base,cap>,
    valid: Canon.canonical(f,base)) -> Normalize<base,f,be,t,even>:
  +k = kword(f,be)
  +r = Shift.r(be,t)
  +s = Shift.s(be,t)
  +mp = Shift.mp(be,t)
  +mm = Shift.before(be)
  start(base,cap,f,be,t,even,radix,Seed.scaled(U32.is_ge(k,400),Offset.digits(k,400),base,cap,f,r,s,mp,mm,radix,Seed.seed(base,cap,f,r,s,mp,mm,radix,valid)))

def split_grid(+even: Bool,v: Sc.Ratio,+ds: List<&2,U32>,proof: Gen.GridProof(even,v,ds)) ->
    Mid.digits_at(ds,even,v) & Replay.digits(ds):
  match v:
    case Sc.Ratio{r,s,mp,mm}: proof

def transport_grid(+even: Bool,+v: Sc.Ratio,+w: Sc.Ratio,+ds: List<&2,U32>,
    e: {v == w : Sc.Ratio},proof: Gen.GridProof(even,v,ds)) -> Gen.GridProof(even,w,ds):
  %e : Gen.GridProof(even,_,ds)
  proof

def measured_at(+even: Bool,+v: Sc.Ratio,+p: Nat,+q: Nat,+ds: List<&2,U32>,proof: Mid.digits_at(ds,even,Mid.scaled(v,p,q)) & Replay.digits(ds)) ->
    Mid.rational_at(even,v,Nat.mul(Gen.digits(ds),q),Nat.mul(p,Gen.grid(ds))) & Replay.digits(ds):
  (inside,valid) = proof
  (Mid.from_scaled(ds,even,v,p,q,inside),valid)

def measured(+even: Bool,+v: Sc.Ratio,+p: Nat,+q: Nat,+ds: List<&2,U32>,proof: Gen.GridProof(even,Mid.scaled(v,p,q),ds)) ->
    Mid.rational_at(even,v,Nat.mul(Gen.digits(ds),q),Nat.mul(p,Gen.grid(ds))) & Replay.digits(ds):
  measured_at(even,v,p,q,ds,split_grid(even,Mid.scaled(v,p,q),ds,proof))

def emitted(+fuel: Nat,+f: List<&2,U32>,+be: U32,+t: U32,+even: Bool) -> List<&2,U32>:
  F.Sh.gen(1n+fuel,even,F.Sh.digit(even,Fix.state(Start.finished(f,be,t,even))))

def numerator(+ds: List<&2,U32>,+k: U32,+u: Nat) -> Nat:
  Nat.mul(Gen.digits(ds),Nat.mul(den_factor(k),Fix.power(u)))

def denominator(+ds: List<&2,U32>,+k: U32,+d: Nat) -> Nat:
  Nat.mul(Nat.mul(num_factor(k),Fix.power(d)),Gen.grid(ds))

type Candidate<-base: Nat,-f: List<&2,U32>,-be: U32,-t: U32,-even: Bool,-fuel: Nat> is Type:
  Candidate{ups: Nat,downs: Nat,up_room: N.le(ups,4n),down_room: N.le(downs,4n),
    position: {Fix.cursor(Start.finished(f,be,t,even)) == Fix.moved_index(downs,False{},Fix.moved_index(ups,True{},kword(f,be))) : U32},
    inside: Mid.rational_at(even,seed(base,f,be,t),numerator(emitted(fuel,f,be,t,even),kword(f,be),ups),
      denominator(emitted(fuel,f,be,t,even),kword(f,be),downs)),
    decimal: Replay.digits(emitted(fuel,f,be,t,even))}

def candidate_at(+base: Nat,+f: List<&2,U32>,+be: U32,+t: U32,+even: Bool,+fuel: Nat,+u: Nat,+d: Nat,
    u_room: N.le(u,4n),d_room: N.le(d,4n),pos: {Fix.cursor(Start.finished(f,be,t,even)) == Fix.moved_index(d,False{},Fix.moved_index(u,True{},kword(f,be))) : U32},
    proof: Mid.rational_at(even,seed(base,f,be,t),numerator(emitted(fuel,f,be,t,even),kword(f,be),u),
      denominator(emitted(fuel,f,be,t,even),kword(f,be),d)) & Replay.digits(emitted(fuel,f,be,t,even))) -> Candidate<base,f,be,t,even,fuel>:
  (inside,decimal) = proof
  Candidate{u,d,u_room,d_room,pos,inside,decimal}

def candidate(+base: Nat,+f: List<&2,U32>,+be: U32,+t: U32,+even: Bool,+fuel: Nat,
    normalized: Normalize<base,f,be,t,even>,proof: Gen.ProofAt(fuel,base,even,Fix.state(Start.finished(f,be,t,even)))) ->
    Candidate<base,f,be,t,even,fuel>:
  Normalize{+u,+d,up,down,pos,ratio} = normalized
  +k = kword(f,be)
  +ds = emitted(fuel,f,be,t,even)
  +v = seed(base,f,be,t)
  +p = Nat.mul(num_factor(k),Fix.power(d))
  +q = Nat.mul(den_factor(k),Fix.power(u))
  candidate_at(base,f,be,t,even,fuel,u,d,up,down,pos,
    measured(even,v,p,q,ds,transport_grid(even,Fix.at(base,Start.finished(f,be,t,even)),Mid.scaled(v,p,q),ds,ratio,proof)))

type PackedPrint<-base: Nat,-w: U32,-lo: U32> is Type:
  PackedPrint{k_low: N.le(70n,U32.to_nat(kword(Packed.coeff(w,lo),Fields.biased(w)))),
    k_high: N.le(U32.to_nat(kword(Packed.coeff(w,lo),Fields.biased(w))),710n),
    candidate: Candidate<base,Packed.coeff(w,lo),Fields.biased(w),Packed.adjust(w,lo),Packed.parity(lo),16n>}

def print_range(+base: Nat,+w: U32,+lo: U32,
    range: N.le(70n,U32.to_nat(kword(Packed.coeff(w,lo),Fields.biased(w)))) & N.le(U32.to_nat(kword(Packed.coeff(w,lo),Fields.biased(w))),710n),
    cert: Candidate<base,Packed.coeff(w,lo),Fields.biased(w),Packed.adjust(w,lo),Packed.parity(lo),16n>) -> PackedPrint<base,w,lo>:
  (lo0,hi0) = range
  PackedPrint{lo0,hi0,cert}

def packed_at(+base: Nat,+cap: Nat,+q: Nat,+w: U32,+lo: U32,+norm: Fix.Radix<base,cap>,
    add: Add.Radix<base,cap>,generator: Gen.Radix<base,cap>,+base_pos: N.lt(0n,base),wide: N.lt(10n,Fix.power(5n)),
    power: {Nat.pow(10n,16n) == q : Nat},pos: N.lt(0n,q),
    prepared: Packed.Prepared<base,Packed.coeff(w,lo),Fields.biased(w),Packed.adjust(w,lo),q>,
    canonical: Canon.canonical(Packed.coeff(w,lo),base)) -> PackedPrint<base,w,lo>:
  Fix.Radix{_,word,_,_,_} = norm
  Packed.Prepared{b_fit,bit_fit,started} = prepared
  +f = Packed.coeff(w,lo)
  +be = Fields.biased(w)
  +t = Packed.adjust(w,lo)
  +even = Packed.parity(lo)
  print_range(base,w,lo,Cursor.initial(be,F.Big.bits(f),cap,word,b_fit,bit_fit),
    candidate(base,f,be,t,even,16n,exact(base,cap,f,be,t,even,norm,canonical),
      Start.generated(f,be,t,even,base,cap,16n,q,norm,add,generator,base_pos,wide,power,pos,started)))

def packed_basis(+base: Nat,+cap: Nat,+q: Nat,+w: U32,+lo: U32,+norm: Fix.Radix<base,cap>,
    add: Add.Radix<base,cap>,generator: Gen.Radix<base,cap>,base_pos: N.lt(0n,base),wide: N.lt(10n,Fix.power(5n)),
    +power: {Nat.pow(10n,16n) == q : Nat},pos: N.lt(0n,q),
    finite: {U32.is_eq(Fields.exponent(w),2047) == False{} : Bool},nz: {Packed.zero(w,lo) == False{} : Bool},
    mantissa: {Big.value(base,Packed.coeff(w,lo)) == Nat.add(Nat.mul(U32.to_nat(Fields.high(w)),cap),U32.to_nat(lo)) : Nat} & Canon.canonical(Packed.coeff(w,lo),base)) ->
    PackedPrint<base,w,lo>:
  (_,canonical) = mantissa
  packed_at(base,cap,q,w,lo,norm,add,generator,base_pos,wide,power,pos,Packed.from_words(w,lo,base,cap,q,norm,power,finite,nz),canonical)

def packed(+base: Nat,+cap: Nat,+q: Nat,+w: U32,+lo: U32,+norm: Fix.Radix<base,cap>,
    add: Add.Radix<base,cap>,generator: Gen.Radix<base,cap>,wide: N.lt(10n,Fix.power(5n)),
    power: {Nat.pow(10n,16n) == q : Nat},pos: N.lt(0n,q),finite: {U32.is_eq(Fields.exponent(w),2047) == False{} : Bool},
    nz: {Packed.zero(w,lo) == False{} : Bool}) -> PackedPrint<base,w,lo>:
  Fix.Radix{half,word,square,_,+base_pos} = norm
  packed_basis(base,cap,q,w,lo,norm,add,generator,base_pos,wide,power,pos,finite,nz,
    Mantissa.exact(Fields.high(w),lo,base,cap,half,word,Equal.sym(Nat,cap,Nat.mul(base,base),square),base_pos))
