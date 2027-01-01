import Base
import ./f64.bend as F
import ./decimal-fix-proof.bend as Fix
import ./decimal-fix-normal-proof.bend as Normal
import ./decimal-fallback-seed-proof.bend as Seed
import ./decimal-fallback-generator-proof.bend as Proof
import ./decimal-generator-proof.bend as Gen
import ./decimal-print-pick-proof.bend as Pick
import ./decimal-print-scale-proof.bend as S
import ./decimal-add-proof.bend as Add
import bend-mathlib@0.8.0.0/nat.bend as N

def digit_state(+f: Nat,+base: Nat,+cap: Nat,+even: Bool,+m: Nat,+q: Nat,+st: F.St,+k: U32,out: F.St & U32,
    +radix: Gen.Radix<base,cap>,pow: {Nat.pow(10n,f) == q : Nat},pos: N.lt(0n,q),
    fixed: Fix.Fixed<base,st,k,out>,band: Normal.Normal(base,even,out),initial: Proof.Shape<m,q,S.value(base,st)>) ->
    Gen.ProofAt(f,base,even,Fix.state(out)):
  match out:
    case Tuple{+done,+j}:
      Proof.generated(f,base,cap,even,m,q,(done,j),radix,pow,pos,band,Proof.fixed_shape(base,st,k,m,q,(done,j),fixed,initial))

def with_fit(+f: Nat,+g: Nat,+base: Nat,+cap: Nat,+even: Bool,+m: Nat,+q: Nat,+st: F.St,+k: U32,
    +norm: Fix.Radix<base,cap>,+add: Add.Radix<base,cap>,+radix: Gen.Radix<base,cap>,+positive: N.lt(0n,base),
    fuel: {g == 4n : Nat},+a_pos: N.lt(0n,Normal.upper(S.value(base,st))),+wide: N.lt(10n,Fix.power(1n+g)),
    hi: Normal.UpRoom(4n,S.value(base,st)),lo: Normal.LowerRoom(g,S.value(base,st)),
    pow: {Nat.pow(10n,f) == q : Nat},pos: N.lt(0n,q),initial: Proof.Shape<m,q,S.value(base,st)>,
    valid: Pick.Canonical(base,st) & Pick.Canonical(base,st)) -> Gen.ProofAt(f,base,even,Fix.state(F.Sh.fix(even,st,k))):
  (ca,cb) = valid
  digit_state(f,base,cap,even,m,q,st,k,F.Sh.fix(even,st,k),radix,pow,pos,
    Fix.fix(base,cap,even,st,k,norm,Seed.limbs(base,st,ca)),
    Normal.fix(g,base,cap,even,st,k,norm,add,positive,fuel,a_pos,wide,hi,lo,cb),initial)

def positive(+m: Nat,+q: Nat,+ratio: S.Ratio,proof: Proof.Shape<m,q,ratio>) -> N.lt(0n,Normal.upper(ratio)):
  Proof.Shape{+r,+s,+mp,+mm,rank,center,upper,margin} = proof
  +a = Nat.add(r,mp)
  %Equal.sym(S.Ratio,ratio,S.Ratio{r,s,mp,mm},rank) : N.lt(0n,Normal.upper(_))
  N.lt_of_lt_of_le(0n,mp,a,upper,N.le_add_left(mp,r))

def fixed_digits(+f: Nat,+g: Nat,+base: Nat,+cap: Nat,+even: Bool,+m: Nat,+q: Nat,+st: F.St,+k: U32,
    +norm: Fix.Radix<base,cap>,+add: Add.Radix<base,cap>,+radix: Gen.Radix<base,cap>,+base_pos: N.lt(0n,base),
    fuel: {g == 4n : Nat},wide: N.lt(10n,Fix.power(1n+g)),hi: Normal.UpRoom(4n,S.value(base,st)),lo: Normal.LowerRoom(g,S.value(base,st)),
    pow: {Nat.pow(10n,f) == q : Nat},pos: N.lt(0n,q),+initial: Proof.Shape<m,q,S.value(base,st)>,
    valid: Pick.Canonical(base,st)) -> Gen.ProofAt(f,base,even,Fix.state(F.Sh.fix(even,st,k))):
  with_fit(f,g,base,cap,even,m,q,st,k,norm,add,radix,base_pos,fuel,positive(m,q,S.value(base,st),initial),wide,hi,lo,
    pow,pos,initial,Normal.copy_state(base,st,valid))
