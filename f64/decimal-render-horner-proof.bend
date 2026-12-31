import Base
import ./f64.bend as F
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-generator-proof.bend as Gen
import ./decimal-read-proof.bend as Read
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-scale-proof.bend as Scale
import ./decimal-fix-proof.bend as Fix
import bend-mathlib@0.8.0.0/nat.bend as N

def step(+a: Nat,+b: Nat,+p: Nat,+tail: Nat) ->
    {Nat.add(Nat.mul(Nat.add(Nat.mul(a,10n),b),p),tail) == Nat.add(Nat.mul(a,Nat.mul(10n,p)),Nat.add(Nat.mul(b,p),tail)) : Nat}:
  +m = Nat.mul(a,10n)
  +x = Nat.mul(m,p)
  +y = Nat.mul(b,p)
  %Equal.sym(Nat,Nat.mul(Nat.add(m,b),p),Nat.add(x,y),N.add_mul(m,b,p)) : {Nat.add(_,tail) == Nat.add(Nat.mul(a,Nat.mul(10n,p)),Nat.add(y,tail)) : Nat}
  %N.mul_assoc(a,10n,p) : {Nat.add(Nat.add(x,y),tail) == Nat.add(_,Nat.add(y,tail)) : Nat}
  N.add_assoc(x,y,tail)

def leaf(+a: Nat) -> {a == Nat.add(Nat.mul(a,1n),0n) : Nat}:
  +p = Nat.mul(a,1n)
  Equal.trans(Nat,a,p,Nat.add(p,0n),Equal.sym(Nat,p,a,N.mul_one(a)),N.add_zero_sym(p))

def statement(+base: Nat,+acc: F.Dec,+frac: Bool,+ds: List<&2,U32>) -> Type:
  {Read.magnitude(base,Replay.push_all(ds,frac,acc)) == Nat.add(Nat.mul(Read.magnitude(base,acc),Gen.grid(ds)),Gen.digits(ds)) : Nat} &
  Canon.canonical(Read.coefficient(Replay.push_all(ds,frac,acc)),base)

def use_step(+base: Nat,+acc: F.Dec,+frac: Bool,+d: U32,+ds: List<&2,U32>,+next: F.Dec,
    eq: {F.Dec.push(frac,d,acc) == next : F.Dec},rank: {Read.magnitude(base,next) == Nat.add(Nat.mul(Read.magnitude(base,acc),10n),U32.to_nat(d)) : Nat},
    tail: statement(base,next,frac,ds)) -> statement(base,acc,frac,Con{d,ds}):
  (r,canon) = tail
  +a = Read.magnitude(base,acc)
  +b = U32.to_nat(d)
  +p = Gen.grid(ds)
  +q = Gen.digits(ds)
  +u = Read.magnitude(base,next)
  +l = Read.magnitude(base,Replay.push_all(ds,frac,next))
  +m = Nat.add(Nat.mul(u,p),q)
  +v = Nat.add(Nat.mul(Nat.add(Nat.mul(a,10n),b),p),q)
  +out = Nat.add(Nat.mul(a,Nat.mul(10n,p)),Nat.add(Nat.mul(b,p),q))
  %Equal.sym(F.Dec,F.Dec.push(frac,d,acc),next,eq) :
    {Read.magnitude(base,Replay.push_all(ds,frac,_)) == out : Nat} & Canon.canonical(Read.coefficient(Replay.push_all(ds,frac,_)),base)
  (Equal.trans(Nat,l,m,out,r,Equal.trans(Nat,m,v,out,Equal.cong(Nat,Nat,j => Nat.add(Nat.mul(j,p),q),u,Nat.add(Nat.mul(a,10n),b),rank),step(a,b,p,q))),canon)

def unfolded(+base: Nat,+frac: Bool,+d: U32,+ds: List<&2,U32>,+xs: List<&2,U32>,+nd: U32,+part: U32,+seen: U32,
    prove: @+acc1: F.Dec -> Canon.canonical(Read.coefficient(acc1),base) -> statement(base,acc1,frac,ds),
    proof: Scale.Scaled(base,xs,10,d)) -> statement(base,F.Dec{xs,nd,part,seen},frac,Con{d,ds}):
  (rank,canon) = proof
  +acc : F.Dec = F.Dec{xs,nd,part,seen}
  +next = F.Dec.push(frac,d,acc)
  +eq = Equal.sym(List<&2,U32>,F.Dec.append(xs,d),F.Big.mul1(xs,10,d),Read.append(xs,d))
  use_step(base,acc,frac,d,ds,next,{==},
    (%eq : {Read.magnitude(base,F.Dec{_,nd,part,seen}) == Nat.add(Nat.mul(Read.magnitude(base,acc),10n),U32.to_nat(d)) : Nat}; rank),
    prove(next,(%eq : Canon.canonical(_,base); canon)))

def continue_at(+base: Nat,+frac: Bool,+d: U32,+ds: List<&2,U32>,acc: F.Dec,
    +ten: N.le(10n,base),canon: Canon.canonical(Read.coefficient(acc),base),digit: N.lt(U32.to_nat(d),10n),
    prove: @+acc1: F.Dec -> Canon.canonical(Read.coefficient(acc1),base) -> statement(base,acc1,frac,ds),+cap: Nat,radix: Fix.Radix<base,cap>) ->
    statement(base,acc,frac,Con{d,ds}):
  match acc:
    case F.Dec{+xs,+nd,+part,+seen}:
      Fix.Radix{half,word,square,_,_} = radix
      unfolded(base,frac,d,ds,xs,nd,part,seen,prove,
        Scale.mul1(xs,10,d,base,cap,half,word,square,{==},ten,N.lt_of_lt_of_le(U32.to_nat(d),10n,base,digit,ten),canon))

def fold(ds: List<&2,U32>,+base: Nat,+cap: Nat,+acc: F.Dec,+frac: Bool,+radix: Fix.Radix<base,cap>,+ten: N.le(10n,base),
    valid: Replay.digits(ds),canon: Canon.canonical(Read.coefficient(acc),base)) -> statement(base,acc,frac,ds):
  match ds:
    case Nil{}: (leaf(Read.magnitude(base,acc)),canon)
    case Con{+d,+tail}:
      (digit,rest) = valid
      continue_at(base,frac,d,tail,acc,ten,canon,digit,
        +next => canonical => fold(tail,base,cap,next,frac,radix,ten,rest,canonical),cap,radix)
