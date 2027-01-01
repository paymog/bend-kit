import Base
import ./f64.bend as F
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-read-proof.bend as Read

# Keep the reader’s native word transitions, including leading zero elision.
def sig(b: Bool,+d: U32) -> Bool:
  Bool.not(Bool.and(b,U32.is_zero(d)))

def count(ds: List<&2,U32>,+nd: U32) -> U32:
  match ds:
    case Nil{}: nd
    case Con{d,t}: count(t,U32.add(nd,F.u01(sig(U32.is_zero(nd),d))))

def bump(n: Nat,+by: U32,+x: U32) -> U32:
  match n:
    case 0n: x
    case 1n+p: bump(p,by,U32.add(x,by))

def nd(a: F.Dec) -> U32:
  match a:
    case F.Dec{_,n,_,_}: n

def frac(a: F.Dec) -> U32:
  match a:
    case F.Dec{_,_,n,_}: n

def seen(a: F.Dec) -> U32:
  match a:
    case F.Dec{_,_,_,n}: n

type Counts<-ds: List<&2,U32>,-part: Bool,-acc: F.Dec> is Data:
  Counts{significant: {nd(Replay.push_all(ds,part,acc)) == count(ds,nd(acc)) : U32},
    fractional: {frac(Replay.push_all(ds,part,acc)) == bump(List.length(&2,U32,ds),F.u01(part),frac(acc)) : U32},
    total: {seen(Replay.push_all(ds,part,acc)) == bump(List.length(&2,U32,ds),1,seen(acc)) : U32}}

def pushed(+d: U32,+ds: List<&2,U32>,+part: Bool,+limbs: List<&2,U32>,+n0: U32,+f0: U32,+s0: U32,
    proof: Counts<ds,part,F.Dec.push(part,d,F.Dec{limbs,n0,f0,s0})>) -> Counts<Con{d,ds},part,F.Dec{limbs,n0,f0,s0}>:
  Counts{n,f,s} = proof
  Counts{n,f,s}

def cons(+d: U32,+ds: List<&2,U32>,+part: Bool,acc: F.Dec,
    prove: @a: F.Dec -> Counts<ds,part,a>) -> Counts<Con{d,ds},part,acc>:
  match acc:
    case F.Dec{+limbs,+nd,+frac,+seen}:
      pushed(d,ds,part,limbs,nd,frac,seen,prove(F.Dec.push(part,d,F.Dec{limbs,nd,frac,seen})))

def exact(ds: List<&2,U32>,+part: Bool,+acc: F.Dec) -> Counts<ds,part,acc>:
  match ds:
    case Nil{}: Counts{{==},{==},{==}}
    case Con{+d,+t}: cons(d,t,part,acc,a => exact(t,part,a))

def done(+sign: U32,acc: F.Dec,+negative: Bool,+exponent: U32,nonempty: {U32.is_zero(seen(acc)) == False{} : Bool}) ->
    {F.Rd.done(sign,acc,negative,exponent) ==
      Some{F.Rd.value(sign,Read.coefficient(acc),nd(acc),F.Rd.done.eb(negative,exponent,frac(acc)))} : Maybe<&2,F.F64>}:
  match acc:
    case F.Dec{+digits,+n,+f,+s}:
      +value = F.Rd.value(sign,digits,n,F.Rd.done.eb(negative,exponent,f))
      %Equal.sym(Bool,U32.is_zero(s),False{},nonempty) :
        {F.Txt.if(Maybe<&2,F.F64>,_,u => None{},u => Some{value}) == Some{value} : Maybe<&2,F.F64>}
      {==}
