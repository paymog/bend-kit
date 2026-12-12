import Base
import ./decimal-generator-proof.bend as Gen
import ./decimal-neighbors-proof.bend as Interval
import ./decimal-print-interval-proof.bend as End
import ./decimal-print-scale-proof.bend as Sc
import bend-mathlib@0.8.0.0/nat.bend as N

# Keep both decimal scale factors. Cancelling factors is unnecessary at the printer boundary.
def rational(+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+num: Nat,+den: Nat) -> Type:
  Interval.Contains(even,Nat.mul(r,den),s,Nat.mul(mm,den),Nat.mul(mp,den),num)

def scale_product(+d: Nat,+s: Nat,+q: Nat) -> {Nat.mul(d,Nat.mul(s,q)) == Nat.mul(Nat.mul(d,q),s) : Nat}:
  Equal.trans(Nat,Nat.mul(d,Nat.mul(s,q)),Nat.mul(d,Nat.mul(q,s)),Nat.mul(Nat.mul(d,q),s),
    Equal.cong(Nat,Nat,j => Nat.mul(d,j),Nat.mul(s,q),Nat.mul(q,s),N.mul_comm(s,q)),
    Equal.sym(Nat,Nat.mul(Nat.mul(d,q),s),Nat.mul(d,Nat.mul(q,s)),N.mul_assoc(d,q,s)))

def endpoints(+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+g: Nat,+p: Nat,+q: Nat,+d: Nat,
    got: Interval.Contains(even,Nat.mul(Nat.mul(r,p),g),Nat.mul(s,q),Nat.mul(Nat.mul(mm,p),g),Nat.mul(Nat.mul(mp,p),g),d)) ->
    rational(even,r,s,mm,mp,Nat.mul(d,q),Nat.mul(p,g)):
  (low,high) = got
  +den = Nat.mul(p,g)
  +num = Nat.mul(d,q)
  +lower = Nat.mul(mm,den)
  +upper = Nat.mul(mp,den)
  +center = Nat.mul(r,den)
  +product = Nat.mul(num,s)
  +old = Nat.mul(d,Nat.mul(s,q))
  +e = scale_product(d,s,q)
  ((%N.mul_assoc(r,p,g) : {End.below(even,_,Nat.add(product,lower)) == True{} : Bool};
    %e : {End.below(even,Nat.mul(Nat.mul(r,p),g),Nat.add(_,lower)) == True{} : Bool};
    %N.mul_assoc(mm,p,g) : {End.below(even,Nat.mul(Nat.mul(r,p),g),Nat.add(old,_)) == True{} : Bool}; low),
   (%e : {End.below(even,_,Nat.add(center,upper)) == True{} : Bool};
    %N.mul_assoc(r,p,g) : {End.below(even,old,Nat.add(_,upper)) == True{} : Bool};
    %N.mul_assoc(mp,p,g) : {End.below(even,old,Nat.add(Nat.mul(Nat.mul(r,p),g),_)) == True{} : Bool}; high))

def grid(+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+p: Nat,+q: Nat,+ds: List<&2,U32>,
    generated: Gen.Contains(even,Nat.mul(r,p),Nat.mul(s,q),Nat.mul(mm,p),Nat.mul(mp,p),ds)) ->
    rational(even,r,s,mm,mp,Nat.mul(Gen.digits(ds),q),Nat.mul(p,Gen.grid(ds))):
  endpoints(even,r,s,mm,mp,Gen.grid(ds),p,q,Gen.digits(ds),generated)

def scaled(v: Sc.Ratio,+p: Nat,+q: Nat) -> Sc.Ratio:
  match v:
    case Sc.Ratio{r,s,mp,mm}: Sc.Ratio{Nat.mul(r,p),Nat.mul(s,q),Nat.mul(mp,p),Nat.mul(mm,p)}

def next_scale(dir: Bool,+w: Nat,v: Sc.Ratio,+p: Nat,+q: Nat) ->
    {Sc.ratio_scaled(dir,w,scaled(v,p,q)) ==
      scaled(v,Bool.pick(Nat,dir,p,Nat.mul(p,w)),Bool.pick(Nat,dir,Nat.mul(q,w),q)) : Sc.Ratio}:
  match dir v:
    case True{} Sc.Ratio{+r,+s,+mp,+mm}:
      Equal.cong(Nat,Sc.Ratio,x => Sc.Ratio{Nat.mul(r,p),x,Nat.mul(mp,p),Nat.mul(mm,p)},
        Nat.mul(Nat.mul(s,q),w),Nat.mul(s,Nat.mul(q,w)),N.mul_assoc(s,q,w))
    case False{} Sc.Ratio{+r,+s,+mp,+mm}:
      +r1 = Nat.mul(Nat.mul(r,p),w)
      +r2 = Nat.mul(r,Nat.mul(p,w))
      +s1 = Nat.mul(s,q)
      +p1 = Nat.mul(Nat.mul(mp,p),w)
      +p2 = Nat.mul(mp,Nat.mul(p,w))
      +m1 = Nat.mul(Nat.mul(mm,p),w)
      +m2 = Nat.mul(mm,Nat.mul(p,w))
      %N.mul_assoc(r,p,w) : {Sc.Ratio{r1,s1,p1,m1} == Sc.Ratio{_,s1,p2,m2} : Sc.Ratio}
      %N.mul_assoc(mp,p,w) : {Sc.Ratio{r1,s1,p1,m1} == Sc.Ratio{r1,s1,_,m2} : Sc.Ratio}
      %N.mul_assoc(mm,p,w) : {Sc.Ratio{r1,s1,p1,m1} == Sc.Ratio{r1,s1,p1,_} : Sc.Ratio}
      {==}

def digits_at(+ds: List<&2,U32>,+even: Bool,+v: Sc.Ratio) -> Type:
  match v:
    case Sc.Ratio{r,s,mp,mm}: Gen.Contains(even,r,s,mm,mp,ds)

def rational_at(+even: Bool,v: Sc.Ratio,+num: Nat,+den: Nat) -> Type:
  match v:
    case Sc.Ratio{r,s,mp,mm}: rational(even,r,s,mm,mp,num,den)

def from_scaled(+ds: List<&2,U32>,+even: Bool,v: Sc.Ratio,+p: Nat,+q: Nat,
    inside: digits_at(ds,even,scaled(v,p,q))) ->
    rational_at(even,v,Nat.mul(Gen.digits(ds),q),Nat.mul(p,Gen.grid(ds))):
  match v:
    case Sc.Ratio{r,s,mp,mm}: grid(even,r,s,mm,mp,p,q,ds,inside)
