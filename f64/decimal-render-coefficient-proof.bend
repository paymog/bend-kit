import Base
import ./f64.bend as F
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-fix-proof.bend as Fix
import ./decimal-generator-proof.bend as Gen
import ./decimal-order-proof.bend as Canon
import ./decimal-read-proof.bend as Read
import ./decimal-render-balance-proof.bend as Balance
import ./decimal-render-horner-proof.bend as Horner
import ./decimal-render-layout-proof.bend as Layout
import ./decimal-render-scan-proof.bend as Scan
import ./decimal-render-value-proof.bend as Value
import bend-mathlib@0.8.0.0/nat.bend as N

def Exact(+base: Nat,+acc: F.Dec,+v: Nat) -> Type:
  {Read.magnitude(base,acc) == v : Nat} & Canon.canonical(Read.coefficient(acc),base)

def replace(+base: Nat,+acc: F.Dec,+x: Nat,+y: Nat,e: {x == y : Nat},proof: Exact(base,acc,x)) -> Exact(base,acc,y):
  %e : Exact(base,acc,_)
  proof

def first(+base: Nat,+ds: List<&2,U32>,proof: Horner.statement(base,Scan.empty(),False{},ds)) ->
    Exact(base,Replay.push_all(ds,False{},Scan.empty()),Gen.digits(ds)):
  (eq,canonical) = proof
  (eq,canonical)

def append(+base: Nat,+whole: List<&2,U32>,+frac: List<&2,U32>,+first_acc: F.Dec,
    first_rank: {Read.magnitude(base,first_acc) == Gen.digits(whole) : Nat},
    last: Horner.statement(base,first_acc,True{},frac)) ->
    Exact(base,Replay.push_all(frac,True{},first_acc),Gen.digits(Layout.append(whole,frac))):
  (rank,valid) = last
  +n = Gen.digits(Layout.append(whole,frac))
  +a = Read.magnitude(base,first_acc)
  +b = Gen.digits(whole)
  +g = Gen.grid(frac)
  +d = Gen.digits(frac)
  +m = Read.magnitude(base,Replay.push_all(frac,True{},first_acc))
  +x = Nat.add(Nat.mul(a,g),d)
  +y = Nat.add(Nat.mul(b,g),d)
  (Equal.trans(Nat,m,x,n,rank,Equal.trans(Nat,x,y,n,
    Equal.cong(Nat,Nat,j => Nat.add(Nat.mul(j,g),d),a,b,first_rank),Equal.sym(Nat,n,y,Value.digits_append(whole,frac)))),valid)

def after_whole(+base: Nat,+cap: Nat,+radix: Fix.Radix<base,cap>,+ten: N.le(10n,base),+whole: List<&2,U32>,+frac: List<&2,U32>,
    ok: Replay.digits(frac),prefix: Exact(base,Replay.push_all(whole,False{},Scan.empty()),Gen.digits(whole))) ->
    Exact(base,Scan.frac_acc(whole,frac),Gen.digits(Layout.append(whole,frac))):
  (eq,valid) = prefix
  +acc = Replay.push_all(whole,False{},Scan.empty())
  append(base,whole,frac,acc,eq,Horner.fold(frac,base,cap,acc,True{},radix,ten,ok,valid))

def replay(+base: Nat,+cap: Nat,+radix: Fix.Radix<base,cap>,+ten: N.le(10n,base),+whole: List<&2,U32>,+frac: List<&2,U32>,
    w_ok: Replay.digits(whole),f_ok: Replay.digits(frac)) ->
    Exact(base,Scan.frac_acc(whole,frac),Gen.digits(Layout.append(whole,frac))):
  after_whole(base,cap,radix,ten,whole,frac,f_ok,first(base,whole,Horner.fold(whole,base,cap,Scan.empty(),False{},radix,ten,w_ok,Unit{})))

def leading(+base: Nat,+cap: Nat,+radix: Fix.Radix<base,cap>,+ten: N.le(10n,base),+ds: List<&2,U32>,+pad: Nat,ok: Replay.digits(ds)) ->
    Exact(base,Scan.frac_acc(0 <> Nil{},Layout.append(Layout.zeros(pad),ds)),Gen.digits(ds)):
  +p : List<&2,U32> = 0 <> Nil{}
  +q = Layout.append(Layout.zeros(pad),ds)
  +a = Scan.frac_acc(p,q)
  replace(base,a,Gen.digits(q),Gen.digits(ds),Value.zeros_before(pad,ds),
    replay(base,cap,radix,ten,p,q,({==},Unit{}),Layout.valid_append(Layout.zeros(pad),ds,Layout.zero_digits(pad),ok)))

def part_at(+base: Nat,+cap: Nat,+radix: Fix.Radix<base,cap>,+ten: N.le(10n,base),+ds: List<&2,U32>,+n: Nat,
    ok: Replay.digits(Layout.take(n,ds)) & Replay.digits(Layout.drop(n,ds))) ->
    Exact(base,Scan.frac_acc(Layout.take(n,ds),Layout.drop(n,ds)),Gen.digits(ds)):
  (left,right) = ok
  +p = Layout.take(n,ds)
  +q = Layout.drop(n,ds)
  +a = Scan.frac_acc(p,q)
  +s = Layout.append(p,q)
  replace(base,a,Gen.digits(s),Gen.digits(ds),Equal.cong(List<&2,U32>,Nat,Gen.digits,s,ds,Value.same_digits(n,ds)),
    replay(base,cap,radix,ten,p,q,left,right))

def split(+base: Nat,+cap: Nat,+radix: Fix.Radix<base,cap>,+ten: N.le(10n,base),+ds: List<&2,U32>,+n: Nat,ok: Replay.digits(ds)) ->
    Exact(base,Scan.frac_acc(Layout.take(n,ds),Layout.drop(n,ds)),Gen.digits(ds)):
  part_at(base,cap,radix,ten,ds,n,Layout.partition_valid(n,ds,ok))

def padding_value(+ds: List<&2,U32>,+n: Nat) ->
    {Gen.digits(Layout.append(Layout.append(ds,Layout.zeros(n)),0 <> Nil{})) == Nat.mul(Gen.digits(ds),Balance.power(1n+n)) : Nat}:
  +p = Layout.append(ds,Layout.zeros(n))
  +q : List<&2,U32> = 0 <> Nil{}
  +g = Balance.power(n)
  +c = Gen.digits(ds)
  +rank = Value.digits_append(p,q)
  Equal.trans(Nat,Gen.digits(Layout.append(p,q)),Nat.add(Nat.mul(Gen.digits(p),Gen.grid(q)),Gen.digits(q)),Nat.mul(c,Balance.power(1n+n)),rank,
      Equal.trans(Nat,Nat.add(Nat.mul(Gen.digits(p),Gen.grid(q)),Gen.digits(q)),Nat.mul(Gen.digits(p),10n),Nat.mul(c,Balance.power(1n+n)),
        N.add_zero(Nat.mul(Gen.digits(p),10n)),
        Equal.trans(Nat,Nat.mul(Gen.digits(p),10n),Nat.mul(Nat.mul(c,g),10n),Nat.mul(c,Balance.power(1n+n)),
          Equal.cong(Nat,Nat,x => Nat.mul(x,10n),Gen.digits(p),Nat.mul(c,g),Value.zeros_after(ds,n)),
          Equal.trans(Nat,Nat.mul(Nat.mul(c,g),10n),Nat.mul(c,Nat.mul(g,10n)),Nat.mul(c,Nat.mul(10n,g)),N.mul_assoc(c,g,10n),
            Equal.cong(Nat,Nat,x => Nat.mul(c,x),Nat.mul(g,10n),Nat.mul(10n,g),N.mul_comm(g,10n))))))

def padding(+base: Nat,+cap: Nat,+radix: Fix.Radix<base,cap>,+ten: N.le(10n,base),+ds: List<&2,U32>,+n: Nat,ok: Replay.digits(ds)) ->
    Exact(base,Scan.frac_acc(Layout.append(ds,Layout.zeros(n)),0 <> Nil{}),Nat.mul(Gen.digits(ds),Balance.power(1n+n))):
  +p = Layout.append(ds,Layout.zeros(n))
  +q : List<&2,U32> = 0 <> Nil{}
  +a = Scan.frac_acc(p,q)
  +c = Gen.digits(ds)
  replace(base,a,Gen.digits(Layout.append(p,q)),Nat.mul(c,Balance.power(1n+n)),padding_value(ds,n),
    replay(base,cap,radix,ten,p,q,Layout.valid_append(ds,Layout.zeros(n),ok,Layout.zero_digits(n)),({==},Unit{})))
