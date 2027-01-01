import Base
import ./f64.bend as F
import ./decimal-add-proof.bend as Add
import ./decimal-fix-proof.bend as Fix
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-fast-div10-proof.bend as Div
import ./decimal-generator-proof.bend as Gen
import ./decimal-nearest-proof.bend as W
import ./decimal-render-horner-proof.bend as Horner
import ./decimal-limb-proof.bend as Big
import ./decimal-power-comparison-proof.bend as Power
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../bytes/append-proof.bend as Packed
import ./trunc-proof.bend as Trunc
import bend-mathlib@0.8.0.0/nat.bend as N

def len(+ds: List<&2,U32>) -> Nat: List.length(&2,U32,ds)
def goal(+v: Nat,+ds: List<&2,U32>) -> Nat: Nat.add(Nat.mul(v,Gen.grid(ds)),Gen.digits(ds))

type Digits<-bound: Nat,-target: Nat,-out: List<&2,U32>> is Type:
  Digits{rank: {Gen.digits(out) == target : Nat},length: N.le(len(out),bound),valid: Replay.digits(out)}

def move(+fuel: Nat,+acc: List<&2,U32>,+out: List<&2,U32>,+a: Nat,+b: Nat,
    value: {a == b : Nat},result: Digits<Nat.add(fuel,len(acc)),a,out>) -> Digits<Nat.add(fuel,len(acc)),b,out>:
  %value : Digits<Nat.add(fuel,len(acc)),_,out>
  result

def same_digits(+fuel: Nat,+acc: List<&2,U32>,+out: List<&2,U32>,+a: Nat,+b: Nat,
    value: {a == b : Nat},result: Digits<Nat.add(fuel,len(acc)),b,out>) -> Digits<Nat.add(fuel,len(acc)),a,out>:
  move(fuel,acc,out,b,a,Equal.sym(Nat,a,b,value),result)

def fold_rank(+v: Nat,+q: Nat,+d: U32,+ds: List<&2,U32>,h: {Div.push(10n,q,U32.to_nat(d)) == v : Nat}) ->
    {goal(v,ds) == goal(q,d <> ds) : Nat}:
  +g = Gen.grid(ds)
  +tail = Gen.digits(ds)
  +x = Div.push(10n,q,U32.to_nat(d))
  Equal.trans(Nat,goal(v,ds),goal(x,ds),goal(q,d <> ds),
    Equal.cong(Nat,Nat,j => goal(j,ds),v,x,Equal.sym(Nat,x,v,h)),Horner.step(q,U32.to_nat(d),g,tail))

def lt_one(v: Nat,fit: N.lt(v,1n)) -> {v == 0n : Nat}:
  match v:
    case 0n: {==}
    case 1n+p: Empty.absurd({1n+p == 0n : Nat},N.lt_zero(p)(fit))

def rank_zero_parts(hi: Bool,lo: Bool,+cap: Nat,+a: U32,+b: U32,
    ishi: {U32.is_zero(a) == hi : Bool},islo: {U32.is_zero(b) == lo : Bool},empty: {Bool.not(Bool.and(hi,lo)) == False{} : Bool}) ->
    {W.rank(cap,F.W2{a,b}) == 0n : Nat}:
  match hi lo:
    case True{} True{}:
      %Equal.sym(U32,a,0,Packed.u32_eq_true(a,0,ishi)) : {W.rank(cap,F.W2{_,b}) == 0n : Nat}
      %Equal.sym(U32,b,0,Packed.u32_eq_true(b,0,islo)) : {W.rank(cap,F.W2{0,_}) == 0n : Nat}
      {==}
    case True{} False{}: Empty.absurd({W.rank(cap,F.W2{a,b}) == 0n : Nat},Trunc.false_true(Equal.sym(Bool,True{},False{},empty)))
    case False{} _: Empty.absurd({W.rank(cap,F.W2{a,b}) == 0n : Nat},Trunc.false_true(Equal.sym(Bool,True{},False{},empty)))

def rank_zero(+cap: Nat,w: F.W2,empty: {F.W2.nz(w) == False{} : Bool}) -> {W.rank(cap,w) == 0n : Nat}:
  match w:
    case F.W2{+a,+b}: rank_zero_parts(U32.is_zero(a),U32.is_zero(b),cap,a,b,{==},{==},empty)

def quotient_fit(+v: Nat,+q: Nat,+d: Nat,+g: Nat,balance: {Div.push(10n,q,d) == v : Nat},fit: N.lt(v,Nat.mul(10n,g))) -> N.lt(q,g):
  +m = Nat.mul(q,10n)
  +s = Div.push(10n,q,d)
  +a = Nat.mul(10n,g)
  +b = Nat.mul(g,10n)
  +upper : N.lt(s,b) = (%Equal.sym(Nat,s,v,balance) : N.lt(_,b); %N.mul_comm(10n,g) : N.lt(v,_); fit)
  N.lt_of_mul_lt_mul_right(q,g,10n,N.lt_of_le_of_lt(m,s,b,N.le_add_right(m,d),upper))

def bound_step(+g: Nat,+d: U32,+ds: List<&2,U32>) -> {Nat.add(g,len(d <> ds)) == Nat.add(1n+g,len(ds)) : Nat}:
  Equal.trans(Nat,Nat.add(g,1n+len(ds)),1n+Nat.add(g,len(ds)),Nat.add(1n+g,len(ds)),N.add_succ(g,len(ds)),{==})

def goal_zero(+ds: List<&2,U32>) -> {Gen.digits(ds) == goal(0n,ds) : Nat}: {==}

def finish(+f: Nat,+v: Nat,+ds: List<&2,U32>,erased: {v == 0n : Nat},valid: Replay.digits(ds)) -> Digits<Nat.add(f,len(ds)),goal(v,ds),ds>:
  %Equal.sym(Nat,v,0n,erased) : Digits<Nat.add(f,len(ds)),goal(_,ds),ds>
  Digits{goal_zero(ds),N.le_add_left(len(ds),f),valid}

def bound_at(+g: Nat,+cap: Nat,+v: Nat,+q: F.W2,+d: U32,+acc: List<&2,U32>,+out: List<&2,U32>,
    balance: {Div.push(10n,W.rank(cap,q),U32.to_nat(d)) == v : Nat},proof: Digits<Nat.add(g,len(d <> acc)),goal(W.rank(cap,q),d <> acc),out>) ->
    Digits<Nat.add(1n+g,len(acc)),goal(v,acc),out>:
  %bound_step(g,d,acc) : Digits<_,goal(v,acc),out>
  same_digits(g,d <> acc,out,goal(v,acc),goal(W.rank(cap,q),d <> acc),fold_rank(v,W.rank(cap,q),d,acc,balance),proof)

def route(nz: Bool,+g: Nat,+cap: Nat,+v: Nat,+q: F.W2,+d: U32,+acc: List<&2,U32>,
    width: {F.W2.nz(q) == nz : Bool},balance: {Div.push(10n,W.rank(cap,q),U32.to_nat(d)) == v : Nat},
    valid: Replay.digits(d <> acc),
    next: Replay.digits(d <> acc) -> Digits<Nat.add(g,len(d <> acc)),goal(W.rank(cap,q),d <> acc),F.Fast.digits(g,F.Fast.div10(q),d <> acc)>) ->
    Digits<Nat.add(1n+g,len(acc)),goal(v,acc),F.Fast.digits.go(g,nz,F.Fast.div10(q),d <> acc)>:
  match nz g:
    case True{} +n:
      bound_at(n,cap,v,q,d,acc,F.Fast.digits(n,F.Fast.div10(q),d <> acc),balance,next(valid))
    case False{} 0n:
      bound_at(0n,cap,v,q,d,acc,d <> acc,balance,finish(0n,W.rank(cap,q),d <> acc,rank_zero(cap,q,width),valid))
    case False{} 1n+ +n:
      bound_at(1n+n,cap,v,q,d,acc,d <> acc,balance,finish(1n+n,W.rank(cap,q),d <> acc,rank_zero(cap,q,width),valid))

def next_digit(+g: Nat,+cap: Nat,+w: F.W2,pair: F.W2 & U32,+acc: List<&2,U32>,
    valid: Replay.digits(acc),fit: N.lt(W.rank(cap,w),Nat.pow(10n,1n+g)),proof: Div.Exact(cap,w,pair),
    go: @+q: F.W2 -> @+d: U32 -> N.lt(W.rank(cap,q),Nat.pow(10n,g)) -> Replay.digits(d <> acc) ->
      Digits<Nat.add(g,len(d <> acc)),goal(W.rank(cap,q),d <> acc),F.Fast.digits(g,F.Fast.div10(q),d <> acc)>) ->
    Digits<Nat.add(1n+g,len(acc)),goal(W.rank(cap,w),acc),F.Fast.digits(1n+g,pair,acc)>:
  (+q,+d) = pair
  (+rank,ok) = proof
  +v = W.rank(cap,w)
  route(F.W2.nz(q),g,cap,v,q,d,acc,{==},rank,(ok,valid),rest => go(q,d,quotient_fit(v,W.rank(cap,q),U32.to_nat(d),Nat.pow(10n,g),rank,fit),rest))

def replay(f: Nat,+base: Nat,+cap: Nat,+w: F.W2,+acc: List<&2,U32>,+radix: Add.Radix<base,cap>,+ten: N.le(10n,base),
    valid: Replay.digits(acc),fit: N.lt(W.rank(cap,w),Nat.pow(10n,f))) ->
    Digits<Nat.add(f,len(acc)),goal(W.rank(cap,w),acc),F.Fast.digits(f,F.Fast.div10(w),acc)>:
  match f:
    case 0n: finish(0n,W.rank(cap,w),acc,lt_one(W.rank(cap,w),fit),valid)
    case 1n+ +g:
      next_digit(g,cap,w,F.Fast.div10(w),acc,valid,fit,Div.exact(base,cap,w,radix,ten),
        +q => +d => bound => rest => replay(g,base,cap,q,d <> acc,radix,ten,rest,bound))

def word_fit(+x: U32,+cap: Nat,e: {L.pow2(32n) == cap : Nat}) -> N.lt(U32.to_nat(x),cap):
  %e : N.lt(U32.to_nat(x),_)
  L.u32_to_nat_lt(x)

def rank_top(+cap: Nat,w: F.W2,+e: {L.pow2(32n) == cap : Nat}) -> N.lt(W.rank(cap,w),Nat.mul(cap,cap)):
  match w:
    case F.W2{+a,+b}: Big.mul_add_bound(U32.to_nat(a),cap,U32.to_nat(b),cap,word_fit(a,cap,e),N.le_refl(cap),word_fit(b,cap,e))

def decimal_room(+k: Nat,+cap: Nat,+value: Nat,+limit: Nat,rank: {L.pow2(k) == cap : Nat},
    fits: N.lt(value,Nat.mul(cap,cap)),room: N.le(L.pow2(Nat.add(k,k)),limit)) -> N.lt(value,limit):
  +a = L.pow2(k)
  +b = L.pow2(Nat.add(k,k))
  +m = Nat.mul(cap,cap)
  +e = Equal.trans(Nat,b,Nat.mul(a,a),m,Field.pow2_add(k,k),Equal.cong(Nat,Nat,j => Nat.mul(j,j),a,cap,rank))
  N.lt_of_lt_of_le(value,b,limit,(%Equal.sym(Nat,b,m,e) : N.lt(value,_); fits),room)

def exact_at(+cap: Nat,+w: F.W2,+out: List<&2,U32>,proof: Digits<20n,goal(W.rank(cap,w),Nil{}),out>) ->
    Digits<20n,W.rank(cap,w),out>:
  +v = W.rank(cap,w)
  +e = Horner.leaf(v)
  %Equal.sym(Nat,v,goal(v,Nil{}),e) : Digits<20n,_,out>
  proof

def exact(+base: Nat,+cap: Nat,+w: F.W2,+radix: Fix.Radix<base,cap>,add: Add.Radix<base,cap>,ten: N.le(10n,base)) ->
    Digits<20n,W.rank(cap,w),F.Fast.digits(20n,F.Fast.div10(w),Nil{})>:
  Fix.Radix{_,+cap_rank,_,_,_} = radix
  +cut = Nat.add(32n,32n)
  fit : N.lt(W.rank(cap,w),Nat.pow(10n,20n)) =
    decimal_room(32n,cap,W.rank(cap,w),Nat.pow(10n,20n),cap_rank,rank_top(cap,w,cap_rank),Power.hi(cut,20n,base,cap,radix,{==}))
  exact_at(cap,w,F.Fast.digits(20n,F.Fast.div10(w),Nil{}),replay(20n,base,cap,w,Nil{},add,ten,Unit{},fit))
