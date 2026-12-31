import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./text-digits-proof.bend as D
import ./sub-word-proof.bend as R
import ./div-window-proof.bend as W
import ./add-limbs-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def low.stop(z: Bool,acc: M.Limbs,tail: M.Limbs,d: U32) -> M.Limbs:
  match z:
    case True{}: acc
    case False{}: d <> tail

def low(f: Nat,+x: U32,+tail: M.Limbs) -> M.Limbs:
  match f:
    case 0n: tail
    case 1n+g:
      low.stop(U32.is_zero(x),tail,low(g,U32.div(x,10),tail),U32.mod(x,10))

def countdown(f: Nat,+x: U32) -> Data:
  match f:
    case 0n: {U32.is_zero(x) == True{} : Bool}
    case 1n+g: countdown(g,U32.div(x,10))

def go.stop(f: Nat,+x: U32,+s: String,e: {U32.is_zero(x) == True{} : Bool}) ->
  {U32.show.go(f,x,s) == s : String}:
  match f:
    case 0n: {==}
    case 1n+g:
      %Equal.sym(Bool,U32.is_zero(x),True{},e) : {U32.show.fin(g,s,x,_) == s : String}
      {==}


def go.step(z: Bool,+g: Nat,+x: U32,+s: String,+suffix: String,
  ih: {U32.show.go(g,U32.div(x,10),SCon{B.Mag.dig(U32.mod(x,10)),s}) ++ suffix ==
    U32.show.go(g,U32.div(x,10),SCon{B.Mag.dig(U32.mod(x,10)),s ++ suffix}) : String}) ->
  {U32.show.fin(g,s,x,z) ++ suffix == U32.show.fin(g,s ++ suffix,x,z) : String}:
  match z:
    case True{}: {==}
    case False{}: ih

def append(f: Nat,+x: U32,+s: String,+suffix: String) ->
  {U32.show.go(f,x,s) ++ suffix == U32.show.go(f,x,s ++ suffix) : String}:
  match f:
    case 0n: {==}
    case 1n+ +g: go.step(U32.is_zero(x),g,x,s,suffix,append(g,U32.div(x,10),SCon{B.Mag.dig(U32.mod(x,10)),s},suffix))

def render(z: Bool,+x: U32,+s: String) ->
  {U32.show.if(x,z) ++ s == B.Mag.top.show(z,x,s) : String}:
  match z:
    case True{}: {==}
    case False{}: append(10n,x,SNil{},s)

def zero.eq(+v: U32,e: {U32.is_zero(v) == True{} : Bool}) -> {v == 0 : U32}:
  L.u32_to_nat_inj(v,0,M.zero.eq(v,e))

def scan.cons(+d: U32,+before: String,+s: String,+acc: M.Limbs,+a: M.Limbs,+cap: Nat,
  e: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),hd: N.lt(U32.to_nat(d),10n),
  ih: {B.Mag.digits(before,True{},acc) == B.Mag.digits(SCon{B.Mag.dig(d),s},True{},a) : Bool & M.Limbs}) ->
  {B.Mag.digits(before,True{},acc) == B.Mag.digits(s,True{},d <> a) : Bool & M.Limbs}:
  Equal.trans(Bool & M.Limbs,B.Mag.digits(before,True{},acc),B.Mag.digits(SCon{B.Mag.dig(d),s},True{},a),
    B.Mag.digits(s,True{},d <> a),ih,D.one(d,s,a,cap,e,lim,hd))

def low.fin(z: Bool,+x: U32,+g: Nat,+extra: Nat,+s: String,+acc: M.Limbs,+cap: Nat,
  e: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),
  ih: {B.Mag.digits(U32.show.go(Nat.add(g,extra),U32.div(x,10),SCon{B.Mag.dig(U32.mod(x,10)),s}),True{},acc) ==
    B.Mag.digits(SCon{B.Mag.dig(U32.mod(x,10)),s},True{},low(g,U32.div(x,10),acc)) : Bool & M.Limbs}) ->
  {B.Mag.digits(U32.show.fin(Nat.add(g,extra),s,x,z),True{},acc) == B.Mag.digits(s,True{},
    low.stop(z,acc,low(g,U32.div(x,10),acc),U32.mod(x,10))) : Bool & M.Limbs}:
  match z:
    case True{}:
      {==}
    case False{}:
      +q = U32.div(x,10)
      +d = U32.mod(x,10)
      +a = low(g,q,acc)
      +tail : String = SCon{B.Mag.dig(d),s}
      scan.cons(d,U32.show.go(Nat.add(g,extra),q,tail),s,acc,a,cap,e,lim,R.remainder(x,10,10n,{==},{==}),ih)

def scan(f: Nat,+x: U32,+extra: Nat,+s: String,+acc: M.Limbs,+cap: Nat,
  +e: {cap == L.pow2(32n) : Nat},+lim: N.le(58n,cap),h: countdown(f,x)) ->
  {B.Mag.digits(U32.show.go(Nat.add(f,extra),x,s),True{},acc) == B.Mag.digits(s,True{},low(f,x,acc)) : Bool & M.Limbs}:
  match f:
    case 0n:
      Equal.cong(String,Bool & M.Limbs,t => B.Mag.digits(t,True{},acc),U32.show.go(extra,x,s),s,go.stop(extra,x,s,h))
    case 1n+ +g:
      low.fin(U32.is_zero(x),x,g,extra,s,acc,cap,e,lim,
        scan(g,U32.div(x,10),extra,SCon{B.Mag.dig(U32.mod(x,10)),s},acc,cap,e,lim,h))

def quotient.bound(+x: U32,+n: Nat,h: N.lt(U32.to_nat(x),Nat.mul(n,10n))) -> N.lt(U32.to_nat(U32.div(x,10)),n):
  +v = U32.to_nat(x)
  A.word.lt(U32.div(x,10),Nat.div(v,10n),n,L.u32_div_nat(x,10,{==}),W.div.bound(10n,v,n,h))

def zero.flag(+x: U32,h: {U32.to_nat(x) == 0n : Nat}) -> {U32.is_zero(x) == True{} : Bool}:
  Equal.trans(Bool,U32.is_zero(x),Nat.is_eq(U32.to_nat(x),0n),True{},L.u32_is_eq_nat(x,0),
    Equal.cong(Nat,Bool,n => Nat.is_eq(n,0n),U32.to_nat(x),0n,h))

def countdown4(+x: U32,h: N.lt(U32.to_nat(x),10000n)) -> countdown(4n,x):
  +q = U32.div(x,10)
  +q1 = U32.div(q,10)
  +q2 = U32.div(q1,10)
  +q3 = U32.div(q2,10)
  +lt = quotient.bound(q2,1n,quotient.bound(q1,10n,quotient.bound(q,100n,quotient.bound(x,1000n,h))))
  +v = U32.to_nat(q3)
  zero.flag(q3,N.le_antisymm(v,0n,N.le_of_lt_succ(v,0n,lt),N.zero_le(v)))

def nonzero.nat(n: Nat,h: N.lt(0n,n)) -> {Nat.is_eq(n,0n) == False{} : Bool}:
  match n:
    case 0n: Empty.absurd({True{} == False{} : Bool},N.lt_zero(0n)(h))
    case 1n+t: {==}

def nonzero.flag(+x: U32,h: N.lt(0n,U32.to_nat(x))) -> {U32.is_zero(x) == False{} : Bool}:
  Equal.trans(Bool,U32.is_zero(x),Nat.is_eq(U32.to_nat(x),0n),False{},L.u32_is_eq_nat(x,0),nonzero.nat(U32.to_nat(x),h))

def show.append(+x: U32,+s: String,e: {U32.is_zero(x) == False{} : Bool}) ->
  {U32.show(x) ++ s == U32.show.go(10n,x,s) : String}:
  %Equal.sym(Bool,U32.is_zero(x),False{},e) : {U32.show.if(x,_) ++ s == U32.show.go(10n,x,s) : String}
  append(10n,x,SNil{},s)

def shown(+x: U32,+s: String,+acc: M.Limbs,+cap: Nat,e: {cap == L.pow2(32n) : Nat},lim: N.le(58n,cap),
  h: N.lt(U32.to_nat(x),10000n),nz: N.lt(0n,U32.to_nat(x))) ->
  {B.Mag.digits(U32.show(x) ++ s,True{},acc) == B.Mag.digits(s,True{},low(4n,x,acc)) : Bool & M.Limbs}:
  Equal.trans(Bool & M.Limbs,B.Mag.digits(U32.show(x) ++ s,True{},acc),B.Mag.digits(U32.show.go(10n,x,s),True{},acc),
    B.Mag.digits(s,True{},low(4n,x,acc)),Equal.cong(String,Bool & M.Limbs,w => B.Mag.digits(w,True{},acc),U32.show(x) ++ s,
      U32.show.go(10n,x,s),show.append(x,s,nonzero.flag(x,nz))),scan(4n,x,6n,s,acc,cap,e,lim,countdown4(x,h)))
