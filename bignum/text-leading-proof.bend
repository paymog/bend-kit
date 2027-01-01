import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./text-top-proof.bend as Top
import ./text-ascii-proof.bend as Ascii
import ./norm-top-proof.bend as Norm
import ./add-proof.bend as A
import ./sub-word-proof.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N

def First(s: String) -> Data:
  match s:
    case SNil{}: Empty
    case SCon{Chr{c},t}: {U32.is_eq(c,48) == False{} : Bool}

def prefix(+s: String,+tail: String,h: First(s)) -> First(s ++ tail):
  match s:
    case SNil{}: Empty.absurd(First(tail),h)
    case SCon{Chr{c},t}: h

def digit(+w: U32,+s: String,valid: N.lt(U32.to_nat(w),10n),pos: N.lt(0n,U32.to_nat(w))) -> First(SCon{B.Mag.dig(w),s}):
  +e = Ascii.digit.elim(v => {U32.is_eq(U32.add(48,v),48) == U32.is_zero(v) : Bool},w,valid,{==},{==},{==},{==},{==},{==},{==},{==},{==},{==})
  Equal.trans(Bool,U32.is_eq(U32.add(48,w),48),U32.is_zero(w),False{},e,Top.nonzero.flag(w,pos))

def last(+x: U32,e: {U32.is_zero(U32.div(x,10)) == True{} : Bool},h: N.lt(0n,U32.to_nat(x))) ->
  N.lt(0n,U32.to_nat(U32.mod(x,10))):
  +q = U32.div(x,10)
  +r = U32.mod(x,10)
  +a = U32.to_nat(r)
  +b = U32.to_nat(x)
  +tail = Nat.mul(10n,U32.to_nat(q))
  +z = Equal.trans(Nat,tail,Nat.mul(10n,0n),0n,Equal.cong(Nat,Nat,n => Nat.mul(10n,n),U32.to_nat(q),0n,M.zero.eq(q,e)),{==})
  +v = Equal.trans(Nat,a,Nat.add(a,0n),b,Equal.sym(Nat,Nat.add(a,0n),a,N.add_zero(a)),
    Equal.trans(Nat,Nat.add(a,0n),Nat.add(a,tail),b,Equal.cong(Nat,Nat,n => Nat.add(a,n),0n,tail,Equal.sym(Nat,tail,0n,z)),A.peel(x,10,10n,{==},{==})))
  %Equal.sym(Nat,a,b,v) : N.lt(0n,_)
  h

def Output(z: Bool,+out: String,+s: String) -> Data:
  match z:
    case True{}: {out == s : String}
    case False{}: First(out)

def after(z: Bool,+x: U32,+out: String,+s: String,e: {U32.is_zero(U32.div(x,10)) == z : Bool},
  pos: N.lt(0n,U32.to_nat(x)),h: Output(z,out,SCon{B.Mag.dig(U32.mod(x,10)),s})) -> First(out):
  match z:
    case False{}: h
    case True{}:
      %Equal.sym(String,out,SCon{B.Mag.dig(U32.mod(x,10)),s},h) : First(_)
      digit(U32.mod(x,10),s,R.remainder(x,10,10n,{==},{==}),last(x,e,pos))

def go.case(z: Bool,+x: U32,+g: Nat,+extra: Nat,+s: String,e: {U32.is_zero(x) == z : Bool},
  h: Output(U32.is_zero(U32.div(x,10)),U32.show.go(Nat.add(g,extra),U32.div(x,10),SCon{B.Mag.dig(U32.mod(x,10)),s}),SCon{B.Mag.dig(U32.mod(x,10)),s})) ->
  Output(z,U32.show.fin(Nat.add(g,extra),s,x,z),s):
  match z:
    case True{}: {==}
    case False{}:
      after(U32.is_zero(U32.div(x,10)),x,U32.show.go(Nat.add(g,extra),U32.div(x,10),SCon{B.Mag.dig(U32.mod(x,10)),s}),s,{==},Norm.nonzero(x,e),h)

def go.zero(z: Bool,+x: U32,+extra: Nat,+s: String,e: {U32.is_zero(x) == z : Bool},hz: {U32.is_zero(x) == True{} : Bool}) ->
  Output(z,U32.show.go(extra,x,s),s):
  match z:
    case True{}: Top.go.stop(extra,x,s,hz)
    case False{}: Empty.absurd(First(U32.show.go(extra,x,s)),Norm.contradiction(Equal.trans(Bool,True{},U32.is_zero(x),False{},Equal.sym(Bool,U32.is_zero(x),True{},hz),e)))

def go(f: Nat,+x: U32,+extra: Nat,+s: String,h: Top.countdown(f,x)) -> Output(U32.is_zero(x),U32.show.go(Nat.add(f,extra),x,s),s):
  match f:
    case 0n: go.zero(U32.is_zero(x),x,extra,s,{==},h)
    case 1n+ +g:
      go.case(U32.is_zero(x),x,g,extra,s,{==},go(g,U32.div(x,10),extra,SCon{B.Mag.dig(U32.mod(x,10)),s},h))

def first.when(z: Bool,+s: String,+out: String,e: {z == False{} : Bool},h: Output(z,out,s)) -> First(out):
  match z:
    case False{}: h
    case True{}: Empty.absurd(First(out),Norm.contradiction(e))

def u32(+x: U32,h: N.lt(U32.to_nat(x),10000n),p: N.lt(0n,U32.to_nat(x))) -> First(U32.show(x)):
  +run = U32.show.go(10n,x,SNil{})
  +z = U32.is_zero(x)
  +nz = Top.nonzero.flag(x,p)
  %Equal.sym(Bool,z,False{},nz) : First(U32.show.if(x,_))
  first.when(z,SNil{},run,nz,go(4n,x,6n,SNil{},Top.countdown4(x,h)))

def mag(+tail: M.Limbs,+x: U32,+s: String,d: M.digits(10000,x <> tail),top: M.top.ok(x <> tail)) ->
  First(B.Mag.show(x <> tail,s)):
  match tail:
    case Nil{}:
      (hd,_) = d
      %Top.render(U32.is_zero(x),x,s) : First(_)
      prefix(U32.show(x),s,u32(x,hd,top))
    case +y <> +t:
      (_,ds) = d
      mag(t,y,B.Mag.d4(x,s),ds,top)
