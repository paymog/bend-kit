import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import bend-mathlib@0.8.0.0/nat.bend as N

# Neg stores the predecessor of the magnitude, so zero has one representation.
type Int is Data:
  Pos{n: Nat}
  Neg{n: Nat}

def signed(s: Bool,n: Nat) -> Int:
  match s n:
    case False{} a: Pos{a}
    case True{} 0n: Pos{0n}
    case True{} 1n+p: Neg{p}

def to_int(+r: Nat,a: B.BigInt) -> Int:
  B.BigInt{s,xs} = a
  signed(s,M.value(r,xs))

def diff.pick(p: Nat,n: Nat) -> Int:
  match n:
    case 0n: Pos{p}
    case 1n+k: Neg{k}

def diff(+p: Nat,+n: Nat) -> Int:
  diff.pick(Nat.sub(p,n),Nat.sub(n,p))

def add(a: Int,b: Int) -> Int:
  match a b:
    case Pos{x} Pos{y}: Pos{Nat.add(x,y)}
    case Neg{x} Neg{y}: signed(True{},Nat.add(1n+x,1n+y))
    case Pos{x} Neg{y}: diff(x,1n+y)
    case Neg{x} Pos{y}: diff(y,1n+x)

def neg(a: Int) -> Int:
  match a:
    case Pos{x}: signed(True{},x)
    case Neg{x}: Pos{1n+x}

def sub(a: Int,b: Int) -> Int: add(a,neg(b))

def diff.keep(+n: Nat) -> {diff.pick(0n,n) == signed(True{},n) : Int}:
  match n:
    case 0n: {==}
    case 1n+p: {==}

def diff.le(+p: Nat,+n: Nat,h: N.le(p,n)) -> {diff(p,n) == signed(True{},Nat.sub(n,p)) : Int}:
  %Equal.sym(Nat,Nat.sub(p,n),0n,N.sub_eq_zero_of_le(p,n,h)) : {diff.pick(_,Nat.sub(n,p)) == signed(True{},Nat.sub(n,p)) : Int}
  diff.keep(Nat.sub(n,p))

def diff.ge(+p: Nat,+n: Nat,h: N.le(n,p)) -> {diff(p,n) == signed(False{},Nat.sub(p,n)) : Int}:
  %Equal.sym(Nat,Nat.sub(n,p),0n,N.sub_eq_zero_of_le(n,p,h)) : {diff.pick(Nat.sub(p,n),_) == signed(False{},Nat.sub(p,n)) : Int}
  {==}

def diff.self(+a: Nat) -> {diff(a,a) == Pos{0n} : Int}:
  %Equal.sym(Nat,Nat.sub(a,a),0n,N.sub_self(a)) : {diff.pick(_,_) == Pos{0n} : Int}
  {==}

def zero_add(+a: Nat) -> {diff(0n,a) == signed(True{},a) : Int}:
  Equal.trans(Int,diff(0n,a),signed(True{},Nat.sub(a,0n)),signed(True{},a),diff.le(0n,a,N.zero_le(a)),
    Equal.cong(Nat,Int,n => signed(True{},n),Nat.sub(a,0n),a,N.sub_zero(a)))

def diff_zero(+a: Nat) -> {diff(a,0n) == signed(False{},a) : Int}:
  Equal.trans(Int,diff(a,0n),signed(False{},Nat.sub(a,0n)),signed(False{},a),diff.ge(a,0n,N.zero_le(a)),
    Equal.cong(Nat,Int,n => signed(False{},n),Nat.sub(a,0n),a,N.sub_zero(a)))

def same(s: Bool,+a: Nat,+b: Nat) -> {add(signed(s,a),signed(s,b)) == signed(s,Nat.add(a,b)) : Int}:
  match s a b:
    case False{} x y: {==}
    case True{} 0n 0n: {==}
    case True{} 0n 1n+y:
      %Equal.sym(Nat,Nat.add(0n,1n+y),1n+y,N.zero_add(1n+y)) : {diff(0n,1n+y) == signed(True{},_) : Int}
      zero_add(1n+y)
    case True{} 1n+x 0n:
      %Equal.sym(Nat,Nat.add(1n+x,0n),1n+x,N.add_zero(1n+x)) : {diff(0n,1n+x) == signed(True{},_) : Int}
      zero_add(1n+x)
    case True{} 1n+x 1n+y: {==}

def mixed_left(+p: Nat,+n: Nat) -> {add(signed(False{},p),signed(True{},n)) == diff(p,n) : Int}:
  match n:
    case 0n:
      Equal.trans(Int,Pos{Nat.add(p,0n)},Pos{p},diff(p,0n),Equal.cong(Nat,Int,v => Pos{v},Nat.add(p,0n),p,N.add_zero(p)),
        Equal.sym(Int,diff(p,0n),Pos{p},diff_zero(p)))
    case 1n+k: {==}

def mixed_right(+n: Nat,+p: Nat) -> {add(signed(True{},n),signed(False{},p)) == diff(p,n) : Int}:
  match n:
    case 0n:
      Equal.trans(Int,Pos{Nat.add(0n,p)},Pos{p},diff(p,0n),Equal.cong(Nat,Int,v => Pos{v},Nat.add(0n,p),p,N.zero_add(p)),
        Equal.sym(Int,diff(p,0n),Pos{p},diff_zero(p)))
    case 1n+k: {==}

def neg.signed(+s: Bool,+n: Nat) -> {neg(signed(s,n)) == signed(Bool.not(s),n) : Int}:
  match s n:
    case False{} a: {==}
    case True{} 0n: {==}
    case True{} 1n+p: {==}

def mk(+r: Nat,+s: Bool,+x: M.Limbs) -> {to_int(r,B.BigInt.mk(s,x)) == signed(s,M.value(r,x)) : Int}:
  match s x:
    case True{} Nil{}: {==}
    case False{} Nil{}: {==}
    case v y <> t: {==}

def neg.runtime(+r: Nat,+x: B.BigInt) -> {to_int(r,B.BigInt.neg(x)) == neg(to_int(r,x)) : Int}:
  match x:
    case B.BigInt{+s,+xs}:
      +n = M.value(r,xs)
      Equal.trans(Int,to_int(r,B.BigInt.mk(Bool.not(s),xs)),signed(Bool.not(s),n),neg(signed(s,n)),mk(r,Bool.not(s),xs),
        Equal.sym(Int,neg(signed(s,n)),signed(Bool.not(s),n),neg.signed(s,n)))

def mul(a: Int,b: Int) -> Int:
  match a b:
    case Pos{x} Pos{y}: Pos{Nat.mul(x,y)}
    case Pos{x} Neg{y}: signed(True{},Nat.mul(x,1n+y))
    case Neg{x} Pos{y}: signed(True{},Nat.mul(1n+x,y))
    case Neg{x} Neg{y}: Pos{Nat.mul(1n+x,1n+y)}

def nil.product(+x: Nat) -> {signed(True{},Nat.mul(x,0n)) == Pos{Nat.mul(x,0n)} : Int}:
  %Equal.sym(Nat,Nat.mul(x,0n),0n,N.mul_zero(x)) : {signed(True{},_) == Pos{_} : Int}
  {==}

def mul.signed(sa: Bool,sb: Bool,+x: Nat,+y: Nat) ->
  {mul(signed(sa,x),signed(sb,y)) == signed(Bool.xor(sa,sb),Nat.mul(x,y)) : Int}:
  match sa sb x y:
    case False{} False{} a b: {==}
    case True{} False{} 0n b: {==}
    case True{} False{} 1n+a b: {==}
    case False{} True{} a 0n: Equal.sym(Int,signed(True{},Nat.mul(a,0n)),Pos{Nat.mul(a,0n)},nil.product(a))
    case False{} True{} a 1n+b: {==}
    case True{} True{} 0n 0n: {==}
    case True{} True{} 0n 1n+b: {==}
    case True{} True{} 1n+a 0n: nil.product(1n+a)
    case True{} True{} 1n+a 1n+b: {==}
