import Base
import ./f64.bend as F
import ./decimal-cache-product-interval-proof.bend as Order
import ./decimal-quotient-word-proof.bend as Q
import ./sqrt-loop-result-proof.bend as Result
import ./sqrt-loop-ledger-proof.bend as Ledger
import ./sqrt-loop-proof.bend as Loop
import ./sqrt-restoring-math-proof.bend as Root
import ./sqrt-stream-shift-proof.bend as Stream
import ./sqrt-restoring-trial-proof.bend as Trial
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scaled_rank(n: Nat,+x: Nat) -> {Ledger.scaled(n,x) == Nat.mul(L.pow2(Nat.double(n)),x) : Nat}:
  match n:
    case 0n: Equal.sym(Nat,Nat.mul(1n,x),x,N.one_mul(x))
    case 1n+ +p:
      +a = L.pow2(Nat.double(p))
      +u = Nat.mul(a,Root.quad(x))
      +v = Root.quad(Nat.mul(a,x))
      +goal = Nat.mul(Root.quad(a),x)
      +first = Equal.trans(Nat,u,Nat.double(Nat.mul(a,Nat.double(x))),v,Root.right_double(a,Nat.double(x)),
        Equal.cong(Nat,Nat,Nat.double,Nat.mul(a,Nat.double(x)),Nat.double(Nat.mul(a,x)),Root.right_double(a,x)))
      Equal.trans(Nat,Ledger.scaled(p,Root.quad(x)),u,goal,scaled_rank(p,Root.quad(x)),
        Equal.trans(Nat,u,v,goal,first,Equal.sym(Nat,goal,v,Ledger.quad_mul(a,x))))

def width_rank(n: Nat,+k: Nat) -> {Ledger.width(n,L.pow2(k)) == L.pow2(Nat.add(n,k)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      +a : Nat = Nat.add(p,1n+k)
      +b : Nat = Nat.add(1n+p,k)
      Equal.trans(Nat,Ledger.width(p,L.pow2(1n+k)),L.pow2(a),L.pow2(b),width_rank(p,1n+k),
        Equal.cong(Nat,Nat,L.pow2,a,b,N.add_succ(p,k)))

def start() -> F.SqrtStep: F.SqrtStep{F.W2{0,0},F.W2{0,0}}

def initial(+base: Nat) -> Trial.State(base,0n,start()):
  ({==},{==})

def power_room(+steps: Nat,+base: Nat,+half: Nat,+width: Nat,+radix: Nat,
    count: {Nat.add(steps,2n) == width : Nat},power: {L.pow2(radix) == Nat.mul(half,base) : Nat},
    limit: N.lt(width,radix)) -> N.le(Ledger.width(steps,Root.quad(1n)),Nat.mul(half,base)):
  +p = Ledger.width(steps,Root.quad(1n))
  +a = L.pow2(width)
  +b = L.pow2(radix)
  +w = Equal.trans(Nat,p,L.pow2(Nat.add(steps,2n)),a,width_rank(steps,2n),
    Equal.cong(Nat,Nat,L.pow2,Nat.add(steps,2n),width,count))
  Order.le_left_at(p,a,Nat.mul(half,base),w,
    Order.le_right_at(a,b,Nat.mul(half,base),power,N.le_of_lt(a,b,Field.pow2_lt(width,radix,limit))))

def at(+steps: Nat,+base: Nat,+half: Nat,+e: U32,+w: F.W4,+n: Nat,+word: {L.pow2(32n) == base : Nat},+halfword: {L.pow2(31n) == half : Nat},
    pos: N.lt(0n,Stream.capacity(base)),room: N.le(Ledger.width(steps,Root.quad(1n)),Nat.mul(half,base)),
    scale: {Nat.mul(L.pow2(Nat.double(steps)),Q.rank(w,base)) == Nat.mul(n,Stream.capacity(base)) : Nat}) ->
    Result.Projected<base,e,n,F.sqrt.go(steps,w,start(),e)>:
  +rank = Q.rank(w,base)
  +target = Nat.mul(n,Stream.capacity(base))
  +fuel = Equal.trans(Nat,Ledger.scaled(steps,rank),Nat.mul(L.pow2(Nat.double(steps)),rank),target,scaled_rank(steps,rank),scale)
  Result.project(base,e,n,F.sqrt.go(steps,w,start(),e),word,pos,
    Loop.exact(steps,base,half,1n,w,start(),e,0n,target,word,halfword,{==},room,fuel,initial(base)))
