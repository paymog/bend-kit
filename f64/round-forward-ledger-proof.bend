import Base
import ./f64.bend as F
import ./decimal-quotient-word-proof.bend as W
import ./decimal-norm-exponent-proof.bend as Exp
import ./decimal-reader-under-ratio-proof.bend as Under
import ./decimal-reader-left-bound-proof.bend as Shift
import ./decimal-reader-round-cell-proof.bend as Replay
import ./round-forward-left-proof.bend as Left
import ./decimal-reader-left-wide-proof.bend as Wide
import ./round-forward-right-proof.bend as Right
import ./decimal-estimate-room-proof.bend as Pow
import ./decimal-fast-floor-proof.bend as Strict
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Exact(+num: Nat,+divisor: Nat,+exp: Nat,+C: Nat,+D: Nat,+bias: Nat) -> Data:
  {Nat.mul(Nat.mul(num,L.pow2(exp)),D) == Nat.mul(C,Nat.mul(divisor,L.pow2(bias))) : Nat}

def left_ratio(+n: Nat,+x: Nat,+out: Nat,+k: Nat,+C: Nat,+D: Nat,+bias: Nat,
    align: {Nat.add(out,k) == x : Nat},source: Exact(n,1n,x,C,D,bias)) -> Exact(Nat.mul(n,L.pow2(k)),1n,out,C,D,bias):
  +P = L.pow2(k)
  +Q = L.pow2(out)
  +X = L.pow2(x)
  +a = Nat.mul(P,Q)
  +good = Equal.trans(Nat,a,Nat.mul(Q,P),X,N.mul_comm(P,Q),Pow.split_power(out,k,x,align))
  +b = Nat.mul(Nat.mul(n,X),D)
  +c = Nat.mul(Nat.mul(n,a),D)
  +d = Nat.mul(C,Nat.mul(1n,L.pow2(bias)))
  Equal.trans(Nat,Nat.mul(Nat.mul(Nat.mul(n,P),Q),D),c,d,
    Equal.cong(Nat,Nat,t => Nat.mul(t,D),Nat.mul(Nat.mul(n,P),Q),Nat.mul(n,a),N.mul_assoc(n,P,Q)),
    Equal.trans(Nat,c,b,d,Equal.cong(Nat,Nat,t => Nat.mul(Nat.mul(n,t),D),a,X,good),source))

def source_zero(+n: Nat) -> {Nat.add(Nat.mul(n,1n),0n) == n : Nat}:
  Equal.trans(Nat,Nat.add(Nat.mul(n,1n),0n),Nat.mul(n,1n),n,N.add_zero(Nat.mul(n,1n)),N.mul_one(n))

def rank_at(+n: Nat,+p: Nat,+d: Nat,+e: Nat,+C: Nat,+D: Nat,+bias: Nat,eq: {p == n : Nat},proof: Exact(n,d,e,C,D,bias)) -> Exact(p,d,e,C,D,bias):
  +x = L.pow2(e)
  Equal.trans(Nat,Nat.mul(Nat.mul(p,x),D),Nat.mul(Nat.mul(n,x),D),Nat.mul(C,Nat.mul(d,L.pow2(bias))),
    Equal.cong(Nat,Nat,k => Nat.mul(Nat.mul(k,x),D),p,n,eq),proof)

type Normalized<-base: Nat,-limit: Nat,-s: U32,-source: F.F64,-C: Nat,-D: Nat,-bias: Nat> is Type:
  RoundedInput{e: U32,w: F.W4,d: Nat,r: Nat,sticky: Bool,
    exponent_floor: N.le(4097n,U32.to_nat(e)),exponent_room: N.lt(1n+U32.to_nat(e),base),
    exact: Exact(Replay.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),
    low: Left.Lower<e,W.rank(w,base)>,high: N.lt(W.rank(w,base),limit),
    pos: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    step: {source == F.round.go(s,e,w,sticky) : F.F64}}
  Flushed{num: Nat,den: Nat,exact: Exact(num,den,U32.to_nat(4097),C,D,bias),pos: N.lt(0n,den),fit: N.lt(num,den),
    step: {source == F.F64.zero.sign(s) : F.F64}}

def from_left(+base: Nat,+lim: Nat,+cap: Nat,+s: U32,+source: F.F64,+e: U32,+w: F.W4,+C: Nat,+D: Nat,+bias: Nat,
    bound: {Nat.mul(lim,Wide.cube(base)) == cap : Nat},room: N.lt(1n+U32.to_nat(e),base),cross: Exact(W.rank(w,base),1n,U32.to_nat(e),C,D,bias),
    move: Left.Placed<base,lim,s,source,e,w,False{}>) -> Normalized<base,cap,s,source,C,D,bias>:
  Left.Placed{+out,+k,exp,shift,low,step} = move
  (floor,+ledger) = exp
  Shift.Shifted{rank,high} = shift
  +q = F.W4.shl(w,k)
  +z = W.rank(q,base)
  +u = Nat.mul(W.rank(w,base),L.pow2(U32.to_nat(k)))
  +sh = Equal.trans(Nat,Replay.source(base,q,1n,0n),z,u,source_zero(z),rank)
  +proof : Exact(Replay.source(base,q,1n,0n),1n,U32.to_nat(out),C,D,bias) = (%Equal.sym(Nat,Replay.source(base,q,1n,0n),u,sh) : Exact(_,1n,U32.to_nat(out),C,D,bias);
    left_ratio(W.rank(w,base),U32.to_nat(e),U32.to_nat(out),U32.to_nat(k),C,D,bias,ledger,cross))
  +x = U32.to_nat(out)
  +sum = Nat.add(x,U32.to_nat(k))
  +le : N.le(x,U32.to_nat(e)) = (%ledger : N.le(x,_); N.le_add_right(x,U32.to_nat(k)))
  +safe = N.lt_of_le_of_lt(1n+x,1n+U32.to_nat(e),base,le,room)
  RoundedInput{out,q,1n,0n,False{},floor,safe,proof,low,Strict.lt_right_at(z,Nat.mul(lim,Wide.cube(base)),cap,bound,high),{==},{==},{==},step}

def from_right(+base: Nat,+lim: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+C: Nat,+D: Nat,+bias: Nat,
    lower: N.le(4097n,U32.to_nat(e)),cross: Exact(Replay.source(base,w,d,r),d,U32.to_nat(e),C,D,bias),
    move: Right.Rounded<base,lim,s,e,w,sticky,d,r>) -> Normalized<base,lim,s,F.under(s,e,w,sticky),C,D,bias>:
  Right.Rounded{+out,+q,+lost,+den,+rem,+k,+exp,scale,room,balance,loss,fit,pos,lo,hi,step} = move
  +x = U32.to_nat(e)
  +z = U32.to_nat(out)
  +p = Replay.source(base,w,d,r)
  +g = Nat.mul(L.pow2(k),d)
  +floor : N.le(4097n,z) = (%Equal.sym(Nat,z,Nat.add(x,k),exp) : N.le(4097n,_);
    N.le_trans(4097n,x,Nat.add(x,k),lower,N.le_add_right(x,k)))
  +result = Under.preserve(x,k,z,p,d,C,D,bias,Equal.sym(Nat,z,Nat.add(x,k),exp),cross)
  +proof : Exact(Replay.source(base,q,den,rem),den,z,C,D,bias) = (%Equal.sym(Nat,den,g,scale) : Exact(Replay.source(base,q,den,rem),_,z,C,D,bias);
    %Equal.sym(Nat,Replay.source(base,q,den,rem),p,balance) : Exact(_,g,z,C,D,bias);
    result)
  RoundedInput{out,q,den,rem,Bool.or(sticky,lost),floor,room,proof,Left.Normal{lo},hi,pos,fit,loss,step}
