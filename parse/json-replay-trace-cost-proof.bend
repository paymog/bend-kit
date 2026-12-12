import Base
import ./json-packed-string-trace-proof.bend as Trace
import ./json-replay-progress-proof.bend as Ledger
import ./json-quote-packed-lookahead-proof.bend as Wire
import ../json/scan-proof.bend as Scan
import bend-mathlib@0.8.0.0/nat.bend as N

def add(+rs: List<&2,Trace.Run>,+f: Nat) -> {Trace.fuel(rs,f) == Nat.add(Trace.fuel(rs,0n),f) : Nat}:
  match rs:
    case Nil{}: {==}
    case Con{_,+tail}:
      Equal.cong(Nat,Nat,x => 1n+x,Trace.fuel(tail,f),Nat.add(Trace.fuel(tail,0n),f),add(tail,f))

def quote(+rs: List<&2,Trace.Run>,+f: Nat) -> {1n+Trace.fuel(rs,f) == Nat.add(1n+Trace.fuel(rs,0n),f) : Nat}:
  Equal.cong(Nat,Nat,x => 1n+x,Trace.fuel(rs,f),Nat.add(Trace.fuel(rs,0n),f),add(rs,f))

def key(+rs: List<&2,Trace.Run>,+f: Nat) -> {1n+Trace.fuel(rs,1n+f) == Nat.add(2n+Trace.fuel(rs,0n),f) : Nat}:
  +n = Trace.fuel(rs,0n)
  +roll = Equal.cong(Nat,Nat,x => 1n+x,Trace.fuel(rs,1n+f),Nat.add(n,1n+f),add(rs,1n+f))
  Equal.trans(Nat,1n+Trace.fuel(rs,1n+f),1n+Nat.add(n,1n+f),Nat.add(2n+n,f),roll,
    Equal.cong(Nat,Nat,x => 1n+x,Nat.add(n,1n+f),1n+Nat.add(n,f),N.add_succ(n,f)))

def wire_min(rs: List<&2,Trace.Run>,+plain: List<&2,U32>,+tail: List<&2,U32>) ->
    N.le(Nat.add(Trace.fuel(rs,0n),Scan.len(tail)),Scan.len(Trace.wire(rs,plain,tail))):
  match rs:
    case Nil{}: Trace.len_suffix(plain,34 <> tail)
    case Con{Trace.Run{+p,+c,+w,_},+rest}:
      +r = Trace.wire(rest,plain,tail)
      +u : List<&2,U32> = c <> List.append(&2,U32,w,r)
      +min = Nat.add(Trace.fuel(rest,0n),Scan.len(tail))
      +a = Scan.len(r)
      +b = Scan.len(List.append(&2,U32,w,r))
      +n = Scan.len(List.append(&2,U32,p,u))
      +more = N.le_trans(min,a,b,wire_min(rest,plain,tail),Trace.len_suffix(w,r))
      N.le_trans(1n+min,1n+b,n,N.succ_le_succ(min,b,more),Trace.len_suffix(p,u))

def key_min(+rs: List<&2,Trace.Run>,+plain: List<&2,U32>,+pre: List<&2,U32>,+post: List<&2,U32>,+tail: List<&2,U32>) ->
    N.le(Nat.add(2n+Trace.fuel(rs,0n),Scan.len(tail)),Scan.len(List.append(&2,U32,pre,34 <> Trace.wire(rs,plain,List.append(&2,U32,post,58 <> tail))))):
  +n = Scan.len(tail)
  +k = Trace.fuel(rs,0n)
  +r = List.append(&2,U32,post,58 <> tail)
  +w = Trace.wire(rs,plain,r)
  +c = Scan.len(r)
  +width = Scan.len(w)
  +b : N.le(1n+Nat.add(k,n),Nat.add(k,c)) =
    (%N.add_succ(k,n) : N.le(_,Nat.add(k,c));
      N.add_le_add_left(1n+n,c,k,Trace.len_suffix(post,58 <> tail)))
  +m = N.le_trans(1n+Nat.add(k,n),Nat.add(k,c),width,b,wire_min(rs,plain,r))
  N.le_trans(2n+Nat.add(k,n),1n+width,Scan.len(List.append(&2,U32,pre,34 <> w)),
    N.succ_le_succ(1n+Nat.add(k,n),width,m),Trace.len_suffix(pre,34 <> w))

def cancel(+a: Nat,+b: Nat,+t: Nat,bound: N.le(Nat.add(a,t),Nat.add(b,t))) -> N.le(a,b):
  %N.add_sub_cancel(a,t) : N.le(_,b)
  %N.add_sub_cancel(b,t) : N.le(Nat.sub(Nat.add(a,t),t),_)
  N.sub_le_sub_right(Nat.add(a,t),Nat.add(b,t),bound,t)

def charge(+p: String,+s: String,+k: Nat,whole: N.le(Nat.add(k,Scan.len(Wire.bytes(s))),Scan.len(Wire.bytes(p ++ s)))) -> N.le(k,Scan.len(Wire.bytes(p))):
  +n = Scan.len(Wire.bytes(s))
  +b = Scan.len(Wire.bytes(p))
  cancel(k,b,n,(%Ledger.byte_append(p,s) : N.le(Nat.add(k,n),_); whole))

def leading_min(+rs: List<&2,Trace.Run>,+plain: List<&2,U32>,+pre: List<&2,U32>,+tail: List<&2,U32>) ->
    N.le(Nat.add(1n+Trace.fuel(rs,0n),Scan.len(tail)),Scan.len(List.append(&2,U32,pre,34 <> Trace.wire(rs,plain,tail)))):
  +min = Nat.add(Trace.fuel(rs,0n),Scan.len(tail))
  +end = Trace.wire(rs,plain,tail)
  +n = Scan.len(end)
  N.le_trans(1n+min,1n+n,Scan.len(List.append(&2,U32,pre,34 <> end)),N.succ_le_succ(min,n,wire_min(rs,plain,tail)),Trace.len_suffix(pre,34 <> end))

def credits(+n: Nat) -> N.le(n,Nat.mul(4n,n)):
  %N.add_zero(n) : N.le(_,Nat.mul(4n,n))
  N.mul_le_mul_right(1n,4n,n,{==})

def boost(+k: Nat,+n: Nat,fit: N.le(k,n)) -> N.le(k,Nat.mul(4n,n)):
  N.le_trans(k,n,Nat.mul(4n,n),fit,credits(n))
