import Base
import ./text.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

def Moves() -> Data: List<&2,T.Move>

type Weights is Data:
  Weights{same: Nat,del: Nat,ins: Nat}

def price() -> Weights: Weights{0n,1n,1n}
def old() -> Weights: Weights{1n,1n,0n}
def new() -> Weights: Weights{1n,0n,1n}

def weight(w: Weights,m: T.Move) -> Nat:
  match w m:
    case Weights{n,_,_} T.MSame{}: n
    case Weights{_,n,_} T.MDel{}: n
    case Weights{_,_,n} T.MIns{}: n

def count(+w: Weights,ms: Moves()) -> Nat:
  match ms:
    case Nil{}: 0n
    case Con{m,t}: Nat.add(weight(w,m),count(w,t))

def repeat(+w: Nat,n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+k: Nat.add(w,repeat(w,k))

def append(+w: Weights,a: Moves(),+b: Moves()) -> {count(w,List.append(&2,T.Move,a,b)) == Nat.add(count(w,a),count(w,b)) : Nat}:
  match a:
    case Nil{}: {==}
    case Con{+m,+t}:
      +p = weight(w,m)
      +x = count(w,t)
      +y = count(w,b)
      %Equal.sym(Nat,count(w,List.append(&2,T.Move,t,b)),Nat.add(x,y),append(w,t,b)) : {Nat.add(p,_) == Nat.add(Nat.add(p,x),y) : Nat}
      Equal.sym(Nat,Nat.add(Nat.add(p,x),y),Nat.add(p,Nat.add(x,y)),N.add_assoc(p,x,y))

def replicate(+w: Weights,+m: T.Move,n: Nat) -> {count(w,List.replicate(T.Move,n,m)) == repeat(weight(w,m),n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +k: Equal.cong(Nat,Nat,p => Nat.add(weight(w,m),p),count(w,List.replicate(T.Move,k,m)),repeat(weight(w,m),k),replicate(w,m,k))

def flush(+w: Weights,+d: Nat,+i: Nat,+ms: Moves()) ->
  {count(w,T.canon.flush(d,i,ms)) == Nat.add(repeat(weight(w,T.MDel{}),d),Nat.add(repeat(weight(w,T.MIns{}),i),count(w,ms))) : Nat}:
  +ds = List.replicate(T.Move,d,T.MDel{})
  +ins = List.replicate(T.Move,i,T.MIns{})
  +dr = repeat(weight(w,T.MDel{}),d)
  +ir = repeat(weight(w,T.MIns{}),i)
  +v = count(w,ms)
  %Equal.sym(Nat,count(w,T.canon.flush(d,i,ms)),Nat.add(count(w,ds),count(w,List.append(&2,T.Move,ins,ms))),append(w,ds,List.append(&2,T.Move,ins,ms))) : {_ == Nat.add(dr,Nat.add(ir,v)) : Nat}
  %Equal.sym(Nat,count(w,ds),dr,replicate(w,T.MDel{},d)) : {Nat.add(_,count(w,List.append(&2,T.Move,ins,ms))) == Nat.add(dr,Nat.add(ir,v)) : Nat}
  %Equal.sym(Nat,count(w,List.append(&2,T.Move,ins,ms)),Nat.add(count(w,ins),v),append(w,ins,ms)) : {Nat.add(dr,_) == Nat.add(dr,Nat.add(ir,v)) : Nat}
  %Equal.sym(Nat,count(w,ins),ir,replicate(w,T.MIns{},i)) : {Nat.add(dr,Nat.add(_,v)) == Nat.add(dr,Nat.add(ir,v)) : Nat}
  {==}

def swing(+x: Nat,+y: Nat,+z: Nat) -> {Nat.add(x,Nat.add(y,z)) == Nat.add(y,Nat.add(x,z)) : Nat}:
  %N.add_assoc(x,y,z) : {_ == Nat.add(y,Nat.add(x,z)) : Nat}
  %N.add_comm(y,x) : {Nat.add(_,z) == Nat.add(y,Nat.add(x,z)) : Nat}
  N.add_assoc(y,x,z)

def canon(+w: Weights,ms: Moves(),+d: Nat,+i: Nat) ->
  {count(w,T.canon(ms,d,i)) == Nat.add(repeat(weight(w,T.MDel{}),d),Nat.add(repeat(weight(w,T.MIns{}),i),count(w,ms))) : Nat}:
  match ms:
    case Nil{}: flush(w,d,i,Nil{})
    case Con{T.MSame{},+t}:
      +v = count(w,t)
      +m = weight(w,T.MSame{})
      +dp = repeat(weight(w,T.MDel{}),d)
      +ip = repeat(weight(w,T.MIns{}),i)
      +s : Moves() = T.MSame{} <> T.canon(t,0n,0n)
      %Equal.sym(Nat,count(w,T.canon.flush(d,i,s)),Nat.add(dp,Nat.add(ip,count(w,s))),flush(w,d,i,s)) : {_ == Nat.add(dp,Nat.add(ip,Nat.add(m,v))) : Nat}
      %Equal.sym(Nat,count(w,T.canon(t,0n,0n)),v,canon(w,t,0n,0n)) : {Nat.add(dp,Nat.add(ip,Nat.add(m,_))) == Nat.add(dp,Nat.add(ip,Nat.add(m,v))) : Nat}
      {==}
    case Con{T.MDel{},+t}:
      +dp = repeat(weight(w,T.MDel{}),d)
      +ip = repeat(weight(w,T.MIns{}),i)
      +w0 = weight(w,T.MDel{})
      +v = count(w,t)
      +got = count(w,T.canon(t,1n+d,i))
      %swing(w0,ip,v) : {got == Nat.add(dp,_) : Nat}
      %swing(w0,dp,Nat.add(ip,v)) : {got == _ : Nat}
      %N.add_assoc(w0,dp,Nat.add(ip,v)) : {got == _ : Nat}
      canon(w,t,1n+d,i)
    case Con{T.MIns{},+t}:
      +ip = repeat(weight(w,T.MIns{}),i)
      +w0 = weight(w,T.MIns{})
      +v = count(w,t)
      +got = count(w,T.canon(t,d,1n+i))
      %swing(w0,ip,v) : {got == Nat.add(repeat(weight(w,T.MDel{}),d),_) : Nat}
      %N.add_assoc(w0,ip,v) : {got == Nat.add(repeat(weight(w,T.MDel{}),d),_) : Nat}
      canon(w,t,d,1n+i)
