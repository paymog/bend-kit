import Base
import ./text.bend as T
import ./myers-move-measure-proof.bend as M
import bend-mathlib@0.8.0.0/nat.bend as N

type Measure<-ms: M.Moves(),-n: Nat,-m: Nat,-z: Nat> is Data:
  Measure{old: {M.count(M.old(),ms) == n : Nat},new: {M.count(M.new(),ms) == m : Nat},price: {M.count(M.price(),ms) == z : Nat}}

def repeat_zero(k: Nat) -> {M.repeat(0n,k) == 0n : Nat}:
  match k:
    case 0n: {==}
    case 1n+t: repeat_zero(t)

def repeat_one(k: Nat) -> {M.repeat(1n,k) == k : Nat}:
  match k:
    case 0n: {==}
    case 1n+ +t: Equal.cong(Nat,Nat,v => 1n+v,M.repeat(1n,t),t,repeat_one(t))

def zero(+w: M.Weights,+m: T.Move,+k: Nat,e: {M.weight(w,m) == 0n : Nat}) -> {M.count(w,List.replicate(T.Move,k,m)) == 0n : Nat}:
  +t = M.weight(w,m)
  Equal.trans(Nat,M.count(w,List.replicate(T.Move,k,m)),M.repeat(t,k),0n,M.replicate(w,m,k),
    (%Equal.sym(Nat,t,0n,e) : {M.repeat(_,k) == 0n : Nat}; repeat_zero(k)))

def one(+w: M.Weights,+m: T.Move,+k: Nat,e: {M.weight(w,m) == 1n : Nat}) -> {M.count(w,List.replicate(T.Move,k,m)) == k : Nat}:
  +t = M.weight(w,m)
  Equal.trans(Nat,M.count(w,List.replicate(T.Move,k,m)),M.repeat(t,k),k,M.replicate(w,m,k),
    (%Equal.sym(Nat,t,1n,e) : {M.repeat(_,k) == k : Nat}; repeat_one(k)))

def same(+n: Nat) -> Measure<List.replicate(T.Move,n,T.MSame{}),n,n,0n>:
  Measure{one(M.old(),T.MSame{},n,{==}),one(M.new(),T.MSame{},n,{==}),zero(M.price(),T.MSame{},n,{==})}

def append_dim(+w: M.Weights,+xs: M.Moves(),+ys: M.Moves(),+x: Nat,+y: Nat,
  ex: {M.count(w,xs) == x : Nat},ey: {M.count(w,ys) == y : Nat}) -> {M.count(w,List.append(&2,T.Move,xs,ys)) == Nat.add(x,y) : Nat}:
  %ex : {M.count(w,List.append(&2,T.Move,xs,ys)) == Nat.add(_,y) : Nat}
  %ey : {M.count(w,List.append(&2,T.Move,xs,ys)) == Nat.add(M.count(w,xs),_) : Nat}
  M.append(w,xs,ys)

def append(+xs: M.Moves(),+ys: M.Moves(),+n: Nat,+m: Nat,+u: Nat,+v: Nat,+x: Nat,+y: Nat,
  ax: Measure<xs,n,m,x>,ay: Measure<ys,u,v,y>) -> Measure<List.append(&2,T.Move,xs,ys),Nat.add(n,u),Nat.add(m,v),Nat.add(x,y)>:
  Measure{ea,eb,ec} = ax
  Measure{ed,ee,ef} = ay
  Measure{append_dim(M.old(),xs,ys,n,u,ea,ed),append_dim(M.new(),xs,ys,m,v,eb,ee),append_dim(M.price(),xs,ys,x,y,ec,ef)}

def changes(+d: U32,+i: U32) -> Measure<T.changes(d,i),U32.to_nat(d),U32.to_nat(i),Nat.add(U32.to_nat(d),U32.to_nat(i))>:
  +x = U32.to_nat(d)
  +y = U32.to_nat(i)
  +a = List.replicate(T.Move,x,T.MDel{})
  +b = List.replicate(T.Move,y,T.MIns{})
  Measure{(%N.add_zero(x) : {M.count(M.old(),T.changes(d,i)) == _ : Nat}; append_dim(M.old(),a,b,x,0n,one(M.old(),T.MDel{},x,{==}),zero(M.old(),T.MIns{},y,{==}))),
    append_dim(M.new(),a,b,0n,y,zero(M.new(),T.MDel{},x,{==}),one(M.new(),T.MIns{},y,{==})),
    append_dim(M.price(),a,b,x,y,one(M.price(),T.MDel{},x,{==}),one(M.price(),T.MIns{},y,{==}))}
