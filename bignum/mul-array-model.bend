import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./limb-array-proof.bend as A
import bend-mathlib@0.8.0.0/nat.bend as N

def row(xs: M.Limbs,+ys: M.Limbs,+m: U32,c: U32) -> M.Limbs:
  match xs:
    case Nil{}: [c]
    case x <> t:
      +w = (x * m + A.head(ys) + c : U32)
      (w % 10000 : U32) <> row(t,A.tail(ys),m,(w / 10000 : U32))

def rows(xs: M.Limbs,+b: M.Limbs,ys: M.Limbs) -> M.Limbs:
  match xs:
    case Nil{}: ys
    case x <> t:
      +r = row(b,ys,x,0)
      A.head(r) <> rows(t,b,A.tail(r))

def product(a: M.Limbs,+b: M.Limbs) -> M.Limbs:
  rows(a,b,B.Mag.zeros(B.Mag.len(b),Nil{}))

def row.split(+xs: M.Limbs,+ys: M.Limbs,+m: U32,+c: U32) ->
  {A.head(row(xs,ys,m,c)) <> A.tail(row(xs,ys,m,c)) == row(xs,ys,m,c) : M.Limbs}:
  match xs:
    case Nil{}: {==}
    case x <> t: {==}

def row.len(+xs: M.Limbs,+ys: M.Limbs,+m: U32,+c: U32) ->
  {B.Mag.len(row(xs,ys,m,c)) == 1n+B.Mag.len(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case +x <> +t:
      +k = ((x * m + A.head(ys) + c) / 10000 : U32)
      Equal.cong(Nat,Nat,n => 1n+n,B.Mag.len(row(t,A.tail(ys),m,k)),1n+B.Mag.len(t),row.len(t,A.tail(ys),m,k))

def tail.len(+xs: M.Limbs,+ys: M.Limbs,+m: U32,+c: U32) ->
  {B.Mag.len(A.tail(row(xs,ys,m,c))) == B.Mag.len(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case +x <> +t: row.len(t,A.tail(ys),m,((x * m + A.head(ys) + c) / 10000 : U32))

def zeros.len(n: Nat) -> {B.Mag.len(B.Mag.zeros(n,Nil{})) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p: Equal.cong(Nat,Nat,v => 1n+v,B.Mag.len(B.Mag.zeros(p,Nil{})),p,zeros.len(p))

def rows.len(+a: M.Limbs,+b: M.Limbs,+ys: M.Limbs,e: {B.Mag.len(ys) == B.Mag.len(b) : Nat}) ->
  {B.Mag.len(rows(a,b,ys)) == Nat.add(B.Mag.len(a),B.Mag.len(b)) : Nat}:
  match a:
    case Nil{}: e
    case +x <> +t:
      +z = A.tail(row(b,ys,x,0))
      Equal.cong(Nat,Nat,n => 1n+n,B.Mag.len(rows(t,b,z)),Nat.add(B.Mag.len(t),B.Mag.len(b)),rows.len(t,b,z,tail.len(b,ys,x,0)))

def mismatch(+n: Nat,e: {0n == 1n+n : Nat}) -> Empty:
  N.lt_zero(0n)((%Equal.sym(Nat,0n,1n+n,e) : N.lt(0n,_); {==}))
