import Base
import ./f32array.bend as A
import ./list-view-proof.bend as V
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def listed(+xs: List<&2,F32>,+n: Nat,e: {V.length(xs) == n : Nat}) ->
  {V.gather(V.Listed{xs},n,Nil{}) == xs : List<&2,F32>}:
  %e : {V.gather(V.Listed{xs},_,Nil{}) == xs : List<&2,F32>}
  Equal.trans(List<&2,F32>,V.gather(V.Listed{xs},V.length(xs),Nil{}),V.append(xs,Nil{}),xs,V.gather_list(xs,Nil{}),V.empty_tail(xs))

def append_assoc(+xs: List<&2,F32>,+ys: List<&2,F32>,+zs: List<&2,F32>) ->
  {V.append(V.append(xs,ys),zs) == V.append(xs,V.append(ys,zs)) : List<&2,F32>}:
  match xs:
    case Nil{}: {==}
    case Con{x,t}: V.prepend(x,V.append(V.append(t,ys),zs),V.append(t,V.append(ys,zs)),append_assoc(t,ys,zs))

def gather_shift(+xs: List<&2,A.Cell>,+d: Nat,n: Nat,+tail: List<&2,F32>) ->
  {V.gather(V.Packed{xs},Nat.add(d,n),tail) == V.gather(V.Packed{xs},d,V.gather(V.Window{xs,d},n,tail)) : List<&2,F32>}:
  match n:
    case 0n:
      %Equal.sym(Nat,Nat.add(d,0n),d,N.add_zero(d)) : {V.gather(V.Packed{xs},_,tail) == V.gather(V.Packed{xs},d,tail) : List<&2,F32>}
      {==}
    case 1n++p:
      +next : List<&2,F32> = Con{V.observe(V.Window{xs,d},p),tail}
      %P.add_succ(d,p) : {V.gather(V.Packed{xs},_,tail) == V.gather(V.Packed{xs},d,V.gather(V.Window{xs,d},p,next)) : List<&2,F32>}
      gather_shift(xs,d,p,next)

def gather_append(+a: V.Source,n: Nat,+xs: List<&2,F32>,+ys: List<&2,F32>) ->
  {V.gather(a,n,V.append(xs,ys)) == V.append(V.gather(a,n,xs),ys) : List<&2,F32>}:
  match n:
    case 0n: {==}
    case 1n++p: gather_append(a,p,Con{V.observe(a,p),xs},ys)
