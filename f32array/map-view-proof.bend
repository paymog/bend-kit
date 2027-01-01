import Base
import ./list-view-proof.bend as V

def map_list(~f: F32 -> F32,xs: List<&2,F32>) -> List<&2,F32>:
  match xs:
    case Nil{}: Nil{}
    case Con{x,t}: Con{f(x),map_list(~f,t)}

def Agreement(~f: F32 -> F32,n: Nat,+src: V.Source,+out: V.Source) -> Type:
  match n:
    case 0n: Unit
    case 1n++p: {V.observe(out,p) == f(V.observe(src,p)) : F32} & Agreement(~f,p,src,out)

def agree(~f: F32 -> F32,n: Nat,+src: V.Source,+out: V.Source,+acc: List<&2,F32>,h: Agreement(~f,n,src,out)) ->
  {V.gather(out,n,map_list(~f,acc)) == map_list(~f,V.gather(src,n,acc)) : List<&2,F32>}:
  match n:
    case 0n: {==}
    case 1n++p:
      (point,tail) = h
      %Equal.sym(F32,V.observe(out,p),f(V.observe(src,p)),point) :
        {V.gather(out,p,Con{_,map_list(~f,acc)}) == map_list(~f,V.gather(src,p,Con{V.observe(src,p),acc})) : List<&2,F32>}
      agree(~f,p,src,out,Con{V.observe(src,p),acc},tail)
