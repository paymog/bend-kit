import Base
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-printer-normalized-proof.bend as Print
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-printer-shifts-proof.bend as Shift
import ./decimal-limb-proof.bend as Big
import ./decimal-reader-binade-proof.bend as Band
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-reader-right-midpoint-proof.bend as Cell
import ./decimal-reader-asymmetric-grid-proof.bend as Asym
import ./decimal-neighbors-proof.bend as Near
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def model(+m: Nat,+a: Nat,+q: Nat,+t: Nat) -> Sc.Ratio:
  Sc.Ratio{Nat.mul(m,L.pow2(Nat.add(Nat.add(a,t),1n))),L.pow2(Nat.add(q,1n)),L.pow2(Nat.add(a,t)),L.pow2(a)}

def native(+radix: Nat,+f: List<&2,U32>,+be: U32,+t: U32,+m: Nat,
    rank: {Big.value(radix,f) == m : Nat},exact: Shift.Shifts<be,t>) ->
    {Print.seed(radix,f,be,t) == model(m,Offset.plus(be,1075),Nat.add(Offset.minus(be,1075),U32.to_nat(t)),U32.to_nat(t)) : Sc.Ratio}:
  Shift.Shifts{r,s,mp} = exact
  +a = Offset.plus(be,1075)
  +u = U32.to_nat(t)
  +q = Nat.add(Offset.minus(be,1075),u)
  +v = Big.value(radix,f)
  +nr = U32.to_nat(Shift.r(be,t))
  +ns = U32.to_nat(Shift.s(be,t))
  +np = U32.to_nat(Shift.mp(be,t))
  +from = Nat.add(Nat.add(a,u),1n)
  +den = Nat.add(q,1n)
  +up = Nat.add(a,u)
  %Equal.sym(Nat,v,m,rank) : {Sc.Ratio{Nat.mul(_,L.pow2(nr)),L.pow2(ns),L.pow2(np),L.pow2(a)} == model(m,a,q,u) : Sc.Ratio}
  %Equal.sym(Nat,nr,from,r) : {Sc.Ratio{Nat.mul(m,L.pow2(_)),L.pow2(ns),L.pow2(np),L.pow2(a)} == model(m,a,q,u) : Sc.Ratio}
  %Equal.sym(Nat,ns,den,s) : {Sc.Ratio{Nat.mul(m,L.pow2(from)),L.pow2(_),L.pow2(np),L.pow2(a)} == model(m,a,q,u) : Sc.Ratio}
  %Equal.sym(Nat,np,up,mp) : {Sc.Ratio{Nat.mul(m,L.pow2(from)),L.pow2(den),L.pow2(_),L.pow2(a)} == model(m,a,q,u) : Sc.Ratio}
  {==}

def inside(+v: Sc.Ratio,+even: Bool,+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+t: Nat,
    exact: {v == model(m,a,q,t) : Sc.Ratio},proof: Mid.rational_at(even,v,C,D)) -> Mid.rational_at(even,model(m,a,q,t),C,D):
  %exact : Mid.rational_at(even,_,C,D)
  proof

def grid(+even: Bool,+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+adj: Nat,proof: Mid.rational_at(even,model(m,a,q,adj),C,D)) ->
    Near.Contains(even,Nat.mul(Nat.mul(m,Nat.mul(2n,L.pow2(adj))),Band.edge(D,a)),Nat.mul(2n,L.pow2(q)),
      Band.edge(D,a),Nat.mul(L.pow2(adj),Band.edge(D,a)),C):
  +p = L.pow2(a)
  +s = L.pow2(q)
  +f = L.pow2(adj)
  +b = L.pow2(Nat.add(a,adj))
  +r = L.pow2(Nat.add(Nat.add(a,adj),1n))
  +t = L.pow2(Nat.add(q,1n))
  +x = Nat.mul(m,r)
  +k = Nat.mul(2n,s)
  +width = Nat.mul(2n,f)
  +h = Nat.mul(Nat.mul(m,width),Band.edge(D,a))
  +pm = Nat.mul(f,Band.edge(D,a))
  +r_mul = Equal.trans(Nat,r,Nat.mul(b,2n),Nat.mul(width,p),Field.pow2_add(Nat.add(a,adj),1n),
    Equal.trans(Nat,Nat.mul(b,2n),Nat.mul(Nat.mul(p,f),2n),Nat.mul(width,p),
      Equal.cong(Nat,Nat,v => Nat.mul(v,2n),b,Nat.mul(p,f),Field.pow2_add(a,adj)),
      Equal.trans(Nat,Nat.mul(Nat.mul(p,f),2n),Nat.mul(p,Nat.mul(f,2n)),Nat.mul(width,p),N.mul_assoc(p,f,2n),
        Equal.trans(Nat,Nat.mul(p,Nat.mul(f,2n)),Nat.mul(Nat.mul(f,2n),p),Nat.mul(width,p),N.mul_comm(p,Nat.mul(f,2n)),
          Equal.cong(Nat,Nat,v => Nat.mul(v,p),Nat.mul(f,2n),width,N.mul_comm(f,2n))))))
  +center = Equal.trans(Nat,Nat.mul(x,D),Nat.mul(Nat.mul(m,Nat.mul(width,p)),D),h,
    Equal.cong(Nat,Nat,v => Nat.mul(Nat.mul(m,v),D),r,Nat.mul(width,p),r_mul),
    Equal.trans(Nat,Nat.mul(Nat.mul(m,Nat.mul(width,p)),D),Nat.mul(Nat.mul(Nat.mul(m,width),p),D),h,
      Equal.cong(Nat,Nat,v => Nat.mul(v,D),Nat.mul(m,Nat.mul(width,p)),Nat.mul(Nat.mul(m,width),p),Equal.sym(Nat,Nat.mul(Nat.mul(m,width),p),Nat.mul(m,Nat.mul(width,p)),N.mul_assoc(m,width,p))),
      N.mul_assoc(Nat.mul(m,width),p,D)))
  +stride = Equal.trans(Nat,t,Nat.mul(s,2n),k,Field.pow2_add(q,1n),N.mul_comm(s,2n))
  +margin = Equal.trans(Nat,Nat.mul(b,D),Nat.mul(Nat.mul(p,f),D),pm,
    Equal.cong(Nat,Nat,v => Nat.mul(v,D),b,Nat.mul(p,f),Field.pow2_add(a,adj)),
    Equal.trans(Nat,Nat.mul(Nat.mul(p,f),D),Nat.mul(Nat.mul(f,p),D),pm,
      Equal.cong(Nat,Nat,v => Nat.mul(v,D),Nat.mul(p,f),Nat.mul(f,p),N.mul_comm(p,f)),N.mul_assoc(f,p,D)))
  %center : Near.Contains(even,_,k,Band.edge(D,a),pm,C)
  %stride : Near.Contains(even,Nat.mul(x,D),_,Band.edge(D,a),pm,C)
  %margin : Near.Contains(even,Nat.mul(x,D),t,Band.edge(D,a),_,C)
  proof

def regular(+even: Bool,+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,proof: Mid.rational_at(even,model(m,a,q,0n),C,D)) ->
    Cell.NormalCell(even,m,C,D,a,q):
  grid(even,m,C,D,a,q,0n,proof)

def asymmetric(+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,proof: Mid.rational_at(True{},model(m,a,q,1n),C,D)) ->
    Asym.Asymmetric(m,C,D,a,q):
  grid(True{},m,C,D,a,q,1n,proof)
