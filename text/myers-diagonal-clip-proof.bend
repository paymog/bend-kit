import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-reverse-proof.bend as R
import ./myers-segment-proof.bend as G
import ./myers-splice-proof.bend as S
import ./myers-trim-proof.bend as Trim
import bend-mathlib@0.8.0.0/list.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Removing the same number of old and new characters from an end cannot
# increase an aligned script's price, even when the cut splits a match.
def tail_witness(+p: C.Chars(),+q: C.Chars(),+a: C.Chars(),+b: C.Chars(),+es: C.Edits(),+k: Nat,
  e: {Trim.size(p) == Trim.size(q) : Nat},
  ea: {T.before(Char,es) == Trim.cat(p,a) : C.Chars()},eb: {T.after(Char,es) == Trim.cat(q,b) : C.Chars()},
  price: {I.price(es) == k : Nat},aligned: I.Aligned(es)) -> S.Budget(a,b,k):
  +n = Trim.size(p)
  +out = C.clip(es,n,n)
  +cost = I.price(out)
  (cost,((%price : N.le(cost,_); C.diagonal(es,n)),
    (out,(Trim.endpoint(p,a,T.before(Char,out),T.before(Char,es),C.before(es,n,n),ea),
      (Trim.endpoint(q,b,T.after(Char,out),T.after(Char,es),(%e : {T.after(Char,out) == List.drop(&2,Char,T.after(Char,es),_) : C.Chars()}; C.after(es,n,n)),eb),
        ({==},C.aligned(es,n,n,aligned)))))))

def tail_at(+p: C.Chars(),+q: C.Chars(),+a: C.Chars(),+b: C.Chars(),+k: Nat,e: {Trim.size(p) == Trim.size(q) : Nat},
  path: I.Witness(Trim.cat(p,a),Trim.cat(q,b),k)) -> S.Budget(a,b,k):
  match path:
    case Tuple{+es,Tuple{e0,Tuple{e1,Tuple{pc,h}}}}: tail_witness(p,q,a,b,es,k,e,e0,e1,pc,h)


def raise(+a: C.Chars(),+b: C.Chars(),+j: Nat,+k: Nat,le: N.le(j,k),w: S.Budget(a,b,j)) -> S.Budget(a,b,k):
  match w:
    case Tuple{+i,Tuple{fit,h}}: (i,(N.le_trans(i,j,k,fit,le),h))

def tail(+p: C.Chars(),+q: C.Chars(),+a: C.Chars(),+b: C.Chars(),+k: Nat,e: {Trim.size(p) == Trim.size(q) : Nat},
  path: S.Budget(Trim.cat(p,a),Trim.cat(q,b),k)) -> S.Budget(a,b,k):
  match path:
    case Tuple{+j,Tuple{bound,w}}: raise(a,b,j,k,bound,tail_at(p,q,a,b,j,e,w))

def reverse_budget(+a: C.Chars(),+b: C.Chars(),+k: Nat,path: S.Budget(a,b,k)) -> S.Budget(G.rev(a),G.rev(b),k):
  match path:
    case Tuple{+j,Tuple{fit,w}}: (j,(fit,R.submitted(a,b,j,w)))

def reverse_suffix(+a: C.Chars(),+b: C.Chars(),+p: C.Chars(),+q: C.Chars(),+k: Nat,path: S.Budget(Trim.cat(a,p),Trim.cat(b,q),k)) ->
  S.Budget(Trim.cat(G.rev(p),G.rev(a)),Trim.cat(G.rev(q),G.rev(b)),k):
  %R.reverse_cat(a,p) : S.Budget(_,Trim.cat(G.rev(q),G.rev(b)),k)
  %R.reverse_cat(b,q) : S.Budget(G.rev(Trim.cat(a,p)),_,k)
  reverse_budget(Trim.cat(a,p),Trim.cat(b,q),k,path)

def head(+a: C.Chars(),+b: C.Chars(),+p: C.Chars(),+q: C.Chars(),+k: Nat,e: {Trim.size(p) == Trim.size(q) : Nat},
  path: S.Budget(Trim.cat(a,p),Trim.cat(b,q),k)) -> S.Budget(a,b,k):
  %L.reverse_reverse(&2,Char,a) : S.Budget(_,b,k)
  %L.reverse_reverse(&2,Char,b) : S.Budget(G.rev(G.rev(a)),_,k)
  reverse_budget(G.rev(a),G.rev(b),k,tail(G.rev(p),G.rev(q),G.rev(a),G.rev(b),k,
    (%Equal.sym(Nat,Trim.size(G.rev(q)),Trim.size(q),G.rev_width(q)) : {Trim.size(G.rev(p)) == _ : Nat};
     %Equal.sym(Nat,Trim.size(G.rev(p)),Trim.size(p),G.rev_width(p)) : {_ == Trim.size(q) : Nat}; e),
    reverse_suffix(a,b,p,q,k,path)))
