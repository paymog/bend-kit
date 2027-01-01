import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-index-probe-proof.bend as L
import ./myers-match-proof.bend as M
import ./myers-meeting-bound-proof.bend as B
import ./myers-meeting-cut-proof.bend as Cut
import ./myers-odd-split-proof.bend as Odd
import ./myers-reverse-proof.bend as R
import ./myers-script-path-proof.bend as P
import ./myers-segment-proof.bend as G
import ./myers-splice-proof.bend as S
import ./myers-trim-proof.bend as Trim
import bend-mathlib@0.8.0.0/nat.bend as N

def refl_cat(+e: C.Chars(),+a: C.Chars(),+b: C.Chars(),+ab: C.Chars(),e0: {e == G.rev(b) : C.Chars()},e1: {Trim.cat(a,b) == ab : C.Chars()}) ->
  {Trim.cat(e,G.rev(a)) == G.rev(ab) : C.Chars()}:
  %e1 : {Trim.cat(e,G.rev(a)) == G.rev(_) : C.Chars()}
  %Equal.sym(C.Chars(),e,G.rev(b),e0) : {Trim.cat(_,G.rev(a)) == G.rev(Trim.cat(a,b)) : C.Chars()}
  Equal.sym(C.Chars(),G.rev(Trim.cat(a,b)),Trim.cat(G.rev(b),G.rev(a)),R.reverse_cat(a,b))

def project(+es: C.Edits(),+pre: C.Edits(),+post: C.Edits(),+a: C.Chars(),e: {S.append(pre,post) == es : C.Edits()},old: {T.before(Char,es) == a : C.Chars()}) ->
  {Trim.cat(T.before(Char,pre),T.before(Char,post)) == a : C.Chars()}:
  %old : {Trim.cat(T.before(Char,pre),T.before(Char,post)) == _ : C.Chars()}
  %e : {Trim.cat(T.before(Char,pre),T.before(Char,post)) == T.before(Char,_) : C.Chars()}
  Equal.sym(C.Chars(),T.before(Char,S.append(pre,post)),Trim.cat(T.before(Char,pre),T.before(Char,post)),S.before(pre,post))

def project_after(+es: C.Edits(),+pre: C.Edits(),+post: C.Edits(),+b: C.Chars(),e: {S.append(pre,post) == es : C.Edits()},new: {T.after(Char,es) == b : C.Chars()}) ->
  {Trim.cat(T.after(Char,pre),T.after(Char,post)) == b : C.Chars()}:
  %new : {Trim.cat(T.after(Char,pre),T.after(Char,post)) == _ : C.Chars()}
  %e : {Trim.cat(T.after(Char,pre),T.after(Char,post)) == T.after(Char,_) : C.Chars()}
  Equal.sym(C.Chars(),T.after(Char,S.append(pre,post)),Trim.cat(T.after(Char,pre),T.after(Char,post)),S.after(pre,post))

type Candidate<-a: C.Chars(),-b: C.Chars(),-left: Nat,-right: Nat> is Data:
  Candidate{d: Nat,i: Nat,e: Nat,j: Nat,front: {Nat.add(d,i) == left : Nat},back: {Nat.add(e,j) == right : Nat},
    diag: {Nat.add(Nat.add(d,e),L.width(b)) == Nat.add(Nat.add(i,j),L.width(a)) : Nat},
    cover: N.le(L.width(a),Nat.add(Nat.add(d,Odd.end(a,b,L.width(a),d,i)),Nat.add(e,Odd.end(G.rev(a),G.rev(b),L.width(a),e,j))))}

def signed(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+pa: C.Chars(),+pb: C.Chars(),+qa: C.Chars(),+qb: C.Chars(),
  x: {Trim.cat(pa,qa) == a : C.Chars()},y: {Trim.cat(pb,qb) == b : C.Chars()},
  diag: {Nat.add(Nat.add(d,e),L.width(Trim.cat(pb,qb))) == Nat.add(Nat.add(i,j),L.width(Trim.cat(pa,qa))) : Nat}) ->
  {Nat.add(Nat.add(d,e),L.width(b)) == Nat.add(Nat.add(i,j),L.width(a)) : Nat}:
  %y : {Nat.add(Nat.add(d,e),L.width(_)) == Nat.add(Nat.add(i,j),L.width(a)) : Nat}
  %x : {Nat.add(Nat.add(d,e),L.width(Trim.cat(pb,qb))) == Nat.add(Nat.add(i,j),L.width(_)) : Nat}
  diag

def bounded(+a: C.Chars(),+b: C.Chars(),+fa: C.Chars(),+fb: C.Chars(),+ra: C.Chars(),+rb: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,
  +a_eq: {fa == a : C.Chars()},b_eq: {fb == b : C.Chars()},ar_eq: {ra == G.rev(a) : C.Chars()},br_eq: {rb == G.rev(b) : C.Chars()},
  cov: B.Covered<L.width(fa),L.width(fb),Nat.add(Nat.add(d,Odd.end(fa,fb,L.width(a),d,i)),Nat.add(e,Odd.end(ra,rb,L.width(a),e,j))),Nat.add(Nat.add(i,Odd.end(fa,fb,L.width(a),d,i)),Nat.add(j,Odd.end(ra,rb,L.width(a),e,j)))>) ->
  N.le(L.width(a),Nat.add(Nat.add(d,Odd.end(a,b,L.width(a),d,i)),Nat.add(e,Odd.end(G.rev(a),G.rev(b),L.width(a),e,j)))):
  B.Covered{h,_} = cov
  +n = L.width(a)
  +back = Nat.add(e,Odd.end(G.rev(a),G.rev(b),n,e,j))
  +front = Nat.add(d,Odd.end(fa,fb,n,d,i))
  %a_eq : N.le(L.width(_),Nat.add(Nat.add(d,Odd.end(_,b,n,d,i)),back))
  %b_eq : N.le(L.width(fa),Nat.add(Nat.add(d,Odd.end(fa,_,n,d,i)),back))
  %ar_eq : N.le(L.width(fa),Nat.add(front,Nat.add(e,Odd.end(_,G.rev(b),n,e,j))))
  %br_eq : N.le(L.width(fa),Nat.add(front,Nat.add(e,Odd.end(ra,_,n,e,j))))
  h

def build(+es: C.Edits(),+a: C.Chars(),+b: C.Chars(),+r: Nat,+z: Nat,
  +ea: {T.before(Char,es) == a : C.Chars()},+eb: {T.after(Char,es) == b : C.Chars()},+price: {I.price(es) == z : Nat},cert: Cut.Witness<es,r,L.width(a)>) ->
  Candidate<a,b,r,Nat.sub(z,r)>:
  Cut.Witness{+p,+q,+glue,pay,back_pay,cov,diag} = cert
  +d = P.deletes(p)
  +i = P.inserts(p)
  +rev = R.rev_edits(q)
  +e = P.deletes(rev)
  +j = P.inserts(rev)
  +pold = T.before(Char,p)
  +pnew = T.after(Char,p)
  +qold = T.before(Char,q)
  +qnew = T.after(Char,q)
  +a_eq = project(es,p,q,a,glue,ea)
  +b_eq = project_after(es,p,q,b,glue,eb)
  +ar_eq = refl_cat(T.before(Char,rev),pold,qold,a,R.before(q),a_eq)
  +br_eq = refl_cat(T.after(Char,rev),pnew,qnew,b,R.after(q),b_eq)
  +up = signed(a,b,d,i,e,j,pold,pnew,qold,qnew,a_eq,b_eq,diag)
  +h = bounded(a,b,Trim.cat(pold,qold),Trim.cat(pnew,qnew),Trim.cat(T.before(Char,rev),G.rev(pold)),Trim.cat(T.after(Char,rev),G.rev(pnew)),d,i,e,j,a_eq,b_eq,ar_eq,br_eq,cov)
  +before = Equal.trans(Nat,Nat.add(d,i),I.price(p),r,P.cost(p),pay)
  +after : {Nat.add(e,j) == Nat.sub(z,r) : Nat} = (
    %Equal.sym(Nat,Nat.add(e,j),I.price(rev),P.cost(rev)) : {_ == Nat.sub(z,r) : Nat};
    %Equal.sym(Nat,I.price(rev),I.price(q),R.cost(q)) : {_ == Nat.sub(z,r) : Nat}; %price : {I.price(q) == Nat.sub(_,r) : Nat}; back_pay)
  Candidate{d,i,e,j,before,after,up,h}

def from_witness(+a: C.Chars(),+b: C.Chars(),+z: Nat,+r: Nat,+edits: N.le(r,z),w: I.Witness(a,b,z)) -> Candidate<a,b,r,Nat.sub(z,r)>:
  match w:
    case Tuple{+es,Tuple{+ea,Tuple{+eb,Tuple{+cost,ok}}}}:
      build(es,a,b,r,z,ea,eb,cost,Cut.cut(es,r,L.width(a),(%Equal.sym(Nat,I.price(es),z,cost) : N.le(r,_); edits),
        (%Equal.sym(C.Chars(),T.before(Char,es),a,ea) : N.le(L.width(_),L.width(a)); N.le_refl(L.width(a))),ok))
