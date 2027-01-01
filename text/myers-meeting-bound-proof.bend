import Base
import ./text.bend as T
import ./myers-clip-proof.bend as C
import ./indel-model-proof.bend as I
import ./myers-script-path-proof.bend as Path
import ./myers-frontier-proof.bend as F
import ./myers-match-proof.bend as M
import ./myers-reverse-proof.bend as R
import ./myers-segment-proof.bend as G
import ./myers-trim-proof.bend as Trim
import bend-mathlib@0.8.0.0/list.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/perfect.bend as P

def ids(+es: C.Edits(),+a: C.Chars(),+b: C.Chars()) -> M.Inputs:
  M.Inputs{Trim.cat(T.before(Char,es),a),Trim.cat(T.after(Char,es),b)}

def furthest(+es: C.Edits(),+a: C.Chars(),+b: C.Chars(),+fuel: Nat) -> Nat:
  F.best(~M.Inputs,~M.probe,ids(es,a,b),fuel,Path.deletes(es),Path.inserts(es))

def ox(+es: C.Edits(),+a: C.Chars(),+b: C.Chars(),+f: Nat) -> Nat:
  Nat.add(Path.deletes(es),furthest(es,a,b,f))

def oy(+es: C.Edits(),+a: C.Chars(),+b: C.Chars(),+f: Nat) -> Nat:
  Nat.add(Path.inserts(es),furthest(es,a,b,f))

type Covered<-a: Nat,-b: Nat,-u: Nat,-v: Nat> is Data:
  Covered{old: N.le(a,u), new: N.le(b,v)}

def front(+es: C.Edits(),+a: C.Chars(),+b: C.Chars(),+f: Nat,fit: N.le(Trim.size(T.before(Char,es)),f),aligned: I.Aligned(es)) ->
  Covered<Trim.size(T.before(Char,es)),Trim.size(T.after(Char,es)),ox(es,a,b,f),oy(es,a,b,f)>:
  +d = Path.deletes(es)
  +i = Path.inserts(es)
  +s = Path.sames(es)
  +p = furthest(es,a,b,f)
  +bound = Path.bounded(es,a,b,f,fit,aligned)
  Covered{
    (%Path.old_count(es) : N.le(_,Nat.add(d,p)); N.add_le_add_left(s,p,d,bound)),
    (%Path.new_count(es) : N.le(_,Nat.add(i,p)); N.add_le_add_left(s,p,i,bound))}

def reverse_size(+part: C.Chars(),+backwards: C.Chars(),e: {backwards == G.rev(part) : C.Chars()}) ->
  {Trim.size(backwards) == Trim.size(part) : Nat}:
  %Equal.sym(C.Chars(),backwards,G.rev(part),e) : {Trim.size(_) == Trim.size(part) : Nat}
  G.rev_width(part)

def reverse_old_size(+es: C.Edits()) -> {Trim.size(T.before(Char,R.rev_edits(es))) == Trim.size(T.before(Char,es)) : Nat}:
  reverse_size(T.before(Char,es),T.before(Char,R.rev_edits(es)),R.before(es))

def reverse_new_size(+es: C.Edits()) -> {Trim.size(T.after(Char,R.rev_edits(es))) == Trim.size(T.after(Char,es)) : Nat}:
  reverse_size(T.after(Char,es),T.after(Char,R.rev_edits(es)),R.after(es))

def reverse_cover(+es: C.Edits(),+a: C.Chars(),+b: C.Chars(),+f: Nat,
  r: Covered<Trim.size(T.before(Char,R.rev_edits(es))),Trim.size(T.after(Char,R.rev_edits(es))),ox(R.rev_edits(es),a,b,f),oy(R.rev_edits(es),a,b,f)>) ->
  Covered<Trim.size(T.before(Char,es)),Trim.size(T.after(Char,es)),ox(R.rev_edits(es),a,b,f),oy(R.rev_edits(es),a,b,f)>:
  %reverse_old_size(es) : Covered<_,Trim.size(T.after(Char,es)),ox(R.rev_edits(es),a,b,f),oy(R.rev_edits(es),a,b,f)>
  %reverse_new_size(es) : Covered<Trim.size(T.before(Char,R.rev_edits(es))),_,ox(R.rev_edits(es),a,b,f),oy(R.rev_edits(es),a,b,f)>
  r

def back(+es: C.Edits(),+a: C.Chars(),+b: C.Chars(),+f: Nat,fit: N.le(Trim.size(T.before(Char,es)),f),aligned: I.Aligned(es)) ->
  Covered<Trim.size(T.before(Char,es)),Trim.size(T.after(Char,es)),ox(R.rev_edits(es),a,b,f),oy(R.rev_edits(es),a,b,f)>:
  +a0 = T.before(Char,es)
  +ar = T.before(Char,R.rev_edits(es))
  reverse_cover(es,a,b,f,front(R.rev_edits(es),a,b,f,
    (%Equal.sym(Nat,Trim.size(ar),Trim.size(a0),reverse_old_size(es)) : N.le(_,f); fit),
    R.aligned_into(es,Nil{},aligned,Unit{})))

def cover(+a: C.Chars(),+b: C.Chars(),+u: Nat,+v: Nat,ha: N.le(Trim.size(a),u),hb: N.le(Trim.size(b),v)) ->
  N.le(Trim.size(Trim.cat(a,b)),Nat.add(u,v)):
  %Equal.sym(Nat,Trim.size(Trim.cat(a,b)),Nat.add(Trim.size(a),Trim.size(b)),L.length_append(&2,Char,a,b)) : N.le(_,Nat.add(u,v))
  N.add_le_add(Trim.size(a),Trim.size(b),u,v,ha,hb)

def join(+a: C.Chars(),+b: C.Chars(),+c: C.Chars(),+d: C.Chars(),+u: Nat,+v: Nat,+x: Nat,+y: Nat,
  f: Covered<Trim.size(a),Trim.size(b),u,v>,r: Covered<Trim.size(c),Trim.size(d),x,y>) ->
  Covered<Trim.size(Trim.cat(a,c)),Trim.size(Trim.cat(b,d)),Nat.add(u,x),Nat.add(v,y)>:
  Covered{ha,hb} = f
  Covered{hc,hd} = r
  Covered{cover(a,c,u,x,ha,hc),cover(b,d,v,y,hb,hd)}

def meet(+pre: C.Edits(),+post: C.Edits(),+f: Nat,+r: Nat,fit_f: N.le(Trim.size(T.before(Char,pre)),f),fit_r: N.le(Trim.size(T.before(Char,post)),r),
  a_ok: I.Aligned(pre), b_ok: I.Aligned(post)) ->
  Covered<Trim.size(Trim.cat(T.before(Char,pre),T.before(Char,post))),Trim.size(Trim.cat(T.after(Char,pre),T.after(Char,post))),
    Nat.add(ox(pre,T.before(Char,post),T.after(Char,post),f),ox(R.rev_edits(post),G.rev(T.before(Char,pre)),G.rev(T.after(Char,pre)),r)),
    Nat.add(oy(pre,T.before(Char,post),T.after(Char,post),f),oy(R.rev_edits(post),G.rev(T.before(Char,pre)),G.rev(T.after(Char,pre)),r))>:
  +a = T.before(Char,pre)
  +b = T.after(Char,pre)
  +c = T.before(Char,post)
  +d = T.after(Char,post)
  +ar = G.rev(a)
  +br = G.rev(b)
  +rp = R.rev_edits(post)
  join(a,b,c,d,ox(pre,c,d,f),oy(pre,c,d,f),ox(rp,ar,br,r),oy(rp,ar,br,r),
    front(pre,c,d,f,fit_f,a_ok),back(post,ar,br,r,fit_r,b_ok))

type Counts<-es: C.Edits(),-d: Nat,-i: Nat> is Data:
  Counts{deletions: {Path.deletes(es) == d : Nat}, insertions: {Path.inserts(es) == i : Nat}}

def across_del(+es: C.Edits(),+d: Nat,+i: Nat,+j: Nat,
  old: Counts<es,Nat.add(d,1n+i),j>) -> Counts<es,1n+Nat.add(d,i),j>:
  %N.add_succ(d,i) : Counts<es,_,j>
  old

def across_ins(+es: C.Edits(),+d: Nat,+i: Nat,+j: Nat,old: Counts<es,d,Nat.add(i,1n+j)>) ->
  Counts<es,d,1n+Nat.add(i,j)>:
  %N.add_succ(i,j) : Counts<es,d,_>
  old

def counts_into(es: C.Edits(),+acc: C.Edits()) ->
  Counts<R.rg(T.Edit<Char>,es,acc),Nat.add(Path.deletes(es),Path.deletes(acc)),Nat.add(Path.inserts(es),Path.inserts(acc))>:
  match es:
    case Nil{}: Counts{{==},{==}}
    case Con{T.Same{+x,+y},+t}: counts_into(t,T.Same{x,y} <> acc)
    case Con{T.Del{+x},+t}: across_del(R.rg(T.Edit<Char>,t,T.Del{x} <> acc),Path.deletes(t),Path.deletes(acc),
      Nat.add(Path.inserts(t),Path.inserts(acc)),counts_into(t,T.Del{x} <> acc))
    case Con{T.Ins{+x},+t}: across_ins(R.rg(T.Edit<Char>,t,T.Ins{x} <> acc),Nat.add(Path.deletes(t),Path.deletes(acc)),
      Path.inserts(t),Path.inserts(acc),counts_into(t,T.Ins{x} <> acc))

def reverse_counts(+es: C.Edits()) -> Counts<R.rev_edits(es),Path.deletes(es),Path.inserts(es)>:
  %N.add_zero(Path.deletes(es)) : Counts<R.rev_edits(es),_,Path.inserts(es)>
  %N.add_zero(Path.inserts(es)) : Counts<R.rev_edits(es),Nat.add(Path.deletes(es),0n),_>
  counts_into(es,Nil{})

def zip_sums(+d: Nat,+s: Nat,+e: Nat,+t: Nat) ->
  {Nat.add(Nat.add(d,s),Nat.add(e,t)) == Nat.add(Nat.add(d,e),Nat.add(s,t)) : Nat}:
  %Equal.sym(Nat,Nat.add(Nat.add(d,s),Nat.add(e,t)),Nat.add(d,Nat.add(s,Nat.add(e,t))),N.add_assoc(d,s,Nat.add(e,t))) :
    {_ == Nat.add(Nat.add(d,e),Nat.add(s,t)) : Nat}
  %N.add_assoc(s,e,t) : {Nat.add(d,_) == Nat.add(Nat.add(d,e),Nat.add(s,t)) : Nat}
  %N.add_comm(e,s) : {Nat.add(d,Nat.add(_,t)) == Nat.add(Nat.add(d,e),Nat.add(s,t)) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(e,s),t),Nat.add(e,Nat.add(s,t)),N.add_assoc(e,s,t)) : {Nat.add(d,_) == Nat.add(Nat.add(d,e),Nat.add(s,t)) : Nat}
  Equal.sym(Nat,Nat.add(Nat.add(d,e),Nat.add(s,t)),Nat.add(d,Nat.add(e,Nat.add(s,t))),N.add_assoc(d,e,Nat.add(s,t)))

def length_join(+a: C.Chars(),+b: C.Chars(),+d: Nat,+e: Nat,+s: Nat,+t: Nat,
  ha: {Nat.add(d,s) == Trim.size(a) : Nat},hb: {Nat.add(e,t) == Trim.size(b) : Nat}) ->
  {Trim.size(Trim.cat(a,b)) == Nat.add(Nat.add(d,e),Nat.add(s,t)) : Nat}:
  %Equal.sym(Nat,Trim.size(Trim.cat(a,b)),Nat.add(Trim.size(a),Trim.size(b)),L.length_append(&2,Char,a,b)) :
    {_ == Nat.add(Nat.add(d,e),Nat.add(s,t)) : Nat}
  %ha : {Nat.add(_,Trim.size(b)) == Nat.add(Nat.add(d,e),Nat.add(s,t)) : Nat}
  %hb : {Nat.add(Nat.add(d,s),_) == Nat.add(Nat.add(d,e),Nat.add(s,t)) : Nat}
  zip_sums(d,s,e,t)

def swap_columns(+d: Nat,+i: Nat,+s: Nat) -> {Nat.add(d,Nat.add(i,s)) == Nat.add(i,Nat.add(d,s)) : Nat}:
  %N.add_assoc(d,i,s) : {_ == Nat.add(i,Nat.add(d,s)) : Nat}
  %N.add_comm(i,d) : {Nat.add(_,s) == Nat.add(i,Nat.add(d,s)) : Nat}
  N.add_assoc(i,d,s)

def opposite_counts(+a: C.Edits(),+b: C.Edits(),+n: Nat,+m: Nat,counts: Counts<R.rev_edits(b),Path.deletes(b),Path.inserts(b)>,
  old: {n == Nat.add(Nat.add(Path.deletes(a),Path.deletes(b)),Nat.add(Path.sames(a),Path.sames(b))) : Nat},
  new: {m == Nat.add(Nat.add(Path.inserts(a),Path.inserts(b)),Nat.add(Path.sames(a),Path.sames(b))) : Nat}) ->
  {Nat.add(Nat.add(Path.deletes(a),Path.deletes(R.rev_edits(b))),m) == Nat.add(Nat.add(Path.inserts(a),Path.inserts(R.rev_edits(b))),n) : Nat}:
  Counts{de,ie} = counts
  +d = Nat.add(Path.deletes(a),Path.deletes(b))
  +i = Nat.add(Path.inserts(a),Path.inserts(b))
  +s = Nat.add(Path.sames(a),Path.sames(b))
  %Equal.sym(Nat,Path.deletes(R.rev_edits(b)),Path.deletes(b),de) :
    {Nat.add(Nat.add(Path.deletes(a),_),m) == Nat.add(Nat.add(Path.inserts(a),Path.inserts(R.rev_edits(b))),n) : Nat}
  %Equal.sym(Nat,Path.inserts(R.rev_edits(b)),Path.inserts(b),ie) : {Nat.add(d,m) == Nat.add(Nat.add(Path.inserts(a),_),n) : Nat}
  %Equal.sym(Nat,n,Nat.add(d,s),old) : {Nat.add(d,m) == Nat.add(i,_) : Nat}
  %Equal.sym(Nat,m,Nat.add(i,s),new) : {Nat.add(d,_) == Nat.add(i,Nat.add(d,s)) : Nat}
  swap_columns(d,i,s)

def opposite(+a: C.Edits(),+b: C.Edits()) ->
  {Nat.add(Nat.add(Path.deletes(a),Path.deletes(R.rev_edits(b))),Trim.size(Trim.cat(T.after(Char,a),T.after(Char,b)))) ==
    Nat.add(Nat.add(Path.inserts(a),Path.inserts(R.rev_edits(b))),Trim.size(Trim.cat(T.before(Char,a),T.before(Char,b)))) : Nat}:
  +da = Path.deletes(a)
  +db = Path.deletes(b)
  +ia = Path.inserts(a)
  +ib = Path.inserts(b)
  +sa = Path.sames(a)
  +sb = Path.sames(b)
  +n = Trim.size(Trim.cat(T.before(Char,a),T.before(Char,b)))
  +m = Trim.size(Trim.cat(T.after(Char,a),T.after(Char,b)))
  +old_count = length_join(T.before(Char,a),T.before(Char,b),da,db,sa,sb,Path.old_count(a),Path.old_count(b))
  +new_count = length_join(T.after(Char,a),T.after(Char,b),ia,ib,sa,sb,Path.new_count(a),Path.new_count(b))
  opposite_counts(a,b,n,m,reverse_counts(b),old_count,new_count)

def size_budget(+es: C.Edits()) ->
  {Nat.add(Trim.size(T.before(Char,es)),Trim.size(T.after(Char,es))) == Nat.add(I.price(es),Nat.double(Path.sames(es))) : Nat}:
  +d = Path.deletes(es)
  +i = Path.inserts(es)
  +s = Path.sames(es)
  %Path.old_count(es) : {Nat.add(_,Trim.size(T.after(Char,es))) == Nat.add(I.price(es),Nat.double(s)) : Nat}
  %Path.new_count(es) : {Nat.add(Nat.add(d,s),_) == Nat.add(I.price(es),Nat.double(s)) : Nat}
  %Path.cost(es) : {Nat.add(Nat.add(d,s),Nat.add(i,s)) == Nat.add(_,Nat.double(s)) : Nat}
  %Equal.sym(Nat,Nat.double(s),Nat.add(s,s),P.double_eq_add(s)) : {Nat.add(Nat.add(d,s),Nat.add(i,s)) == Nat.add(Nat.add(d,i),_) : Nat}
  zip_sums(d,s,i,s)
