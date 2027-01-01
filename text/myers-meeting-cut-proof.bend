import Base
import ./text.bend as T
import ./myers-clip-proof.bend as C
import ./indel-model-proof.bend as I
import ./myers-cut-edits-proof.bend as Cut
import ./myers-meeting-bound-proof.bend as M
import ./myers-segment-proof.bend as G
import ./myers-splice-proof.bend as S
import ./myers-reverse-proof.bend as R
import ./myers-trim-proof.bend as Trim
import ./myers-script-path-proof.bend as Path
import bend-mathlib@0.8.0.0/list.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Coverage(+pre: C.Edits(),+post: C.Edits(),+f: Nat) -> Data:
  +a = T.before(Char,pre)
  +b = T.after(Char,pre)
  +c = T.before(Char,post)
  +d = T.after(Char,post)
  +rp = R.rev_edits(post)
  M.Covered<Trim.size(Trim.cat(a,c)),Trim.size(Trim.cat(b,d)),
    Nat.add(M.ox(pre,c,d,f),M.ox(rp,G.rev(a),G.rev(b),f)),
    Nat.add(M.oy(pre,c,d,f),M.oy(rp,G.rev(a),G.rev(b),f))>

def Diagonal(+pre: C.Edits(),+post: C.Edits()) -> Data:
  {Nat.add(Nat.add(Path.deletes(pre),Path.deletes(R.rev_edits(post))),Trim.size(Trim.cat(T.after(Char,pre),T.after(Char,post)))) ==
    Nat.add(Nat.add(Path.inserts(pre),Path.inserts(R.rev_edits(post))),Trim.size(Trim.cat(T.before(Char,pre),T.before(Char,post)))) : Nat}

type Witness<-es: C.Edits(),-k: Nat,-f: Nat> is Data:
  Witness{pre: C.Edits(), post: C.Edits(), glue: {S.append(pre,post) == es : C.Edits()},
    first: {I.price(pre) == k : Nat}, second: {I.price(post) == Nat.sub(I.price(es),k) : Nat}, coverage: Coverage(pre,post,f), diagonal: Diagonal(pre,post)}

def cut_length(+es: C.Edits(),+pre: C.Edits(),+post: C.Edits(),+f: Nat,all: {S.append(pre,post) == es : C.Edits()},
  fit: N.le(Trim.size(T.before(Char,es)),f)) -> N.le(Nat.add(Trim.size(T.before(Char,pre)),Trim.size(T.before(Char,post))),f):
  +a = T.before(Char,pre)
  +b = T.before(Char,post)
  %L.length_append(&2,Char,a,b) : N.le(_,f)
  %S.before(pre,post) : N.le(Trim.size(_),f)
  %Equal.sym(C.Edits(),S.append(pre,post),es,all) : N.le(Trim.size(T.before(Char,_)),f)
  fit

def cost_leftover(+es: C.Edits(),+pre: C.Edits(),+post: C.Edits(),+k: Nat,all: {S.append(pre,post) == es : C.Edits()},e: {I.price(pre) == k : Nat}) ->
  {I.price(post) == Nat.sub(I.price(es),k) : Nat}:
  %all : {I.price(post) == Nat.sub(I.price(_),k) : Nat}
  %Equal.sym(Nat,I.price(S.append(pre,post)),Nat.add(I.price(pre),I.price(post)),S.price(pre,post)) : {I.price(post) == Nat.sub(_,k) : Nat}
  %Equal.sym(Nat,I.price(pre),k,e) : {I.price(post) == Nat.sub(Nat.add(_,I.price(post)),k) : Nat}
  Equal.sym(Nat,Nat.sub(Nat.add(k,I.price(post)),k),I.price(post),N.add_sub_cancel_left(k,I.price(post)))

def certify(+es: C.Edits(),+k: Nat,+f: Nat,fit: N.le(Trim.size(T.before(Char,es)),f),r: Cut.Cut<es,k>) -> Witness<es,k,f>:
  Cut.Cut{+pre,+post,+all,+first,a_ok,b_ok} = r
  +a = Trim.size(T.before(Char,pre))
  +b = Trim.size(T.before(Char,post))
  +space = cut_length(es,pre,post,f,all,fit)
  Witness{pre,post,all,first,cost_leftover(es,pre,post,k,all,first),
    M.meet(pre,post,f,f,N.le_trans(a,Nat.add(a,b),f,N.le_add_right(a,b),space),N.le_trans(b,Nat.add(a,b),f,N.le_add_left(b,a),space),a_ok,b_ok),
    M.opposite(pre,post)}

def cut(+es: C.Edits(),+k: Nat,+f: Nat,edit_budget: N.le(k,I.price(es)),fuel: N.le(Trim.size(T.before(Char,es)),f),ok: I.Aligned(es)) -> Witness<es,k,f>:
  certify(es,k,f,fuel,Cut.split(es,k,edit_budget,ok))
