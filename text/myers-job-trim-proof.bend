import Base
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-greedy-trim-proof.bend as Greedy
import ./myers-index-probe-proof.bend as W
import ./myers-match-proof.bend as M
import ./myers-point-progress-proof.bend as Prog
import ./myers-reverse-proof.bend as R
import ./myers-segment-proof.bend as G
import ./myers-segment-word-proof.bend as Word
import ./myers-slice-partition-proof.bend as P
import ./myers-trim-proof.bend as Trim
import ./myers-window-frontier-proof.bend as Win
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/list.bend as ListL
import bend-mathlib@0.8.0.0/nat.bend as N

def drop_prefix(+source: C.Chars(),+pre: C.Chars(),+a: C.Chars(),+base: U32,+end: U32,+p: U32,+cap: Nat,
  sides: P.Parts<source,cap,base,U32.sub(end,base),p,pre,a>) -> Word.Slice<U32.add(base,p),U32.sub(end,U32.add(base,p)),cap,source,a>:
  P.Parts{_,right} = sides
  %P.prefix_count(base,end,p) : Word.Slice<U32.add(base,p),_,cap,source,a>
  right

def prefix(+source: C.Chars(),+part: C.Chars(),+pre: C.Chars(),+a: C.Chars(),+base: U32,+end: U32,+p: U32,+cap: Nat,
  view: Word.Slice<base,U32.sub(end,base),cap,source,part>,cat: {part == Trim.cat(pre,a) : C.Chars()},width: {U32.to_nat(p) == W.width(pre) : Nat},pow: {cap == L.pow2(32n) : Nat}) ->
  Word.Slice<U32.add(base,p),U32.sub(end,U32.add(base,p)),cap,source,a>:
  drop_prefix(source,pre,a,base,end,p,cap,P.cut(source,part,pre,a,cap,base,U32.sub(end,base),p,view,cat,width,pow))

def drop_suffix(+source: C.Chars(),+post: C.Chars(),+a: C.Chars(),+base: U32,+end: U32,+s: U32,+cap: Nat,
  sides: P.Parts<source,cap,base,U32.sub(end,base),U32.sub(U32.sub(end,base),s),a,post>) -> Word.Slice<base,U32.sub(U32.sub(end,s),base),cap,source,a>:
  P.Parts{left,_} = sides
  %P.suffix_count(base,end,s) : Word.Slice<base,_,cap,source,a>
  left

def suffix(+source: C.Chars(),+part: C.Chars(),+post: C.Chars(),+a: C.Chars(),+base: U32,+end: U32,+s: U32,+cap: Nat,
  +view: Word.Slice<base,U32.sub(end,base),cap,source,part>,+cat: {part == Trim.cat(a,post) : C.Chars()},width: {U32.to_nat(s) == W.width(post) : Nat},pow: {cap == L.pow2(32n) : Nat}) ->
  Word.Slice<base,U32.sub(U32.sub(end,s),base),cap,source,a>:
  +c = U32.sub(end,base)
  +n = W.width(a)
  +m = W.width(post)
  +sz = Equal.trans(Nat,U32.to_nat(c),W.width(part),Nat.add(m,n),Win.width(base,c,cap,source,part,view),
    Equal.trans(Nat,W.width(part),Nat.add(n,m),Nat.add(m,n),P.Width(part,a,post,cat),N.add_comm(n,m)))
  drop_suffix(source,post,a,base,end,s,cap,P.cut(source,part,a,post,cap,base,c,U32.sub(c,s),view,cat,P.sub_width(c,s,m,n,sz,width),pow))

type Suffix<-a: C.Chars(),-b: C.Chars(),-n: Nat> is Data:
  Suffix{shared: C.Chars(),old: C.Chars(),new: C.Chars(),len: {W.width(shared) == n : Nat},
    left: {a == Trim.cat(old,shared) : C.Chars()},right: {b == Trim.cat(new,shared) : C.Chars()}}

def flip_side(+a: C.Chars(),+pre: C.Chars(),+rest: C.Chars(),e: {G.rev(a) == Trim.cat(pre,rest) : C.Chars()}) -> {a == Trim.cat(G.rev(rest),G.rev(pre)) : C.Chars()}:
  +x = G.rev(G.rev(a))
  +y = G.rev(Trim.cat(pre,rest))
  +z = Trim.cat(G.rev(rest),G.rev(pre))
  Equal.trans(C.Chars(),a,x,z,Equal.sym(C.Chars(),x,a,ListL.reverse_reverse(&2,Char,a)),
    Equal.trans(C.Chars(),x,y,z,Equal.cong(C.Chars(),C.Chars(),xs => G.rev(xs),G.rev(a),Trim.cat(pre,rest),e),R.reverse_cat(pre,rest)))

def flip(+a: C.Chars(),+b: C.Chars(),+n: Nat,trim: Greedy.Prefix<G.rev(a),G.rev(b),n>) -> Suffix<a,b,n>:
  Greedy.Prefix{+p,+x,+y,len,ea,eb} = trim
  Suffix{G.rev(p),G.rev(x),G.rev(y),Equal.trans(Nat,W.width(G.rev(p)),W.width(p),n,G.rev_width(p),len),flip_side(a,p,x,ea),flip_side(b,p,y,eb)}

def prefix_opt(+a: C.Chars(),+b: C.Chars(),+common: C.Chars(),+x: C.Chars(),+y: C.Chars(),
  ea: {a == Trim.cat(common,x) : C.Chars()},eb: {b == Trim.cat(common,y) : C.Chars()}) -> {I.optimal(a,b) == I.optimal(x,y) : Nat}:
  %Equal.sym(C.Chars(),a,Trim.cat(common,x),ea) : {I.optimal(_,b) == I.optimal(x,y) : Nat}
  %Equal.sym(C.Chars(),b,Trim.cat(common,y),eb) : {I.optimal(Trim.cat(common,x),_) == I.optimal(x,y) : Nat}
  Trim.prefix(common,x,y)

def suffix_opt(+a: C.Chars(),+b: C.Chars(),+common: C.Chars(),+x: C.Chars(),+y: C.Chars(),
  ea: {a == Trim.cat(x,common) : C.Chars()},eb: {b == Trim.cat(y,common) : C.Chars()}) -> {I.optimal(a,b) == I.optimal(x,y) : Nat}:
  %Equal.sym(C.Chars(),a,Trim.cat(x,common),ea) : {I.optimal(_,b) == I.optimal(x,y) : Nat}
  %Equal.sym(C.Chars(),b,Trim.cat(y,common),eb) : {I.optimal(Trim.cat(x,common),_) == I.optimal(x,y) : Nat}
  R.suffix(common,x,y)
