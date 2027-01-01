import Base
import ./text.bend as T
import ./myers-clip-proof.bend as C
import ./myers-index-probe-proof.bend as W
import ./myers-middle-replay-proof.bend as Mid
import ./myers-segment-word-proof.bend as Word
import ./myers-trim-proof.bend as Trim
import ../lemmas/perfect.bend as P
import ./myers-window-frontier-proof.bend as Win
import ./myers-window-meeting-proof.bend as Meet
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/list.bend as ListL
import bend-mathlib@0.8.0.0/nat.bend as N

def geo(+os: U32,+oe: U32,+ns: U32,+ne: U32,+off: U32) -> T.Geo:
  T.Geo{os,ns,U32.sub(oe,os),U32.sub(ne,ns),off}

type Segment<-left: C.Chars(),-right: C.Chars(),-cap: Nat,-os: U32,-oe: U32,-ns: U32,-ne: U32,-a: C.Chars(),-b: C.Chars()> is Data:
  Segment{old: Word.Slice<os,U32.sub(oe,os),cap,left,a>,new: Word.Slice<ns,U32.sub(ne,ns),cap,right,b>}

type Machine<-left: C.Chars(),-right: C.Chars(),-off: U32,-cap: Nat> is Data:
  Machine{pow: {cap == L.pow2(32n) : Nat},width: {U32.to_nat(off) == 2n+Nat.add(W.width(left),W.width(right)) : Nat},
    room: N.lt(Meet.mass(Meet.mass(U32.to_nat(off))),cap)}

def slice_size(+base: U32,+count: U32,+cap: Nat,+source: C.Chars(),+part: C.Chars(),s: Word.Slice<base,count,cap,source,part>) -> N.le(W.width(part),W.width(source)):
  Word.Slice{+pre,+post,whole,_,_,_} = s
  +n = W.width(part)
  +x = W.width(pre)
  +z = W.width(post)
  %Equal.sym(C.Chars(),source,Trim.cat(pre,Trim.cat(part,post)),whole) : N.le(n,W.width(_))
  %Equal.sym(Nat,W.width(Trim.cat(pre,Trim.cat(part,post))),Nat.add(x,W.width(Trim.cat(part,post))),ListL.length_append(&2,Char,pre,Trim.cat(part,post))) : N.le(n,_)
  %Equal.sym(Nat,W.width(Trim.cat(part,post)),Nat.add(n,z),ListL.length_append(&2,Char,part,post)) : N.le(n,Nat.add(x,_))
  N.le_trans(n,Nat.add(n,z),Nat.add(x,Nat.add(n,z)),N.le_add_right(n,z),N.le_add_left(Nat.add(n,z),x))

def bump(+a: Nat,+b: Nat,h: N.le(a,b)) -> N.le(a,2n+b):
  N.le_trans(a,b,2n+b,h,N.le_add_left(b,2n))

def pair_space(+g: T.Geo,+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+cap: Nat,
  +sa: Word.Slice<T.geo.os(g),T.geo.n(g),cap,left,a>,+sb: Word.Slice<T.geo.ns(g),T.geo.m(g),cap,right,b>,
  setup: Machine<left,right,T.geo.off(g),cap>) -> Meet.Space<g,left,right,a,b,cap>:
  Machine{pow,+size,+room} = setup
  +offset = U32.to_nat(T.geo.off(g))
  +l = W.width(left)
  +r = W.width(right)
  +n = T.geo.n(g)
  +m = T.geo.m(g)
  +dom_a : N.le(W.width(a),offset) = (%Equal.sym(Nat,offset,2n+Nat.add(l,r),size) : N.le(W.width(a),_);
    bump(W.width(a),Nat.add(l,r),N.le_trans(W.width(a),l,Nat.add(l,r),slice_size(T.geo.os(g),n,cap,left,a,sa),N.le_add_right(l,r))))
  +dom_b : N.le(W.width(b),offset) = (%Equal.sym(Nat,offset,2n+Nat.add(l,r),size) : N.le(W.width(b),_);
    bump(W.width(b),Nat.add(l,r),N.le_trans(W.width(b),r,Nat.add(l,r),slice_size(T.geo.ns(g),m,cap,right,b,sb),N.le_add_left(r,l))))
  +mid = Meet.mass(offset)
  +fit = N.lt_of_le_of_lt(Nat.add(offset,W.width(a)),Meet.mass(mid),cap,
    N.le_trans(Nat.add(offset,W.width(a)),mid,Meet.mass(mid),N.add_le_add_left(W.width(a),offset,offset,dom_a),N.le_add_right(mid,mid)),room)
  Meet.Space{Win.SlicePair{sa,sb,pow,fit},
    (%Equal.sym(Nat,U32.to_nat(n),W.width(a),Win.width(T.geo.os(g),n,cap,left,a,sa)) : N.le(_,offset); dom_a),
    (%Equal.sym(Nat,U32.to_nat(m),W.width(b),Win.width(T.geo.ns(g),m,cap,right,b,sb)) : N.le(_,offset); dom_b),room}

def radius_count(+g: T.Geo,+la: C.Chars(),+ra: C.Chars(),+a: C.Chars(),+b: C.Chars(),+cap: Nat,+sa: Word.Slice<T.geo.os(g),T.geo.n(g),cap,la,a>,
  +sb: Word.Slice<T.geo.ns(g),T.geo.m(g),cap,ra,b>,+pow: {cap == L.pow2(32n) : Nat},+fit: N.lt(1n+Nat.add(W.width(a),W.width(b)),cap)) ->
  {Mid.radius_count(g) == 1n+Nat.add(W.width(a),W.width(b)) : Nat}:
  +n = T.geo.n(g)
  +m = T.geo.m(g)
  +s = Nat.add(W.width(a),W.width(b))
  +h : N.lt(s,cap) = N.lt_trans(s,1n+s,cap,N.lt_succ_self(s),fit)
  +e = Word.add_bound(n,m,W.width(a),W.width(b),cap,Win.width(T.geo.os(g),n,cap,la,a,sa),Win.width(T.geo.ns(g),m,cap,ra,b,sb),pow,h)
  +one : {Nat.add(s,1n) == 1n+s : Nat} = Equal.trans(Nat,Nat.add(s,1n),1n+Nat.add(s,0n),1n+s,N.add_succ(s,0n),
    Equal.cong(Nat,Nat,j => 1n+j,Nat.add(s,0n),s,N.add_zero(s)))
  %one : {Mid.radius_count(g) == _ : Nat}
  Word.add_bound(U32.add(n,m),1,s,1n,cap,e,{==},pow,(%Equal.sym(Nat,Nat.add(s,1n),1n+s,one) : N.lt(_,cap); fit))

type RadiusArgs<-g: T.Geo,-a: C.Chars(),-b: C.Chars(),-cap: Nat,-limit: Nat> is Data:
  RadiusArgs{slack: Nat,full: {Mid.radius_count(g) == 1n+Nat.add(W.width(a),W.width(b)) : Nat},
    center: {U32.to_nat(T.geo.off(g)) == Nat.add(Nat.add(Mid.radius_count(g),slack),0n) : Nat},
    slots: N.lt(Nat.add(U32.to_nat(T.geo.off(g)),Mid.radius_count(g)),limit),sentinel: N.lt(U32.to_nat(Mid.sentinel(g)),limit)}

def radius_args(+g: T.Geo,+la: C.Chars(),+ra: C.Chars(),+a: C.Chars(),+b: C.Chars(),+limit: Nat,+cap: Nat,
  +sa: Word.Slice<T.geo.os(g),T.geo.n(g),cap,la,a>,+sb: Word.Slice<T.geo.ns(g),T.geo.m(g),cap,ra,b>,
  setup: Machine<la,ra,T.geo.off(g),cap>, +frontier: N.lt(Meet.mass(U32.to_nat(T.geo.off(g))),limit)) -> RadiusArgs<g,a,b,cap,limit>:
  Machine{+pow,+size,+room} = setup
  +off = T.geo.off(g)
  +o = U32.to_nat(off)
  +n = Nat.add(W.width(a),W.width(b))
  +t = Nat.add(W.width(la),W.width(ra))
  +sum = N.add_le_add(W.width(a),W.width(b),W.width(la),W.width(ra),slice_size(T.geo.os(g),T.geo.n(g),cap,la,a,sa),slice_size(T.geo.ns(g),T.geo.m(g),cap,ra,b,sb))
  +pfit : N.lt(1n+n,o) = (%Equal.sym(Nat,o,2n+t,size) : N.lt(1n+n,_);
    N.lt_of_le_of_lt(1n+n,1n+t,2n+t,N.succ_le_succ(n,t,sum),N.lt_succ_self(1n+t)))
  +one : N.lt(1n,o) = (%Equal.sym(Nat,o,2n+t,size) : N.lt(1n,_); N.lt_of_lt_of_le(1n,2n,2n+t,N.lt_succ_self(1n),N.le_add_right(2n,t)))
  +full = radius_count(g,la,ra,a,b,cap,sa,sb,pow,Meet.bound(1n+n,o,cap,N.le_of_lt(1n+n,o,pfit),room))
  +r = Mid.radius_count(g)
  +rf : N.lt(r,o) = (%Equal.sym(Nat,r,1n+n,full) : N.lt(_,o); pfit)
  +slack = Nat.sub(o,r)
  +lo : N.le(r,o) = N.le_of_lt(r,o,rf)
  +ce : {o == Nat.add(Nat.add(r,slack),0n) : Nat} = Equal.trans(Nat,o,Nat.add(r,slack),Nat.add(Nat.add(r,slack),0n),
    Equal.sym(Nat,Nat.add(r,slack),o,P.add_sub(r,o,lo)),Equal.sym(Nat,Nat.add(Nat.add(r,slack),0n),Nat.add(r,slack),N.add_zero(Nat.add(r,slack))))
  +sf = N.add_lt_add_left(1n,o,o,one)
  +capfit = N.lt_trans(Nat.add(o,1n),Meet.mass(o),cap,sf,N.lt_of_le_of_lt(Meet.mass(o),Meet.mass(Meet.mass(o)),cap,N.le_add_right(Meet.mass(o),Meet.mass(o)),room))
  +se = Word.add_bound(off,1,o,1n,cap,{==},{==},pow,capfit)
  +end : N.lt(U32.to_nat(Mid.sentinel(g)),limit) = (%Equal.sym(Nat,U32.to_nat(Mid.sentinel(g)),Nat.add(o,1n),se) : N.lt(_,limit);
    N.lt_trans(Nat.add(o,1n),Meet.mass(o),limit,sf,frontier))
  RadiusArgs{slack,full,ce,N.lt_trans(Nat.add(o,r),Meet.mass(o),limit,N.add_lt_add_left(r,o,o,rf),frontier),end}
