import Base
import ./text.bend as T
import ./myers-clip-proof.bend as C
import ./indel-model-proof.bend as I
import ./myers-splice-proof.bend as S
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

type Cut<-xs: C.Edits(),-n: Nat> is Type:
  Cut{pre: C.Edits(), post: C.Edits(), concat: {S.append(pre,post) == xs : C.Edits()}, edits: {I.price(pre) == n : Nat},
    left_ok: I.Aligned(pre), right_ok: I.Aligned(post)}

def same(+x: Char,+y: Char,+t: C.Edits(),+n: Nat,e: {Char.is_eq(x,y) == True{} : Bool},r: Cut<t,n>) -> Cut<T.Same{x,y} <> t,n>:
  Cut{+pre,+post,cat,cost,l,r} = r
  Cut{T.Same{x,y} <> pre,post,Equal.cong(C.Edits(),C.Edits(),es => T.Same{x,y} <> es,S.append(pre,post),t,cat),cost,(e,l),r}

def deletion(+x: Char,+t: C.Edits(),+n: Nat,r: Cut<t,n>) -> Cut<T.Del{x} <> t,1n+n>:
  Cut{+pre,+post,cat,cost,l,r} = r
  Cut{T.Del{x} <> pre,post,Equal.cong(C.Edits(),C.Edits(),es => T.Del{x} <> es,S.append(pre,post),t,cat),
    Equal.cong(Nat,Nat,v => 1n+v,I.price(pre),n,cost),l,r}

def insertion(+x: Char,+t: C.Edits(),+n: Nat,r: Cut<t,n>) -> Cut<T.Ins{x} <> t,1n+n>:
  Cut{+pre,+post,cat,cost,l,r} = r
  Cut{T.Ins{x} <> pre,post,Equal.cong(C.Edits(),C.Edits(),es => T.Ins{x} <> es,S.append(pre,post),t,cat),
    Equal.cong(Nat,Nat,v => 1n+v,I.price(pre),n,cost),l,r}

def split(xs: C.Edits(),n: Nat,fit: N.le(n,I.price(xs)),aligned: I.Aligned(xs)) -> Cut<xs,n>:
  match xs n:
    case Nil{} 0n: Cut{Nil{},Nil{},{==},{==},Unit{},Unit{}}
    case Nil{} 1n+k: Empty.absurd(Cut<Nil{},1n+k>,P.ft(fit))
    case Con{h,t} 0n: Cut{Nil{},h <> t,{==},{==},Unit{},aligned}
    case Con{T.Same{+x,+y},+t} 1n+ +k:
      (head,tail) = aligned
      same(x,y,t,1n+k,head,split(t,1n+k,fit,tail))
    case Con{T.Del{+x},+t} 1n+ +k:
      deletion(x,t,k,split(t,k,N.le_of_succ_le_succ(k,I.price(t),fit),aligned))
    case Con{T.Ins{+x},+t} 1n+ +k:
      insertion(x,t,k,split(t,k,N.le_of_succ_le_succ(k,I.price(t),fit),aligned))
