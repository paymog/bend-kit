import Base
import ./myers-clip-proof.bend as C
import ./myers-greedy-trim-proof.bend as Greedy
import ./myers-index-probe-proof.bend as W
import ./myers-match-proof.bend as M
import ./myers-odd-split-proof.bend as Odd
import ./myers-point-progress-proof.bend as Prog
import ./myers-slice-partition-proof.bend as Part
import ./myers-trim-proof.bend as Trim
import bend-mathlib@0.8.0.0/nat.bend as N

def width(+a: C.Chars(),+pre: C.Chars(),+rest: C.Chars(),+post: C.Chars(),+mid: C.Chars(),+p: Nat,+s: Nat,
  plen: {W.width(pre) == p : Nat},slen: {W.width(post) == s : Nat},
  before: {a == Trim.cat(pre,rest) : C.Chars()},after: {rest == Trim.cat(mid,post) : C.Chars()}) ->
  {W.width(a) == Nat.add(p,Nat.add(W.width(mid),s)) : Nat}:
  %plen : {W.width(a) == Nat.add(_,Nat.add(W.width(mid),s)) : Nat}
  %slen : {W.width(a) == Nat.add(W.width(pre),Nat.add(W.width(mid),_)) : Nat}
  %Part.Width(rest,mid,post,after) : {W.width(a) == Nat.add(W.width(pre),_) : Nat}
  Part.Width(a,pre,rest,before)

def nonempty(+mid: C.Chars(),+post: C.Chars(),+rest: C.Chars(),head: N.lt(0n,W.width(mid)),part: {rest == Trim.cat(mid,post) : C.Chars()}) -> N.lt(0n,W.width(rest)):
  %Equal.sym(Nat,W.width(rest),Nat.add(W.width(mid),W.width(post)),Part.Width(rest,mid,post,part)) : N.lt(0n,_)
  N.lt_of_lt_of_le(0n,W.width(mid),Nat.add(W.width(mid),W.width(post)),head,N.le_add_right(W.width(mid),W.width(post)))

def first_diff(+a: C.Chars(),+b: C.Chars(),+pre: C.Chars(),+ra: C.Chars(),+rb: C.Chars(),+post: C.Chars(),ma: C.Chars(),mb: C.Chars(),
  len: {W.width(pre) == Odd.end(a,b,W.width(a),0n,0n) : Nat},ea: {a == Trim.cat(pre,ra) : C.Chars()},eb: {b == Trim.cat(pre,rb) : C.Chars()},
  +sa: {ra == Trim.cat(ma,post) : C.Chars()},sb: {rb == Trim.cat(mb,post) : C.Chars()}) -> {M.pair(ma,mb) == False{} : Bool}:
  match ma mb:
    case Nil{} _: {==}
    case Con{_,_} Nil{}: {==}
    case Con{+x,+xs} Con{+y,+ys}:
      +ma0 : C.Chars() = x <> xs
      +mb0 : C.Chars() = y <> ys
      +p = Odd.end(a,b,W.width(a),0n,0n)
      %sa : {M.pair(_,Trim.cat(mb0,post)) == False{} : Bool}
      %sb : {M.pair(ra,_) == False{} : Bool}
      Greedy.stopped(a,b,pre,ra,rb,p,len,ea,eb,{==},nonempty(ma0,post,ra,Prog.nonzero(W.width(xs)),sa))
