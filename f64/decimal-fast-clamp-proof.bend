import Base
import ./f64.bend as F
import ./decimal-fast-order-proof.bend as Word
import ./decimal-nearest-proof.bend as W
import ./decimal-retained-proof.bend as Retained
import ./round-increment-proof.bend as Inc
import ../lemmas/lemmas.bend as Local
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def select(up: Bool,c: Nat) -> Nat:
  match up:
    case True{}: 1n+c
    case False{}: c

def Inside(+lo: Nat,+x: Nat,+hi: Nat) -> Type: N.le(lo,x) & N.le(x,hi)

def toward(round: Bool,toohigh: Bool,+lo: Nat,+c: Nat,+hi: Nat,ge: {Nat.is_le(hi,c) == toohigh : Bool},l_fit: N.le(lo,c),h_fit: N.le(c,hi)) ->
    Inside(lo,select(Bool.and(round,Bool.not(toohigh)),c),hi):
  match round toohigh:
    case False{} _: (l_fit,h_fit)
    case True{} True{}: (l_fit,h_fit)
    case True{} False{}:
      (N.le_trans(lo,c,1n+c,l_fit,N.le_of_lt(c,1n+c,N.lt_succ_self(c))),N.succ_le_of_lt(c,hi,N.lt_of_not_le(hi,c,ge)))

def clamp(enough: Bool,+full: Bool,+round: Bool,+lo: Nat,+c: Nat,+hi: Nat,
    from_lower: {Nat.is_le(lo,c) == enough : Bool},from_upper: {Nat.is_le(hi,c) == full : Bool},
    nonempty: N.le(lo,hi),l_fit: N.le(lo,1n+c),h_fit: N.le(c,hi)) ->
    Inside(lo,select(Bool.or(Bool.not(enough),Bool.and(round,Bool.not(full))),c),hi):
  match enough:
    case False{}: (l_fit,N.le_trans(1n+c,lo,hi,N.succ_le_of_lt(c,lo,N.lt_of_not_le(lo,c,from_lower)),nonempty))
    case True{}: toward(round,full,lo,c,hi,from_upper,from_lower,h_fit)

def HighRoom(+cap: Nat,w: F.W2) -> Type:
  match w:
    case F.W2{a,b}: N.lt(1n+U32.to_nat(a),cap)

def increment(up: Bool,+cap: Nat,w: F.W2,word: {Local.pow2(32n) == cap : Nat},room: HighRoom(cap,w)) ->
    {Inc.decode(cap,F.Fast.inc(up,w)) == select(up,Inc.decode(cap,w)) : Nat}:
  match up:
    case False{}: {==}
    case True{}:
      match w:
        case F.W2{a,b}: W.inc_at(a,b,cap,word,room)

def rank_eq(+cap: Nat,w: F.W2) -> {W.rank(cap,w) == Inc.decode(cap,w) : Nat}:
  match w:
    case F.W2{_,_}: {==}

def rank_increment(+cap: Nat,+up: Bool,+w: F.W2,+next: F.W2,e: {Inc.decode(cap,next) == select(up,Inc.decode(cap,w)) : Nat}) ->
    {W.rank(cap,next) == select(up,W.rank(cap,w)) : Nat}:
  +s = select(up,Inc.decode(cap,w))
  Equal.trans(Nat,W.rank(cap,next),Inc.decode(cap,next),select(up,W.rank(cap,w)),rank_eq(cap,next),
    Equal.trans(Nat,Inc.decode(cap,next),s,select(up,W.rank(cap,w)),e,
      Equal.cong(Nat,Nat,j => select(up,j),Inc.decode(cap,w),W.rank(cap,w),Equal.sym(Nat,W.rank(cap,w),Inc.decode(cap,w),rank_eq(cap,w)))))

def lift(+lo: Nat,+old: Nat,+new: Nat,+hi: Nat,eq: {new == old : Nat},proof: Inside(lo,old,hi)) -> Inside(lo,new,hi):
  %Equal.sym(Nat,new,old,eq) : Inside(lo,_,hi)
  proof

def actual(+cap: Nat,+lo: F.W2,+c: F.W2,+hi: F.W2,+round: Bool,+word: {L.pow2(32n) == cap : Nat},
    room: HighRoom(cap,c),nonempty: N.le(W.rank(cap,lo),W.rank(cap,hi)),
    l_fit: N.le(W.rank(cap,lo),1n+W.rank(cap,c)),h_fit: N.le(W.rank(cap,c),W.rank(cap,hi))) ->
    Inside(W.rank(cap,lo),W.rank(cap,F.Fast.inc(F.Fast.round.in(True{},lo,hi,c,round),c)),W.rank(cap,hi)):
  +a = W.rank(cap,lo)
  +b = W.rank(cap,c)
  +t = W.rank(cap,hi)
  +up = F.Fast.round.in(True{},lo,hi,c,round)
  +lower = Equal.sym(Bool,F.W2.ge(c,lo),Nat.is_le(a,b),Word.ge(cap,c,lo,word))
  +upper = Equal.sym(Bool,F.W2.ge(c,hi),Nat.is_le(t,b),Word.ge(cap,c,hi,word))
  lift(a,select(up,b),W.rank(cap,F.Fast.inc(up,c)),t,
    rank_increment(cap,up,c,F.Fast.inc(up,c),increment(up,cap,c,Retained.local_width(32n,cap,word),room)),
    clamp(F.W2.ge(c,lo),F.W2.ge(c,hi),round,a,b,t,lower,upper,nonempty,l_fit,h_fit))
