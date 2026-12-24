import Base
import ./pure.bend as W
import ../int/int.bend as Local
import ../int/PROOF.bend as CheckedInt
import ../int/radixw-proof.bend as Radix
import ../int/word-model.bend as M
import ../int/hub/halves-proof.bend as H
import ../int/hub/halves-shift-proof.bend as Shift
import ../int/hub/halves-ops-proof.bend as O
import ../int/hub/halves-text-proof.bend as Text
import ../int/div-core-proof.bend as Div
import ../lemmas/lemmas.bend as L
import bend-kit-int@0.3.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/nat.bend as N

def radix_room(+f: Nat, fits: N.le(4n,1n+f)) -> N.lt(10n,L.pow2(1n+f)):
  Radix.lift_f(f,4n,10n,{==},fits)

def halves_maybe(m: Maybe<&2,Word(64n)>) -> Maybe<&2,Int.I64>:
  match m:
    case None{}: None{}
    case Some{+w}: Some{Int.I64{H.halves(w)}}

def halves_back(m: Maybe<&2,Int.W64>) -> {Int.I64.some(m) == halves_maybe(O.bits_maybe(m)) : Maybe<&2,Int.I64>}:
  match m:
    case None{}: {==}
    case Some{+w}:
      Equal.cong(Int.W64,Maybe<&2,Int.I64>,v => Some{Int.I64{v}},w,H.halves(H.word(w)),Equal.sym(Int.W64,H.halves(H.word(w)),w,H.halves_word(w)))

def readback(+w: Int.W64) ->
    {Int.I64.read(Int.I64.show(Int.I64{w})) == Some{Int.I64{w}} : Maybe<&2,Int.I64>}:
  +s = Int.I64.show(Int.I64{w})
  +goal : Maybe<&2,Int.I64> = Some{Int.I64{w}}
  %Equal.sym(Maybe<&2,Int.I64>,Int.I64.read(s),halves_maybe(O.bits_maybe(Int.W64.read(True{},10,s))),halves_back(Int.W64.read(True{},10,s))) :
    {_ == goal : Maybe<&2,Int.I64>}
  %Equal.sym(Maybe<&2,Word(64n)>,O.bits_maybe(Int.W64.read(True{},10,s)),M.Int.read(64n,True{},10,s),Text.ref_read(True{},10,s)) :
    {halves_maybe(_) == goal : Maybe<&2,Int.I64>}
  %Equal.sym(String,s,M.Int.show(64n,True{},10,H.word(w)),Text.ref_show(True{},10,w)) :
    {halves_maybe(M.Int.read(64n,True{},10,_)) == goal : Maybe<&2,Int.I64>}
  %Equal.sym(Maybe<&2,Word(64n)>,M.Int.read(64n,True{},10,M.Int.show(64n,True{},10,H.word(w))),Some{H.word(w)},
    Radix.sread(63n,10,H.word(w),{==},{==},radix_room(63n,{==}))) : {halves_maybe(_) == goal : Maybe<&2,Int.I64>}
  Equal.cong(Int.W64,Maybe<&2,Int.I64>,v => Some{Int.I64{v}},H.halves(H.word(w)),w,H.halves_word(w))

def Syntax(+s: String, +max: Nat) -> Type:
  N.lt(0n,String.length(s)) & N.le(String.length(s),max) & {W.digits(s) == True{} : Bool}

def enlarge(+s: String,+a: Nat,+b: Nat, le: N.le(a,b), ok: Syntax(s,a)) -> Syntax(s,b):
  (nonempty,within,digits) = ok
  (nonempty,N.le_trans(String.length(s),a,b,within,le),digits)

def digit_range(ok: Bool, e: {Bool.and(ok,True{}) == True{} : Bool}) -> {ok == True{} : Bool}:
  match ok:
    case True{}: {==}
    case False{}: e

def add_digit(+tail: String, +n: Nat, c: Char,
    d: {W.digits(SCon{c,SNil{}}) == True{} : Bool}, ok: Syntax(tail,n)) -> Syntax(SCon{c,tail},1n+n):
  match c:
    case Chr{+x}:
      (nonempty,within,digits) = ok
      +in_range : {Bool.and(U32.is_le(48,x),U32.is_le(x,57)) == True{} : Bool} =
        digit_range(Bool.and(U32.is_le(48,x),U32.is_le(x,57)),d)
      ({==},N.succ_le_succ(String.length(tail),n,within),
        (%Equal.sym(Bool,Bool.and(U32.is_le(48,x),U32.is_le(x,57)),True{},in_range) : {Bool.and(_,W.digits(tail)) == True{} : Bool}; digits))

def valid_digit(d: Nat, h: N.lt(d,10n)) -> {W.digits(SCon{Local.Radix.digit(U32.from_nat(d)),SNil{}}) == True{} : Bool}:
  match d:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n+ +p:
      Empty.absurd({W.digits(SCon{Local.Radix.digit(U32.from_nat(10n+p)),SNil{}}) == True{} : Bool},
        N.lt_irrefl(p)(N.lt_of_lt_of_le(p,0n,p,h,N.zero_le(p))))

def quotient_bound(+q: Nat, +base: Nat, +r: Nat, +w: Nat, +limit: Nat,
    b: {base == 10n : Nat}, e: {Nat.add(Nat.mul(q,base),r) == w : Nat}, h: N.lt(w,Nat.mul(10n,limit))) -> N.lt(q,limit):
  +qb = Nat.mul(q,base)
  +prod = Nat.mul(10n,limit)
  +room = N.lt_of_le_of_lt(qb,w,prod,(%e : N.le(qb,_); N.le_add_right(qb,r)),h)
  N.lt_of_mul_lt_mul_right(q,limit,10n,
    (%N.mul_comm(10n,limit) : N.lt(Nat.mul(q,10n),_)
     %b : N.lt(Nat.mul(q,_),prod)
     room))

def Truth(b: Bool) -> Type:
  match b:
    case True{}: Unit
    case False{}: Empty

def false_true(ab: {False{} == True{} : Bool}) -> Empty:
  %Equal.sym(Bool,False{},True{},ab) : Truth(_)
  Unit{}

def zero_impossible(+n: Nat, +w: Word(n), le: N.lt(Word.to_nat(n,w),1n),
    z: {M.Int.is_zero(n,w) == False{} : Bool}) -> Empty:
  +zero = Radix.zero_fuel(n,w,le)
  +far : {False{} == True{} : Bool} = (
    %z : {_ == True{} : Bool}
    %Equal.sym(Word(n),w,Word.zero(n),zero) : {M.Int.is_zero(n,_) == True{} : Bool}
    %Equal.sym(Bool,M.Int.is_zero(n,Word.zero(n)),Nat.is_eq(Word.to_nat(n,Word.zero(n)),0n),Div.word_zero_test(n,Word.zero(n))) : {_ == True{} : Bool}
    %Equal.sym(Nat,Word.to_nat(n,Word.zero(n)),0n,L.word_zero_nat(n)) : {Nat.is_eq(_,0n) == True{} : Bool}
    {==})
  false_true(far)

def singleton(c: Char, valid: {W.digits(SCon{c,SNil{}}) == True{} : Bool}) -> Syntax(SCon{c,SNil{}},1n):
  ({==},{==},valid)

def remaining(f: Nat, z: Bool, +budget: Nat, +n: Nat, +b: Word(n), +w: Word(n), +acc: String, +count: Nat,
    qr: Word(n) & Word(n), +base: {Word.to_nat(n,b) == 10n : Nat}, +positive: N.lt(0n,Word.to_nat(n,b)),
    spec: Div.div_spec(n,n,w,b,qr), +ready: {M.Int.is_zero(n,w) == z : Bool}, room: N.lt(Word.to_nat(n,w),Nat.pow(10n,budget)),
    syntax: Syntax(acc,count)) -> Syntax(M.Int.show.go(f,n,b,acc,z,qr),Nat.add(budget,count)):
  match f z budget:
    case 0n _ _: enlarge(acc,count,Nat.add(budget,count),N.le_add_left(count,budget),syntax)
    case 1n+p True{} _: enlarge(acc,count,Nat.add(budget,count),N.le_add_left(count,budget),syntax)
    case 1n+p False{} 0n:
      Empty.absurd(Syntax(M.Int.show.go(1n+p,n,b,acc,False{},qr),count),zero_impossible(n,w,room,ready))
    case 1n+ +p False{} 1n+ +k:
      (+q,+r) = qr
      (decomp,rem) = spec
      +qn = Word.to_nat(n,q)
      +rn = Word.to_nat(n,r)
      +c = Local.Radix.digit(U32.from_nat(rn))
      +next : String = SCon{c,acc}
      +next_z = M.Int.is_zero(n,q)
      +digit = valid_digit(rn,(%base : N.lt(rn,_); rem))
      +bound = quotient_bound(qn,Word.to_nat(n,b),rn,Word.to_nat(n,w),Nat.pow(10n,k),base,decomp,room)
      %N.add_succ(k,count) : Syntax(M.Int.show.go(p,n,b,next,next_z,M.Int.udivmod.go(n,q,n,b)),_)
      remaining(p,next_z,k,n,b,q,next,1n+count,M.Int.udivmod.go(n,q,n,b),base,positive,
        Div.div_word(n,n,q,b,positive),{==},bound,add_digit(acc,count,c,digit,syntax))

def first(+f: Nat, +k: Nat, +n: Nat, +b: Word(n), +w: Word(n), qr: Word(n) & Word(n),
    +base: {Word.to_nat(n,b) == 10n : Nat}, +positive: N.lt(0n,Word.to_nat(n,b)),
    spec: Div.div_spec(n,n,w,b,qr), room: N.lt(Word.to_nat(n,w),Nat.pow(10n,1n+k))) ->
    Syntax(M.Int.show.go(1n+f,n,b,SNil{},False{},qr),1n+k):
  (+q,+r) = qr
  (decomp,rem) = spec
  +qn = Word.to_nat(n,q)
  +rn = Word.to_nat(n,r)
  +c = Local.Radix.digit(U32.from_nat(rn))
  +next : String = SCon{c,SNil{}}
  +digit = valid_digit(rn,(%base : N.lt(rn,_); rem))
  +bound = quotient_bound(qn,Word.to_nat(n,b),rn,Word.to_nat(n,w),Nat.pow(10n,k),base,decomp,room)
  +same = Equal.trans(Nat,Nat.add(k,1n),1n+Nat.add(k,0n),1n+k,N.add_succ(k,0n),Equal.cong(Nat,Nat,x => 1n+x,Nat.add(k,0n),k,N.add_zero(k)))
  %same : Syntax(M.Int.show.go(f,n,b,next,M.Int.is_zero(n,q),M.Int.udivmod.go(n,q,n,b)),_)
  remaining(f,M.Int.is_zero(n,q),k,n,b,q,next,1n,M.Int.udivmod.go(n,q,n,b),base,positive,
    Div.div_word(n,n,q,b,positive),{==},bound,singleton(c,digit))

def unsigned_syntax(+f: Nat, +k: Nat, +w: Word(1n+f), +room: N.lt(Word.to_nat(1n+f,w),Nat.pow(10n,1n+k)),
    +radix: N.lt(10n,L.pow2(1n+f))) ->
    Syntax(M.Int.show.u(1n+f,M.Int.bits(1n+f,10n),w),1n+k):
  +n : Nat = 1n+f
  +b = M.Int.bits(n,10n)
  +base = Radix.bits_small(n,10n,radix)
  +positive : N.lt(0n,Word.to_nat(n,b)) = (%Equal.sym(Nat,Word.to_nat(n,b),10n,base) : N.lt(0n,_); {==})
  first(f,k,n,b,w,M.Int.udivmod.go(n,w,n,b),base,positive,Div.div_word(n,n,w,b,positive),room)

def local_syntax(+k: Nat, +w: Word(64n), +nonnegative: {M.Int.msb(64n,w) == False{} : Bool},
    room: N.lt(Word.to_nat(64n,w),Nat.pow(10n,1n+k))) ->
    Syntax(M.Int.show(64n,True{},10,w),1n+k):
  %Equal.sym(Bool,M.Int.msb(64n,w),False{},nonnegative) :
    Syntax(M.Int.show.if(_,64n,M.Int.bits(64n,10n),w),1n+k)
  unsigned_syntax(63n,k,w,room,radix_room(63n,{==}))

def shown_syntax(+k: Nat, +w: Int.W64, +nonnegative: {Int.I64.is_neg(Int.I64{w}) == False{} : Bool},
    room: N.lt(Int.W64.to_nat(w),Nat.pow(10n,1n+k))) ->
    Syntax(Int.I64.show(Int.I64{w}),1n+k):
  %Equal.sym(String,Int.I64.show(Int.I64{w}),M.Int.show(64n,True{},10,H.word(w)),Text.ref_show(True{},10,w)) : Syntax(_,1n+k)
  local_syntax(k,H.word(w),
    Equal.trans(Bool,M.Int.msb(64n,H.word(w)),Int.W64.msb(w),False{},Equal.sym(Bool,Int.W64.msb(w),M.Int.msb(64n,H.word(w)),Shift.ref_msb(w)),nonnegative),
    (%Shift.ref_to_nat(w) : N.lt(_,Nat.pow(10n,1n+k)); room))

def parsed(+w: Int.W64, ok: Syntax(Int.I64.show(Int.I64{w}),18n)) ->
    {W.ts.read(Int.I64.show(Int.I64{w})) == Done{Int.I64{w}} : Result<&1,&1,W.Err,Int.I64>}:
  (nonempty,width,digits) = ok
  +s = Int.I64.show(Int.I64{w})
  +n = String.length(s)
  +bound : {Bool.and(Bool.and(Nat.is_lt(0n,n),Nat.is_le(n,18n)),W.digits(s)) == True{} : Bool} = (
    %Equal.sym(Bool,Nat.is_lt(0n,n),True{},nonempty) : {Bool.and(Bool.and(_,Nat.is_le(n,18n)),W.digits(s)) == True{} : Bool}
    %Equal.sym(Bool,Nat.is_le(n,18n),True{},width) : {Bool.and(Bool.and(True{},_),W.digits(s)) == True{} : Bool}
    digits)
  %Equal.sym(Bool,Bool.and(Bool.and(Nat.is_lt(0n,n),Nat.is_le(n,18n)),W.digits(s)),True{},bound) :
    {W.ts.some(_,Int.I64.read(s)) == Done{Int.I64{w}} : Result<&1,&1,W.Err,Int.I64>}
  %Equal.sym(Maybe<&2,Int.I64>,Int.I64.read(s),Some{Int.I64{w}},readback(w)) :
    {W.ts.some(True{},_) == Done{Int.I64{w}} : Result<&1,&1,W.Err,Int.I64>}
  {==}

def timestamp(+w: Int.W64, +nonnegative: {Int.I64.is_neg(Int.I64{w}) == False{} : Bool},
    room: N.lt(Int.W64.to_nat(w),Nat.pow(10n,18n))) ->
    {W.ts.read(Int.I64.show(Int.I64{w})) == Done{Int.I64{w}} : Result<&1,&1,W.Err,Int.I64>}:
  parsed(w,shown_syntax(17n,w,nonnegative,room))
