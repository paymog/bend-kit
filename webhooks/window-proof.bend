import Base
import ./window.bend as W
import ./int-bridge-proof.bend as Bridge
import ../int/word-model.bend as M
import ./LAWS.bend as Laws
import ../int/PROOF.bend as IntProof
import ../int/word-proof.bend as WordProof
import ../lemmas/lemmas.bend as L
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/nat.bend as N

def distance(+a: Nat, +b: Nat) -> Nat:
  Nat.add(Nat.sub(a,b),Nat.sub(b,a))

def rank_word(t: Int.I64) -> {Word.to_nat(64n,W.ordered(t)) == Laws.rank(t) : Nat}:
  match t:
    case Int.I64{w}: WordProof.xor_sign(63n,w)

def ext_nil(m: Nat) -> {Word.to_nat(m,M.Int.ext(m,0n,False{},WNil{})) == 0n : Nat}:
  match m:
    case 0n: {==}
    case 1n+ +p:
      +tail = M.Int.ext(p,0n,False{},WNil{})
      Equal.trans(Nat,Word.to_nat(1n+p,WCon{False{},tail}),L.bit(False{},Word.to_nat(p,tail)),0n,
        L.to_nat_con(p,False{},tail),Equal.cong(Nat,Nat,x => L.bit(False{},x),Word.to_nat(p,tail),0n,ext_nil(p)))

def ext_nat(+m: Nat, +n: Nat, w: Word(n)) ->
    {Word.to_nat(Nat.add(n,m),M.Int.ext(Nat.add(n,m),n,False{},w)) == Word.to_nat(n,w) : Nat}:
  match n w:
    case 0n WNil{}: ext_nil(m)
    case 1n+ +k WCon{+h,+t}:
      +r = M.Int.ext(Nat.add(k,m),k,False{},t)
      Equal.trans(Nat,Word.to_nat(1n+Nat.add(k,m),WCon{h,r}),L.bit(h,Word.to_nat(Nat.add(k,m),r)),Word.to_nat(1n+k,WCon{h,t}),
        Equal.sym(Nat,L.bit(h,Word.to_nat(Nat.add(k,m),r)),Word.to_nat(1n+Nat.add(k,m),WCon{h,r}),L.to_nat_con(Nat.add(k,m),h,r)),
        Equal.trans(Nat,L.bit(h,Word.to_nat(Nat.add(k,m),r)),L.bit(h,Word.to_nat(k,t)),Word.to_nat(1n+k,WCon{h,t}),
          Equal.cong(Nat,Nat,x => L.bit(h,x),Word.to_nat(Nat.add(k,m),r),Word.to_nat(k,t),ext_nat(m,k,t)),
          L.to_nat_con(k,h,t)))

def exact_sub(+n: Nat, +a: Word(n), +b: Word(n), h: N.le(Word.to_nat(n,b),Word.to_nat(n,a))) ->
    {Word.to_nat(n,Word.sub(n,a,b)) == Nat.sub(Word.to_nat(n,a),Word.to_nat(n,b)) : Nat}:
  L.word_sub_nat(n,a,b,h)

def outside_pass(over: Bool, c: Cmp, no_tie: {Cmp.is_eq(c) == False{} : Bool}) ->
    {Cmp.is_eq(W.outside(over,c)) == Bool.not(over) : Bool}:
  match over:
    case True{}: no_tie
    case False{}: {==}

def not_gt(c: Cmp) -> {Bool.not(Cmp.is_gt(c)) == Cmp.is_le(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def bounded_sub(+a: Word(64n), +b: Word(64n), +tol: Word(64n), +c: Cmp,
    ordered: N.le(Word.to_nat(64n,b),Word.to_nat(64n,a)), not_tie: {Cmp.is_eq(c) == False{} : Bool}) ->
    {Cmp.is_eq(W.outside(Cmp.is_gt(Word.cmp(64n,Word.sub(64n,a,b),tol)),c)) ==
      Nat.is_le(Nat.sub(Word.to_nat(64n,a),Word.to_nat(64n,b)),Word.to_nat(64n,tol)) : Bool}:
  +sub = Word.sub(64n,a,b)
  +cmp = Word.cmp(64n,sub,tol)
  %exact_sub(64n,a,b,ordered) :
    {Cmp.is_eq(W.outside(Cmp.is_gt(cmp),c)) == Nat.is_le(_,Word.to_nat(64n,tol)) : Bool}
  %L.word_cmp_nat(64n,sub,tol) : {Cmp.is_eq(W.outside(Cmp.is_gt(cmp),c)) == Cmp.is_le(_) : Bool}
  %not_gt(cmp) : {Cmp.is_eq(W.outside(Cmp.is_gt(cmp),c)) == _ : Bool}
  outside_pass(Cmp.is_gt(cmp),c,not_tie)

def too_new(+a: Word(64n), +b: Word(64n), +tol: Word(64n),
    +h: N.le(Word.to_nat(64n,a),Word.to_nat(64n,b))) ->
    {Cmp.is_eq(W.compare(LT{},a,b,tol)) == Nat.is_le(distance(Word.to_nat(64n,a),Word.to_nat(64n,b)),Word.to_nat(64n,tol)) : Bool}:
  +x = Word.to_nat(64n,a)
  +y = Word.to_nat(64n,b)
  %Equal.sym(Nat,Nat.sub(x,y),0n,N.sub_eq_zero_of_le(x,y,h)) :
    {Cmp.is_eq(W.compare(LT{},a,b,tol)) == Nat.is_le(Nat.add(_,Nat.sub(y,x)),Word.to_nat(64n,tol)) : Bool}
  bounded_sub(b,a,tol,LT{},h,{==})

def too_old(+a: Word(64n), +b: Word(64n), +tol: Word(64n),
    +h: N.le(Word.to_nat(64n,b),Word.to_nat(64n,a))) ->
    {Cmp.is_eq(W.compare(GT{},a,b,tol)) == Nat.is_le(distance(Word.to_nat(64n,a),Word.to_nat(64n,b)),Word.to_nat(64n,tol)) : Bool}:
  +x = Word.to_nat(64n,a)
  +y = Word.to_nat(64n,b)
  +d = Nat.sub(x,y)
  %Equal.sym(Nat,Nat.sub(y,x),0n,N.sub_eq_zero_of_le(y,x,h)) :
    {Cmp.is_eq(W.compare(GT{},a,b,tol)) == Nat.is_le(Nat.add(d,_),Word.to_nat(64n,tol)) : Bool}
  %Equal.sym(Nat,Nat.add(d,0n),d,N.add_zero(d)) :
    {Cmp.is_eq(W.compare(GT{},a,b,tol)) == Nat.is_le(_,Word.to_nat(64n,tol)) : Bool}
  bounded_sub(a,b,tol,GT{},h,{==})

def equal_gap(+x: Nat, +y: Nat, +t: Nat, xy: N.le(x,y), yx: N.le(y,x)) ->
    {True{} == Nat.is_le(distance(x,y),t) : Bool}:
  %Equal.sym(Nat,Nat.sub(x,y),0n,N.sub_eq_zero_of_le(x,y,xy)) : {True{} == Nat.is_le(Nat.add(_,Nat.sub(y,x)),t) : Bool}
  %Equal.sym(Nat,Nat.sub(y,x),0n,N.sub_eq_zero_of_le(y,x,yx)) : {True{} == Nat.is_le(Nat.add(0n,_),t) : Bool}
  Equal.sym(Bool,Nat.is_le(0n,t),True{},N.zero_le(t))

def order_case(c: Cmp, +a: Word(64n), +b: Word(64n), +tol: Word(64n),
    +e: {Nat.cmp(Word.to_nat(64n,a),Word.to_nat(64n,b)) == c : Cmp}) ->
    {Cmp.is_eq(W.compare(c,a,b,tol)) == Nat.is_le(distance(Word.to_nat(64n,a),Word.to_nat(64n,b)),Word.to_nat(64n,tol)) : Bool}:
  match c:
    case LT{}:
      too_new(a,b,tol,(%Equal.sym(Cmp,Nat.cmp(Word.to_nat(64n,a),Word.to_nat(64n,b)),LT{},e) : {Cmp.is_le(_) == True{} : Bool}; {==}))
    case GT{}:
      +x = Word.to_nat(64n,a)
      +y = Word.to_nat(64n,b)
      too_old(a,b,tol,N.le_of_not_lt(x,y,(%Equal.sym(Cmp,Nat.cmp(x,y),GT{},e) : {Cmp.is_lt(_) == False{} : Bool}; {==})))
    case EQ{}:
      +x = Word.to_nat(64n,a)
      +y = Word.to_nat(64n,b)
      equal_gap(x,y,Word.to_nat(64n,tol),
        (%Equal.sym(Cmp,Nat.cmp(x,y),EQ{},e) : {Cmp.is_le(_) == True{} : Bool}; {==}),
        N.le_of_not_lt(x,y,(%Equal.sym(Cmp,Nat.cmp(x,y),EQ{},e) : {Cmp.is_lt(_) == False{} : Bool}; {==})))

def compare_math(+a: Word(64n), +b: Word(64n), +tol: Word(64n)) ->
    {Cmp.is_eq(W.compare(Word.cmp(64n,a,b),a,b,tol)) ==
      Nat.is_le(distance(Word.to_nat(64n,a),Word.to_nat(64n,b)),Word.to_nat(64n,tol)) : Bool}:
  +c = Word.cmp(64n,a,b)
  order_case(c,a,b,tol,Equal.sym(Cmp,c,Nat.cmp(Word.to_nat(64n,a),Word.to_nat(64n,b)),L.word_cmp_nat(64n,a,b)))

def tol_nat(+tol: U32) -> {Word.to_nat(64n,W.tolerance(tol)) == U32.to_nat(tol) : Nat}:
  match tol:
    case U32{+w}:
      %Equal.sym(Word(64n),Int.Int.ext(64n,32n,False{},w),M.Int.ext(64n,32n,False{},w),Bridge.ext(64n,32n,False{},w)) :
        {Word.to_nat(64n,_) == Word.to_nat(32n,w) : Nat}
      ext_nat(32n,32n,w)

def exact(+tol: U32, +now: Int.I64, +sent: Int.I64) ->
    {Cmp.is_eq(W.check(tol,now,sent)) == Nat.is_le(distance(Laws.rank(now),Laws.rank(sent)),U32.to_nat(tol)) : Bool}:
  +x = Word.to_nat(64n,W.ordered(now))
  +y = Word.to_nat(64n,W.ordered(sent))
  %rank_word(now) : {Cmp.is_eq(W.check(tol,now,sent)) == Nat.is_le(distance(_,Laws.rank(sent)),U32.to_nat(tol)) : Bool}
  %rank_word(sent) : {Cmp.is_eq(W.check(tol,now,sent)) == Nat.is_le(distance(x,_),U32.to_nat(tol)) : Bool}
  %tol_nat(tol) : {Cmp.is_eq(W.check(tol,now,sent)) == Nat.is_le(distance(x,y),_) : Bool}
  compare_math(W.ordered(now),W.ordered(sent),W.tolerance(tol))
