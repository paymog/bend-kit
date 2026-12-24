import Base
import ./window.bend as W
import ./LAWS.bend as Laws
import ../int/LAWS.bend as IntLaws
import ../int/word-model.bend as M
import ../int/PROOF.bend as CheckedInt
import ../int/word-proof.bend as IntProof
import ../int/hub/halves-proof.bend as H
import ../int/hub/halves-shift-proof.bend as Shift
import ../lemmas/lemmas.bend as L
import bend-kit-int@0.3.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/nat.bend as N

def distance(+a: Nat, +b: Nat) -> Nat:
  Nat.add(Nat.sub(a,b),Nat.sub(b,a))

def xor_zero(n: Nat, +w: Word(n)) -> {Word.xor(n,w,Word.zero(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+ +p WCon{False{},+t}: Equal.cong(Word(p),Word(1n+p),v => WCon{False{},v},Word.xor(p,t,Word.zero(p)),t,xor_zero(p,t))
    case 1n+ +p WCon{True{},+t}: Equal.cong(Word(p),Word(1n+p),v => WCon{True{},v},Word.xor(p,t,Word.zero(p)),t,xor_zero(p,t))

def rank_word(t: Int.I64) -> {Word.to_nat(64n,H.word(W.ordered(t))) == Laws.rank(t) : Nat}:
  match t:
    case Int.I64{Int.W64{U32{+hi},U32{+lo}}}:
      +flip = Word.xor(32n,hi,M.Int.min(32n,True{}))
      +n = U32.to_nat(U32{lo})
      %Shift.ref_to_nat(W.ordered(Int.I64{Int.W64{U32{hi},U32{lo}}})) : {_ == Nat.add(n,Int.W64.scale(32n,IntLaws.signed_rank(31n,hi))) : Nat}
      %IntProof.xor_sign(31n,hi) : {Int.W64.to_nat(W.ordered(Int.I64{Int.W64{U32{hi},U32{lo}}})) == Nat.add(n,Int.W64.scale(32n,_)) : Nat}
      %L.u32_to_nat_word(flip) : {Int.W64.to_nat(W.ordered(Int.I64{Int.W64{U32{hi},U32{lo}}})) == Nat.add(n,Int.W64.scale(32n,_)) : Nat}
      Equal.cong(Word(32n),Nat,v => Nat.add(U32.to_nat(U32{v}),Int.W64.scale(32n,U32.to_nat(U32{flip}))),Word.xor(32n,lo,Word.zero(32n)),lo,xor_zero(32n,lo))

def tol_nat(+tol: U32) -> {Word.to_nat(64n,H.word(Int.W64{0,tol})) == U32.to_nat(tol) : Nat}:
  %Shift.ref_to_nat(Int.W64{0,tol}) : {_ == U32.to_nat(tol) : Nat}
  N.add_zero(U32.to_nat(tol))

# W.compare over 64-bit words.
def compare(order: Cmp, +now: Word(64n), +sent: Word(64n), tol: Word(64n)) -> Cmp:
  match order:
    case LT{}: W.outside(Cmp.is_gt(Word.cmp(64n,Word.sub(64n,sent,now),tol)),LT{})
    case EQ{}: EQ{}
    case GT{}: W.outside(Cmp.is_gt(Word.cmp(64n,Word.sub(64n,now,sent),tol)),GT{})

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
    {Cmp.is_eq(compare(LT{},a,b,tol)) == Nat.is_le(distance(Word.to_nat(64n,a),Word.to_nat(64n,b)),Word.to_nat(64n,tol)) : Bool}:
  +x = Word.to_nat(64n,a)
  +y = Word.to_nat(64n,b)
  %Equal.sym(Nat,Nat.sub(x,y),0n,N.sub_eq_zero_of_le(x,y,h)) :
    {Cmp.is_eq(compare(LT{},a,b,tol)) == Nat.is_le(Nat.add(_,Nat.sub(y,x)),Word.to_nat(64n,tol)) : Bool}
  bounded_sub(b,a,tol,LT{},h,{==})

def too_old(+a: Word(64n), +b: Word(64n), +tol: Word(64n),
    +h: N.le(Word.to_nat(64n,b),Word.to_nat(64n,a))) ->
    {Cmp.is_eq(compare(GT{},a,b,tol)) == Nat.is_le(distance(Word.to_nat(64n,a),Word.to_nat(64n,b)),Word.to_nat(64n,tol)) : Bool}:
  +x = Word.to_nat(64n,a)
  +y = Word.to_nat(64n,b)
  +d = Nat.sub(x,y)
  %Equal.sym(Nat,Nat.sub(y,x),0n,N.sub_eq_zero_of_le(y,x,h)) :
    {Cmp.is_eq(compare(GT{},a,b,tol)) == Nat.is_le(Nat.add(d,_),Word.to_nat(64n,tol)) : Bool}
  %Equal.sym(Nat,Nat.add(d,0n),d,N.add_zero(d)) :
    {Cmp.is_eq(compare(GT{},a,b,tol)) == Nat.is_le(_,Word.to_nat(64n,tol)) : Bool}
  bounded_sub(a,b,tol,GT{},h,{==})

def equal_gap(+x: Nat, +y: Nat, +t: Nat, xy: N.le(x,y), yx: N.le(y,x)) ->
    {True{} == Nat.is_le(distance(x,y),t) : Bool}:
  %Equal.sym(Nat,Nat.sub(x,y),0n,N.sub_eq_zero_of_le(x,y,xy)) : {True{} == Nat.is_le(Nat.add(_,Nat.sub(y,x)),t) : Bool}
  %Equal.sym(Nat,Nat.sub(y,x),0n,N.sub_eq_zero_of_le(y,x,yx)) : {True{} == Nat.is_le(Nat.add(0n,_),t) : Bool}
  Equal.sym(Bool,Nat.is_le(0n,t),True{},N.zero_le(t))

def order_case(c: Cmp, +a: Word(64n), +b: Word(64n), +tol: Word(64n),
    +e: {Nat.cmp(Word.to_nat(64n,a),Word.to_nat(64n,b)) == c : Cmp}) ->
    {Cmp.is_eq(compare(c,a,b,tol)) == Nat.is_le(distance(Word.to_nat(64n,a),Word.to_nat(64n,b)),Word.to_nat(64n,tol)) : Bool}:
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
    {Cmp.is_eq(compare(Word.cmp(64n,a,b),a,b,tol)) ==
      Nat.is_le(distance(Word.to_nat(64n,a),Word.to_nat(64n,b)),Word.to_nat(64n,tol)) : Bool}:
  +c = Word.cmp(64n,a,b)
  order_case(c,a,b,tol,Equal.sym(Cmp,c,Nat.cmp(Word.to_nat(64n,a),Word.to_nat(64n,b)),L.word_cmp_nat(64n,a,b)))

def ref_compare(c: Cmp, +a: Int.W64, +b: Int.W64, +tol: Int.W64) ->
    {W.compare(c,a,b,tol) == compare(c,H.word(a),H.word(b),H.word(tol)) : Cmp}:
  match c:
    case EQ{}: {==}
    case LT{}:
      +l = W.compare(LT{},a,b,tol)
      %H.ref_sub(b,a) : {l == W.outside(Cmp.is_gt(Word.cmp(64n,_,H.word(tol))),LT{}) : Cmp}
      %H.ref_ucmp(Int.W64.sub(b,a),tol) : {l == W.outside(Cmp.is_gt(_),LT{}) : Cmp}
      {==}
    case GT{}:
      +l = W.compare(GT{},a,b,tol)
      %H.ref_sub(a,b) : {l == W.outside(Cmp.is_gt(Word.cmp(64n,_,H.word(tol))),GT{}) : Cmp}
      %H.ref_ucmp(Int.W64.sub(a,b),tol) : {l == W.outside(Cmp.is_gt(_),GT{}) : Cmp}
      {==}

def exact(+tol: U32, +now: Int.I64, +sent: Int.I64) ->
    {Cmp.is_eq(W.check(tol,now,sent)) == Nat.is_le(distance(Laws.rank(now),Laws.rank(sent)),U32.to_nat(tol)) : Bool}:
  +a = W.ordered(now)
  +b = W.ordered(sent)
  +t : Int.W64 = Int.W64{0,tol}
  +l = Cmp.is_eq(W.check(tol,now,sent))
  %rank_word(now) : {l == Nat.is_le(distance(_,Laws.rank(sent)),U32.to_nat(tol)) : Bool}
  %rank_word(sent) : {l == Nat.is_le(distance(Word.to_nat(64n,H.word(a)),_),U32.to_nat(tol)) : Bool}
  %tol_nat(tol) : {l == Nat.is_le(distance(Word.to_nat(64n,H.word(a)),Word.to_nat(64n,H.word(b))),_) : Bool}
  %compare_math(H.word(a),H.word(b),H.word(t)) : {l == _ : Bool}
  %H.ref_ucmp(a,b) : {l == Cmp.is_eq(compare(_,H.word(a),H.word(b),H.word(t))) : Bool}
  Equal.cong(Cmp,Bool,Cmp.is_eq,W.check(tol,now,sent),compare(Int.W64.ucmp(a,b),H.word(a),H.word(b),H.word(t)),ref_compare(Int.W64.ucmp(a,b),a,b,t))

# Direction
# ---------

def zero_gt(t: Nat) -> {False{} == Nat.is_gt(0n,t) : Bool}:
  match t:
    case 0n: {==}
    case 1n+p: {==}

def no_gap(+x: Nat, +y: Nat, +t: Nat, h: N.le(x,y)) -> {False{} == Nat.is_gt(Nat.sub(x,y),t) : Bool}:
  %Equal.sym(Nat,Nat.sub(x,y),0n,N.sub_eq_zero_of_le(x,y,h)) : {False{} == Nat.is_gt(_,t) : Bool}
  zero_gt(t)

def gap(+a: Word(64n), +b: Word(64n), +tol: Word(64n), h: N.le(Word.to_nat(64n,b),Word.to_nat(64n,a))) ->
    {Cmp.is_gt(Word.cmp(64n,Word.sub(64n,a,b),tol)) == Nat.is_gt(Nat.sub(Word.to_nat(64n,a),Word.to_nat(64n,b)),Word.to_nat(64n,tol)) : Bool}:
  +sub = Word.sub(64n,a,b)
  %exact_sub(64n,a,b,h) : {Cmp.is_gt(Word.cmp(64n,sub,tol)) == Nat.is_gt(_,Word.to_nat(64n,tol)) : Bool}
  %L.word_cmp_nat(64n,sub,tol) : {Cmp.is_gt(Word.cmp(64n,sub,tol)) == Cmp.is_gt(_) : Bool}
  {==}

def gt_side(over: Bool) -> {Cmp.is_gt(W.outside(over,GT{})) == over : Bool}:
  match over:
    case True{}: {==}
    case False{}: {==}

def lt_side(over: Bool) -> {Cmp.is_lt(W.outside(over,LT{})) == over : Bool}:
  match over:
    case True{}: {==}
    case False{}: {==}

def not_gt_side(over: Bool) -> {Cmp.is_gt(W.outside(over,LT{})) == False{} : Bool}:
  match over:
    case True{}: {==}
    case False{}: {==}

def not_lt_side(over: Bool) -> {Cmp.is_lt(W.outside(over,GT{})) == False{} : Bool}:
  match over:
    case True{}: {==}
    case False{}: {==}

def old_case(c: Cmp, +a: Word(64n), +b: Word(64n), +tol: Word(64n), +e: {Nat.cmp(Word.to_nat(64n,a),Word.to_nat(64n,b)) == c : Cmp}) ->
    {Cmp.is_gt(compare(c,a,b,tol)) == Nat.is_gt(Nat.sub(Word.to_nat(64n,a),Word.to_nat(64n,b)),Word.to_nat(64n,tol)) : Bool}:
  match c:
    case LT{}:
      +x = Word.to_nat(64n,a)
      +y = Word.to_nat(64n,b)
      +over = Cmp.is_gt(Word.cmp(64n,Word.sub(64n,b,a),tol))
      Equal.trans(Bool,Cmp.is_gt(compare(LT{},a,b,tol)),False{},Nat.is_gt(Nat.sub(x,y),Word.to_nat(64n,tol)),not_gt_side(over),no_gap(x,y,Word.to_nat(64n,tol),(%Equal.sym(Cmp,Nat.cmp(x,y),LT{},e) : {Cmp.is_le(_) == True{} : Bool}; {==})))
    case EQ{}:
      +x = Word.to_nat(64n,a)
      +y = Word.to_nat(64n,b)
      no_gap(x,y,Word.to_nat(64n,tol),(%Equal.sym(Cmp,Nat.cmp(x,y),EQ{},e) : {Cmp.is_le(_) == True{} : Bool}; {==}))
    case GT{}:
      +x = Word.to_nat(64n,a)
      +y = Word.to_nat(64n,b)
      +over = Cmp.is_gt(Word.cmp(64n,Word.sub(64n,a,b),tol))
      Equal.trans(Bool,Cmp.is_gt(compare(GT{},a,b,tol)),over,Nat.is_gt(Nat.sub(x,y),Word.to_nat(64n,tol)),gt_side(over),gap(a,b,tol,N.le_of_not_lt(x,y,(%Equal.sym(Cmp,Nat.cmp(x,y),GT{},e) : {Cmp.is_lt(_) == False{} : Bool}; {==}))))

def new_case(c: Cmp, +a: Word(64n), +b: Word(64n), +tol: Word(64n), +e: {Nat.cmp(Word.to_nat(64n,a),Word.to_nat(64n,b)) == c : Cmp}) ->
    {Cmp.is_lt(compare(c,a,b,tol)) == Nat.is_gt(Nat.sub(Word.to_nat(64n,b),Word.to_nat(64n,a)),Word.to_nat(64n,tol)) : Bool}:
  match c:
    case LT{}:
      +x = Word.to_nat(64n,a)
      +y = Word.to_nat(64n,b)
      +over = Cmp.is_gt(Word.cmp(64n,Word.sub(64n,b,a),tol))
      Equal.trans(Bool,Cmp.is_lt(compare(LT{},a,b,tol)),over,Nat.is_gt(Nat.sub(y,x),Word.to_nat(64n,tol)),lt_side(over),gap(b,a,tol,(%Equal.sym(Cmp,Nat.cmp(x,y),LT{},e) : {Cmp.is_le(_) == True{} : Bool}; {==})))
    case EQ{}:
      +x = Word.to_nat(64n,a)
      +y = Word.to_nat(64n,b)
      no_gap(y,x,Word.to_nat(64n,tol),N.le_of_not_lt(x,y,(%Equal.sym(Cmp,Nat.cmp(x,y),EQ{},e) : {Cmp.is_lt(_) == False{} : Bool}; {==})))
    case GT{}:
      +x = Word.to_nat(64n,a)
      +y = Word.to_nat(64n,b)
      +over = Cmp.is_gt(Word.cmp(64n,Word.sub(64n,a,b),tol))
      Equal.trans(Bool,Cmp.is_lt(compare(GT{},a,b,tol)),False{},Nat.is_gt(Nat.sub(y,x),Word.to_nat(64n,tol)),not_lt_side(over),no_gap(y,x,Word.to_nat(64n,tol),N.le_of_not_lt(x,y,(%Equal.sym(Cmp,Nat.cmp(x,y),GT{},e) : {Cmp.is_lt(_) == False{} : Bool}; {==}))))

def check_words(+tol: U32, +now: Int.I64, +sent: Int.I64) ->
    {W.check(tol,now,sent) == compare(Word.cmp(64n,H.word(W.ordered(now)),H.word(W.ordered(sent))),H.word(W.ordered(now)),H.word(W.ordered(sent)),H.word(Int.W64{0,tol})) : Cmp}:
  +a = W.ordered(now)
  +b = W.ordered(sent)
  %H.ref_ucmp(a,b) : {W.check(tol,now,sent) == compare(_,H.word(a),H.word(b),H.word(Int.W64{0,tol})) : Cmp}
  ref_compare(Int.W64.ucmp(a,b),a,b,Int.W64{0,tol})

def old(+tol: U32, +now: Int.I64, +sent: Int.I64) ->
    {Cmp.is_gt(W.check(tol,now,sent)) == Nat.is_gt(Nat.sub(Laws.rank(now),Laws.rank(sent)),U32.to_nat(tol)) : Bool}:
  +a = H.word(W.ordered(now))
  +b = H.word(W.ordered(sent))
  +t = H.word(Int.W64{0,tol})
  +c = Word.cmp(64n,a,b)
  +l = Cmp.is_gt(W.check(tol,now,sent))
  %rank_word(now) : {l == Nat.is_gt(Nat.sub(_,Laws.rank(sent)),U32.to_nat(tol)) : Bool}
  %rank_word(sent) : {l == Nat.is_gt(Nat.sub(Word.to_nat(64n,a),_),U32.to_nat(tol)) : Bool}
  %tol_nat(tol) : {l == Nat.is_gt(Nat.sub(Word.to_nat(64n,a),Word.to_nat(64n,b)),_) : Bool}
  %old_case(c,a,b,t,Equal.sym(Cmp,c,Nat.cmp(Word.to_nat(64n,a),Word.to_nat(64n,b)),L.word_cmp_nat(64n,a,b))) : {l == _ : Bool}
  Equal.cong(Cmp,Bool,Cmp.is_gt,W.check(tol,now,sent),compare(c,a,b,t),check_words(tol,now,sent))

def new(+tol: U32, +now: Int.I64, +sent: Int.I64) ->
    {Cmp.is_lt(W.check(tol,now,sent)) == Nat.is_gt(Nat.sub(Laws.rank(sent),Laws.rank(now)),U32.to_nat(tol)) : Bool}:
  +a = H.word(W.ordered(now))
  +b = H.word(W.ordered(sent))
  +t = H.word(Int.W64{0,tol})
  +c = Word.cmp(64n,a,b)
  +l = Cmp.is_lt(W.check(tol,now,sent))
  %rank_word(now) : {l == Nat.is_gt(Nat.sub(Laws.rank(sent),_),U32.to_nat(tol)) : Bool}
  %rank_word(sent) : {l == Nat.is_gt(Nat.sub(_,Word.to_nat(64n,a)),U32.to_nat(tol)) : Bool}
  %tol_nat(tol) : {l == Nat.is_gt(Nat.sub(Word.to_nat(64n,b),Word.to_nat(64n,a)),_) : Bool}
  %new_case(c,a,b,t,Equal.sym(Cmp,c,Nat.cmp(Word.to_nat(64n,a),Word.to_nat(64n,b)),L.word_cmp_nat(64n,a,b))) : {l == _ : Bool}
  Equal.cong(Cmp,Bool,Cmp.is_lt,W.check(tol,now,sent),compare(c,a,b,t),check_words(tol,now,sent))
