import Base
import ./decimal-fix-proof.bend as Fix
import ./decimal-printer-band-proof.bend as Index
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-reader-align-proof.bend as Word
import ./decimal-estimate-bounds-proof.bend as Bounds
import ./decimal-estimate-margin-proof.bend as Margin
import ./decimal-estimate-word-proof.bend as Estimate
import ./trunc-proof.bend as Trunc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def add_one(+k: U32,+cap: Nat,+x: Nat,word: {L.pow2(32n) == cap : Nat},rank: {U32.to_nat(k) == x : Nat},fit: N.lt(Nat.add(x,1n),cap)) ->
    {U32.to_nat(U32.add(k,1)) == 1n+x : Nat}:
  Equal.trans(Nat,U32.to_nat(U32.add(k,1)),Nat.add(x,1n),1n+x,
    Word.add_width(k,1,x,1n,cap,word,rank,{==},fit),N.add_comm(x,1n))

def add_start(+x: Nat,+p: Nat) -> {Nat.add(1n+x,p) == Nat.add(x,1n+p) : Nat}:
  Equal.trans(Nat,Nat.add(1n+x,p),Nat.add(Nat.add(x,1n),p),Nat.add(x,1n+p),
    Equal.cong(Nat,Nat,t => Nat.add(t,p),1n+x,Nat.add(x,1n),N.add_comm(1n,x)),N.add_assoc(x,1n,p))

def up(n: Nat,+k: U32,+x: Nat,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},rank: {U32.to_nat(k) == x : Nat},
    +fit: N.le(Nat.add(x,n),2099n)) -> {U32.to_nat(Fix.moved_index(n,True{},k)) == Nat.add(x,n) : Nat}:
  match n:
    case 0n: Equal.trans(Nat,U32.to_nat(k),x,Nat.add(x,0n),rank,N.add_zero_sym(x))
    case 1n+ +p:
      +a = Nat.add(x,1n)
      +b = Nat.add(x,1n+p)
      +e = add_start(x,p)
      +room = Index.word_fit(a,cap,word,N.le_trans(a,b,2099n,N.add_le_add_left(1n,1n+p,x,N.le_add_right(1n,p)),fit))
      +next = up(p,U32.add(k,1),1n+x,cap,word,add_one(k,cap,x,word,rank,room),(%Equal.sym(Nat,Nat.add(1n+x,p),b,e) : N.le(_,2099n); fit))
      Equal.trans(Nat,U32.to_nat(Fix.moved_index(1n+p,True{},k)),Nat.add(1n+x,p),b,next,e)

def sub_one(+k: U32,+x: Nat,+rank: {U32.to_nat(k) == 1n+x : Nat}) -> {U32.to_nat(U32.sub(k,1)) == x : Nat}:
  +h : N.le(U32.to_nat(1),U32.to_nat(k)) = (%Equal.sym(Nat,U32.to_nat(k),1n+x,rank) : N.le(1n,_); N.le_add_right(1n,x))
  Equal.trans(Nat,U32.to_nat(U32.sub(k,1)),Nat.sub(U32.to_nat(k),1n),x,L.u32_sub_nat(k,1,h),
    Equal.trans(Nat,Nat.sub(U32.to_nat(k),1n),Nat.sub(x,0n),x,
      Equal.cong(Nat,Nat,t => Nat.sub(t,1n),U32.to_nat(k),1n+x,rank),N.sub_zero(x)))

def pred_fit(x: Nat,+p: Nat,fit: N.le(1n+p,x)) -> N.le(p,Nat.sub(x,1n)):
  match x:
    case 0n: Empty.absurd(N.le(p,0n),Trunc.false_true(fit))
    case 1n+ +q:
      Equal.trans(Bool,Nat.is_le(p,Nat.sub(q,0n)),Nat.is_le(p,q),True{},
        Equal.cong(Nat,Bool,j => Nat.is_le(p,j),Nat.sub(q,0n),q,N.sub_zero(q)),fit)

def pred_rank(x: Nat,+p: Nat,fit: N.le(1n+p,x)) -> {x == 1n+Nat.sub(x,1n) : Nat}:
  match x:
    case 0n: Empty.absurd({0n == 1n : Nat},Trunc.false_true(fit))
    case 1n+ +q: Equal.cong(Nat,Nat,j => 1n+j,q,Nat.sub(q,0n),Equal.sym(Nat,Nat.sub(q,0n),q,N.sub_zero(q)))

def down(n: Nat,+k: U32,+x: Nat,+rank: {U32.to_nat(k) == x : Nat},+fit: N.le(n,x)) ->
    {Nat.add(U32.to_nat(Fix.moved_index(n,False{},k)),n) == x : Nat}:
  match n:
    case 0n: Equal.trans(Nat,Nat.add(U32.to_nat(k),0n),U32.to_nat(k),x,N.add_zero(U32.to_nat(k)),rank)
    case 1n+ +p:
      +next = U32.sub(k,1)
      +y = Nat.sub(x,1n)
      +q = U32.to_nat(Fix.moved_index(p,False{},next))
      +e = pred_rank(x,p,fit)
      +nk = sub_one(k,y,Equal.trans(Nat,U32.to_nat(k),x,1n+y,rank,e))
      +tail = down(p,next,y,nk,pred_fit(x,p,fit))
      Equal.trans(Nat,Nat.add(q,1n+p),1n+Nat.add(q,p),x,Equal.sym(Nat,1n+Nat.add(q,p),Nat.add(q,1n+p),add_start(q,p)),
        Equal.trans(Nat,1n+Nat.add(q,p),1n+y,x,Equal.cong(Nat,Nat,j => 1n+j,Nat.add(q,p),y,tail),Equal.sym(Nat,x,1n+y,e)))

def add_swap(+a: Nat,+b: Nat,+c: Nat) -> {Nat.add(a,Nat.add(b,c)) == Nat.add(b,Nat.add(a,c)) : Nat}:
  Equal.trans(Nat,Nat.add(a,Nat.add(b,c)),Nat.add(Nat.add(a,b),c),Nat.add(b,Nat.add(a,c)),
    Equal.sym(Nat,Nat.add(Nat.add(a,b),c),Nat.add(a,Nat.add(b,c)),N.add_assoc(a,b,c)),
    Equal.trans(Nat,Nat.add(Nat.add(a,b),c),Nat.add(Nat.add(b,a),c),Nat.add(b,Nat.add(a,c)),
      Equal.cong(Nat,Nat,x => Nat.add(x,c),Nat.add(a,b),Nat.add(b,a),N.add_comm(a,b)),N.add_assoc(b,a,c)))

def balance(+k0: Nat,+k: Nat,+p: Nat,+q: Nat,+u: Nat,+d: Nat,+bias: Nat,
    seed: {Nat.add(q,bias) == Nat.add(p,k0) : Nat},position: {Nat.add(k,d) == Nat.add(k0,u) : Nat}) ->
    {Nat.add(Nat.add(q,u),bias) == Nat.add(Nat.add(p,d),k) : Nat}:
  +r = Nat.add(q,bias)
  +s = Nat.add(p,k0)
  +a = Nat.add(Nat.add(q,u),bias)
  +b = Nat.add(Nat.add(p,d),k)
  +x = Nat.add(s,u)
  +y = Nat.add(p,Nat.add(k0,u))
  +z = Nat.add(p,Nat.add(k,d))
  +l = Equal.trans(Nat,a,Nat.add(r,u),x,
    Equal.trans(Nat,a,Nat.add(q,Nat.add(u,bias)),Nat.add(r,u),N.add_assoc(q,u,bias),
      Equal.trans(Nat,Nat.add(q,Nat.add(u,bias)),Nat.add(q,Nat.add(bias,u)),Nat.add(r,u),
        Equal.cong(Nat,Nat,j => Nat.add(q,j),Nat.add(u,bias),Nat.add(bias,u),N.add_comm(u,bias)),
        Equal.sym(Nat,Nat.add(r,u),Nat.add(q,Nat.add(bias,u)),N.add_assoc(q,bias,u)))),
    Equal.cong(Nat,Nat,j => Nat.add(j,u),r,s,seed))
  +m = Equal.trans(Nat,x,y,z,N.add_assoc(p,k0,u),
    Equal.cong(Nat,Nat,j => Nat.add(p,j),Nat.add(k0,u),Nat.add(k,d),Equal.sym(Nat,Nat.add(k,d),Nat.add(k0,u),position)))
  Equal.trans(Nat,a,x,b,l,Equal.trans(Nat,x,z,b,m,
    Equal.trans(Nat,z,Nat.add(p,Nat.add(d,k)),b,
      Equal.cong(Nat,Nat,j => Nat.add(p,j),Nat.add(k,d),Nat.add(d,k),N.add_comm(k,d)),
      Equal.sym(Nat,b,Nat.add(p,Nat.add(d,k)),N.add_assoc(p,d,k)))))

def lower(+k: Nat,small: Bool,test: {Nat.is_lt(k,70n) == small : Bool},fit: N.le(735n,Nat.mul(k,10n))) -> N.le(70n,k):
  match small:
    case False{}: N.le_of_not_lt(k,70n,test)
    case True{}:
      +p = Nat.mul(k,10n)
      +below = N.lt_of_le_of_lt(p,700n,735n,N.mul_le_mul_right(k,70n,10n,N.le_of_lt(k,70n,test)),{==})
      Empty.absurd(N.le(70n,k),Trunc.false_true(Equal.trans(Bool,False{},Nat.is_lt(p,735n),True{},
        Equal.sym(Bool,Nat.is_lt(p,735n),False{},N.not_lt_of_le(735n,p,fit)),below)))

def start_range(+x: U32,+k: Nat,x_fit: N.le(U32.to_nat(x),2099n),
    proof: Margin.Between<k,U32.to_nat(x),10n,3n,735n,812n>) -> N.le(70n,k) & N.le(k,710n):
  Margin.Between{lo,hi} = proof
  +n = U32.to_nat(x)
  +t = Nat.mul(n,3n)
  +p = Nat.mul(k,10n)
  +klo = N.le_trans(735n,Nat.add(t,735n),p,N.le_add_left(735n,t),lo)
  +khi = N.le_trans(p,Nat.add(t,812n),7109n,hi,N.add_le_add_right(t,6297n,812n,N.mul_le_mul_right(n,2099n,3n,x_fit)))
  (lower(k,Nat.is_lt(k,70n),{==},klo),
    N.le_of_lt_succ(k,710n,N.lt_of_mul_lt_mul_right(k,711n,10n,N.lt_of_le_of_lt(p,7109n,7110n,khi,{==}))))

def from_margins(+x: U32,+fit: N.le(U32.to_nat(x),2099n),proof: Index.Margins(x)) ->
    N.le(70n,U32.to_nat(Estimate.estimate(78913,x))) & N.le(U32.to_nat(Estimate.estimate(78913,x)),710n):
  (_,narrow) = proof
  start_range(x,U32.to_nat(Estimate.estimate(78913,x)),fit,narrow)

def initial(+be: U32,+bits: U32,+cap: Nat,+word: {L.pow2(32n) == cap : Nat},
    e_limit: N.le(U32.to_nat(be),2046n),b_limit: N.le(U32.to_nat(bits),53n)) ->
    N.le(70n,U32.to_nat(Index.kword(be,bits))) & N.le(U32.to_nat(Index.kword(be,bits)),710n):
  +x = U32.add(be,bits)
  +r = Nat.add(U32.to_nat(be),U32.to_nat(bits))
  +fit = Index.x_fit(U32.to_nat(be),U32.to_nat(bits),e_limit,b_limit)
  +value = Estimate.add_rank(be,bits,U32.to_nat(bits),cap,word,{==},Index.word_fit(r,cap,word,fit))
  +inside : N.le(U32.to_nat(x),2099n) = (%Equal.sym(Nat,U32.to_nat(x),r,value) : N.le(_,2099n); fit)
  from_margins(x,inside,Bounds.exact(x,inside))

type Position<-k0: U32,-k: U32,-u: Nat,-d: Nat> is Data:
  Position{movement: {Nat.add(U32.to_nat(k),d) == Nat.add(U32.to_nat(k0),u) : Nat},
    lower: N.le(66n,U32.to_nat(k)),upper: N.le(U32.to_nat(k),714n)}

def moved_range(+k0: U32,+k: U32,+u: Nat,+d: Nat,+position: {Nat.add(U32.to_nat(k),d) == Nat.add(U32.to_nat(k0),u) : Nat},
    low: N.le(70n,U32.to_nat(k0)),up: N.le(Nat.add(U32.to_nat(k0),u),714n),dr: N.le(d,4n)) -> Position<k0,k,u,d>:
  +m = U32.to_nat(k)
  +n = U32.to_nat(k0)
  +a = Nat.add(m,d)
  +b = Nat.add(n,u)
  +c = Nat.add(m,4n)
  +left : N.le(70n,a) = (%Equal.sym(Nat,a,b,position) : N.le(70n,_); N.le_trans(70n,n,b,low,N.le_add_right(n,u)))
  +bottom = Equal.trans(Bool,Nat.is_le(66n,m),Nat.is_le(Nat.add(66n,4n),c),True{},N.add_le_add_iff_right(66n,m,4n),
    N.le_trans(70n,a,c,left,N.add_le_add_left(d,4n,m,dr)))
  +right : N.le(a,714n) = (%Equal.sym(Nat,a,b,position) : N.le(_,714n); up)
  Position{position,bottom,N.le_trans(m,a,714n,N.le_add_right(m,d),right)}

def after_up(+k0: U32,+k: U32,+u: Nat,+d: Nat,+low: N.le(70n,U32.to_nat(k0)),
    up_fit: N.le(Nat.add(U32.to_nat(k0),u),714n),+dr: N.le(d,4n),
    rank: {U32.to_nat(Fix.moved_index(u,True{},k0)) == Nat.add(U32.to_nat(k0),u) : Nat},
    moves: {k == Fix.moved_index(d,False{},Fix.moved_index(u,True{},k0)) : U32}) -> Position<k0,k,u,d>:
  +i = Fix.moved_index(u,True{},k0)
  +j = Fix.moved_index(d,False{},i)
  +n = U32.to_nat(k0)
  +p = Nat.add(n,u)
  +down_fit = N.le_trans(d,4n,p,dr,N.le_trans(4n,70n,p,{==},N.le_trans(70n,n,p,low,N.le_add_right(n,u))))
  +e = Equal.cong(U32,Nat,x => Nat.add(U32.to_nat(x),d),k,j,moves)
  moved_range(k0,k,u,d,Equal.trans(Nat,Nat.add(U32.to_nat(k),d),Nat.add(U32.to_nat(j),d),p,e,
    down(d,i,p,rank,down_fit)),low,up_fit,dr)

def moved(+k0: U32,+k: U32,+u: Nat,+d: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},
    lo: N.le(70n,U32.to_nat(k0)),hi: N.le(U32.to_nat(k0),710n),ur: N.le(u,4n),dr: N.le(d,4n),
    moves: {k == Fix.moved_index(d,False{},Fix.moved_index(u,True{},k0)) : U32}) -> Position<k0,k,u,d>:
  +n = U32.to_nat(k0)
  +p = Nat.add(n,u)
  +fit = N.add_le_add(n,u,710n,4n,hi,ur)
  after_up(k0,k,u,d,lo,fit,dr,up(u,k0,n,cap,word,{==},N.le_trans(p,714n,2099n,fit,{==})),moves)

def decimal_balance(+k0: U32,+k: U32,+u: Nat,+d: Nat,motion: {Nat.add(U32.to_nat(k),d) == Nat.add(U32.to_nat(k0),u) : Nat},
    split: Offset.Offset<k0,400,U32.is_ge(k0,400)>) ->
    {Nat.add(Nat.add(Offset.plus(k0,400),u),400n) == Nat.add(Nat.add(Offset.minus(k0,400),d),U32.to_nat(k)) : Nat}:
  Offset.Offset{equation,_,_} = split
  balance(U32.to_nat(k0),U32.to_nat(k),Offset.minus(k0,400),Offset.plus(k0,400),u,d,400n,equation,motion)
