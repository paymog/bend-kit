import Base
import ./pure.bend as R
import ./decimal-div10-proof.bend as D
import ./decimal-mul10-proof.bend as M
import ./decimal-string-proof.bend as S
import ../bytes/append-proof.bend as P
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import ../bignum/text-ascii-proof.bend as Ascii
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def rank_lo(+cap: Nat,+h: U32,+l: U32,small: N.lt(U32.to_nat(l),cap)) -> {U32.to_nat(l) == Nat.mod(D.number(cap,h,l),cap) : Nat}:
  L.mod_unique(U32.to_nat(h),U32.to_nat(l),D.number(cap,h,l),cap,small,{==})

def rank_hi(+cap: Nat,+h: U32,+l: U32,pos: N.lt(0n,cap),small: N.lt(U32.to_nat(l),cap)) ->
    {U32.to_nat(h) == Nat.div(D.number(cap,h,l),cap) : Nat}:
  L.div_unique(cap,U32.to_nat(h),U32.to_nat(l),D.number(cap,h,l),pos,small,{==})

def word_lt(+w: U32,+cap: Nat,width: {L.pow2(32n) == cap : Nat}) -> N.lt(U32.to_nat(w),cap):
  %width : N.lt(U32.to_nat(w),_)
  L.u32_to_nat_lt(w)

def hi_inj(+cap: Nat,+h: U32,+l: U32,+a: U32,+b: U32,+width: {L.pow2(32n) == cap : Nat},+pos: N.lt(0n,cap),
    same: {D.number(cap,h,l) == D.number(cap,a,b) : Nat}) -> {h == a : U32}:
  +v = D.number(cap,h,l)
  +w = D.number(cap,a,b)
  L.u32_to_nat_inj(h,a,Equal.trans(Nat,U32.to_nat(h),Nat.div(v,cap),U32.to_nat(a),rank_hi(cap,h,l,pos,word_lt(l,cap,width)),
    (%Equal.sym(Nat,v,w,same) : {Nat.div(_,cap) == U32.to_nat(a) : Nat}; Equal.sym(Nat,U32.to_nat(a),Nat.div(w,cap),rank_hi(cap,a,b,pos,word_lt(b,cap,width))))))

def lo_inj(+cap: Nat,+h: U32,+l: U32,+a: U32,+b: U32,+width: {L.pow2(32n) == cap : Nat},
    same: {D.number(cap,h,l) == D.number(cap,a,b) : Nat}) -> {l == b : U32}:
  +v = D.number(cap,h,l)
  +w = D.number(cap,a,b)
  L.u32_to_nat_inj(l,b,Equal.trans(Nat,U32.to_nat(l),Nat.mod(v,cap),U32.to_nat(b),rank_lo(cap,h,l,word_lt(l,cap,width)),
    (%Equal.sym(Nat,v,w,same) : {Nat.mod(_,cap) == U32.to_nat(b) : Nat};
      Equal.sym(Nat,U32.to_nat(b),Nat.mod(w,cap),rank_lo(cap,a,b,word_lt(b,cap,width))))))

def step_le(+n: Nat,+d: Nat) -> N.le(n,D.pair(10n,n,d)):
  N.le_trans(n,Nat.mul(n,10n),D.pair(10n,n,d),N.le_mul_of_pos_right(n,9n),N.le_add_right(Nat.mul(n,10n),d))

def chain_le(+s: String,+from: Nat,+to: Nat,chain: S.Chain(s,from,to)) -> N.le(from,to):
  match s:
    case SNil{}:
      %Equal.sym(Nat,from,to,chain) : N.le(_,to)
      N.le_refl(to)
    case SCon{Chr{c},+t}:
      (+d,valid,seen,tail) = chain
      +n = D.pair(10n,from,U32.to_nat(d))
      N.le_trans(from,n,to,step_le(from,U32.to_nat(d)),chain_le(t,n,to,tail))

def ascii_digit(+d: U32,h: N.lt(U32.to_nat(d),10n)) -> {U32.sub(U32.add(48,d),48) == d : U32}:
  Ascii.digit.elim(r => {U32.sub(U32.add(48,r),48) == r : U32},d,h,{==},{==},{==},{==},{==},{==},{==},{==},{==},{==})

def digit_flag(+d: U32,h: N.lt(U32.to_nat(d),10n)) -> {U32.is_lt(d,10) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(d,10),Nat.is_lt(U32.to_nat(d),10n),L.u32_is_lt_nat(d,10)) : {_ == True{} : Bool}
  h

def result(+t: Tree.Tree<U32>,+h: U32,+l: U32) -> Array<U32> & U32 & U32 & Bool:
  (Tree.reify(U32,t),h,l,True{})

def read(+f: Nat,+t: Tree.Tree<U32>,+i: U32,+h: U32,+l: U32) -> Array<U32> & U32 & U32 & Bool:
  R.num.go(f,Bytes.peek(Tree.reify(U32,t),i),i,h,l,True{})

def done(+t: Tree.Tree<U32>,+i: U32,+h: U32,+l: U32,+ah: U32,+al: U32,he: {h == ah : U32},le: {l == al : U32}) ->
    {read(0n,t,i,h,l) == result(t,ah,al) : Array<U32> & U32 & U32 & Bool}:
  %Equal.sym(Array<U32> & U32,Bytes.peek(Tree.reify(U32,t),i),(Tree.reify(U32,t),P.peek(t,i)),Hub.peek(t,i)) :
    {R.num.go(0n,_,i,h,l,True{}) == result(t,ah,al) : Array<U32> & U32 & U32 & Bool}
  %he : {result(t,h,l) == result(t,_,al) : Array<U32> & U32 & U32 & Bool}
  %le : {result(t,h,l) == result(t,h,_) : Array<U32> & U32 & U32 & Bool}
  {==}

def step(+f: Nat,+t: Tree.Tree<U32>,+i: U32,+h: U32,+l: U32,+d: U32,+c: U32,+k: U32,
    k_eq: {k == 16 : U32},letter: {P.peek(t,i) == c : U32},code: {U32.sub(c,48) == d : U32},flag: {U32.is_lt(d,10) == True{} : Bool}) ->
    {read(1n+f,t,i,h,l) == read(f,t,U32.add(i,1),M.next_hi(h,l,d,k),M.next_lo(l,d,k)) : Array<U32> & U32 & U32 & Bool}:
  +j = U32.add(i,1)
  %Equal.sym(Array<U32> & U32,Bytes.peek(Tree.reify(U32,t),i),(Tree.reify(U32,t),P.peek(t,i)),Hub.peek(t,i)) :
    {R.num.go(1n+f,_,i,h,l,True{}) == read(f,t,j,M.next_hi(h,l,d,k),M.next_lo(l,d,k)) : Array<U32> & U32 & U32 & Bool}
  %Equal.sym(U32,P.peek(t,i),c,letter) :
    {R.num.go(1n+f,(Tree.reify(U32,t),_),i,h,l,True{}) == read(f,t,j,M.next_hi(h,l,d,k),M.next_lo(l,d,k)) : Array<U32> & U32 & U32 & Bool}
  %Equal.sym(U32,U32.sub(c,48),d,code) :
    {R.num.go(f,Bytes.peek(Tree.reify(U32,t),j),j,M.next_hi(h,l,_,16),M.next_lo(l,_,16),Bool.and(True{},U32.is_lt(_,10))) == read(f,t,j,M.next_hi(h,l,d,k),M.next_lo(l,d,k)) : Array<U32> & U32 & U32 & Bool}
  %Equal.sym(Bool,U32.is_lt(d,10),True{},flag) :
    {R.num.go(f,Bytes.peek(Tree.reify(U32,t),j),j,M.next_hi(h,l,d,16),M.next_lo(l,d,16),Bool.and(True{},_)) == read(f,t,j,M.next_hi(h,l,d,k),M.next_lo(l,d,k)) : Array<U32> & U32 & U32 & Bool}
  %Equal.sym(U32,k,16,k_eq) : {read(f,t,j,M.next_hi(h,l,d,16),M.next_lo(l,d,16)) == read(f,t,j,M.next_hi(h,l,d,_),M.next_lo(l,d,_)) : Array<U32> & U32 & U32 & Bool}
  {==}

def letter_value(+c: U32,+d: U32,e: {c == U32.add(48,d) : U32},h: N.lt(U32.to_nat(d),10n)) -> {U32.sub(c,48) == d : U32}:
  %Equal.sym(U32,c,U32.add(48,d),e) : {U32.sub(_,48) == d : U32}
  ascii_digit(d,h)

def cap_of(+k: U32,+b: Nat,+cap: Nat,e: D.Radix<k,b,cap>) -> {L.pow2(32n) == cap : Nat}:
  D.Radix{base,width,square,bits,pos,large} = e
  width

def loop(+s: String,+t: Tree.Tree<U32>,+i: U32,+h: U32,+l: U32,+ah: U32,+al: U32,+k: U32,+b: Nat,+cap: Nat,
    +width: {k == 16 : U32},+env: D.Radix<k,b,cap>,+pos: N.lt(0n,cap),+bounded: N.lt(D.number(cap,ah,al),Nat.mul(cap,cap)),
    +chain: S.Chain(s,D.number(cap,h,l),D.number(cap,ah,al)),reads: P.Reads(s,t,i)) ->
    {read(String.length(s),t,i,h,l) == result(t,ah,al) : Array<U32> & U32 & U32 & Bool}:
  match s:
    case SNil{}:
      +lim = cap_of(k,b,cap,env)
      done(t,i,h,l,ah,al,hi_inj(cap,h,l,ah,al,lim,pos,chain),lo_inj(cap,h,l,ah,al,lim,chain))
    case SCon{Chr{+c},+tail}:
      (+d,+small,code,+rest) = chain
      (observed,after) = reads
      +j = U32.add(i,1)
      +nh = M.next_hi(h,l,d,k)
      +nl = M.next_lo(l,d,k)
      +from = D.pair(10n,D.number(cap,h,l),U32.to_nat(d))
      +to = D.number(cap,ah,al)
      +fits = N.lt_of_le_of_lt(from,to,Nat.mul(cap,cap),chain_le(tail,from,to,rest),bounded)
      +e : {from == D.number(cap,nh,nl) : Nat} = M.exact_at(h,l,d,k,b,cap,env,small,fits)
      next : S.Chain(tail,D.number(cap,nh,nl),to) = (%e : S.Chain(tail,_,to); rest)
      +n = String.length(tail)
      Equal.trans(Array<U32> & U32 & U32 & Bool,read(1n+n,t,i,h,l),read(n,t,j,nh,nl),result(t,ah,al),
        step(n,t,i,h,l,d,c,k,width,observed,letter_value(c,d,code,small),digit_flag(d,small)),
        loop(tail,t,j,nh,nl,ah,al,k,b,cap,width,env,pos,bounded,next,after))
