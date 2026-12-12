import Base
import ./f64.bend as F
import ./decimal-reader-word-band-proof.bend as WordBand
import ./decimal-quotient-word-proof.bend as W
import ./decimal-reader-left-proof.bend as Shift
import ../bits/field-proof.bend as Field
import ./decimal-reader-boundary-proof.bend as Boundary
import ./round-remainder-proof.bend as Rem
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def edge(+d: Nat,+k: Nat) -> Nat:
  Nat.mul(L.pow2(k),d)

type Band<-n: Nat,-d: Nat,-k: Nat> is Data:
  Band{lo: N.le(edge(d,k),n),hi: N.lt(n,edge(d,1n+k))}

def floor_band(+q: Nat,+n: Nat,+d: Nat,+r: Nat,+k: Nat,+balance: {Nat.add(Nat.mul(q,d),r) == n : Nat},
    lo: N.le(L.pow2(k),q),hi: N.lt(q,L.pow2(1n+k)),fit: N.lt(r,d)) -> Band<n,d,k>:
  +s = Nat.mul(q,d)
  +p = Nat.add(s,r)
  Band{(%balance : N.le(edge(d,k),_);
      N.le_trans(edge(d,k),s,p,N.mul_le_mul_right(L.pow2(k),q,d,lo),N.le_add_right(s,r))),
    (%balance : N.lt(_,edge(d,1n+k)); Rem.rem_lt(d,q,r,L.pow2(1n+k),hi,fit))}

def edge_order(+d: Nat,+a: Nat,+b: Nat,h: N.le(a,b)) -> N.le(edge(d,a),edge(d,b)):
  N.mul_le_mul_right(L.pow2(a),L.pow2(b),d,Shift.power_le(Nat.is_lt(a,b),a,b,{==},h))

def no_earlier(+n: Nat,+d: Nat,+a: Nat,+b: Nat,strict: N.lt(a,b),finish: N.lt(n,edge(d,1n+a)),start: N.le(edge(d,b),n)) -> Empty:
  +small = edge(d,1n+a)
  +big = edge(d,b)
  +le = edge_order(d,1n+a,b,N.succ_le_of_lt(a,b,strict))
  N.lt_irrefl(n)(N.lt_of_lt_of_le(n,small,n,finish,N.le_trans(small,big,n,le,start)))

def unique_at(c: Cmp,+n: Nat,+d: Nat,+a: Nat,+b: Nat,test: {Nat.cmp(a,b) == c : Cmp},x: Band<n,d,a>,y: Band<n,d,b>) -> {a == b : Nat}:
  match c x y:
    case EQ{} Band{lo,hi} Band{start,finish}: Rem.eq_cmp(a,b,test)
    case LT{} Band{lo,hi} Band{start,finish}:
      Empty.absurd({a == b : Nat},no_earlier(n,d,a,b,Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(a,b),LT{},test),hi,start))
    case GT{} Band{lo,hi} Band{start,finish}:
      Empty.absurd({a == b : Nat},no_earlier(n,d,b,a,Rem.reverse_lt(a,b,test),finish,lo))

def unique(+n: Nat,+d: Nat,+a: Nat,+b: Nat,x: Band<n,d,a>,y: Band<n,d,b>) -> {a == b : Nat}:
  unique_at(Nat.cmp(a,b),n,d,a,b,{==},x,y)

type Located<-n: Nat,-d: Nat,-observed: Maybe<&2,U32>> is Type:
  Located{top: U32,floor: Nat,index: {U32.to_nat(top) == floor : Nat},actual: {observed == Some{top} : Maybe<&2,U32>},
    band: Band<n,d,floor>}

def locate(+q: Nat,+n: Nat,+d: Nat,+r: Nat,+observed: Maybe<&2,U32>,pos: N.lt(0n,q),balance: {Nat.add(Nat.mul(q,d),r) == n : Nat},
    fit: N.lt(r,d),word: WordBand.At<q,observed>) -> Located<n,d,observed>:
  match word:
    case WordBand.Unset{rank,actual}:
      Empty.absurd(Located<n,d,observed>,N.lt_zero(0n,(%rank : N.lt(0n,_); pos)))
    case WordBand.Seen{top,+k,index,seen,lo,hi,room}:
      Located{top,k,index,seen,floor_band(q,n,d,r,k,balance,lo,hi,fit)}

def reader(+base: Nat,+w: F.W4,+n: Nat,+d: Nat,+r: Nat,word: {L.pow2(32n) == base : Nat},
    square: {L.pow2(64n) == Nat.mul(base,base) : Nat},cube: {L.pow2(96n) == Nat.mul(Nat.mul(base,base),base) : Nat},
    pos: N.lt(0n,W.rank(w,base)),balance: {Nat.add(Nat.mul(W.rank(w,base),d),r) == n : Nat},fit: N.lt(r,d)) ->
    Located<n,d,F.W4.msb(w)>:
  locate(W.rank(w,base),n,d,r,F.W4.msb(w),pos,balance,fit,WordBand.exact(base,w,word,square,cube))

def observed_at(+n: Nat,+d: Nat,+found: Maybe<&2,U32>,+expect: U32,band: Band<n,d,U32.to_nat(expect)>,
    measured: Located<n,d,found>) -> {found == Some{expect} : Maybe<&2,U32>}:
  Located{+top,+k,index,actual,known} = measured
  +same = unique(n,d,k,U32.to_nat(expect),known,band)
  +word = L.u32_to_nat_inj(top,expect,Equal.trans(Nat,U32.to_nat(top),k,U32.to_nat(expect),index,same))
  Equal.trans(Maybe<&2,U32>,found,Some{top},Some{expect},actual,
    Equal.cong(U32,Maybe<&2,U32>,w => Some{w},top,expect,word))

def observed(+base: Nat,+w: F.W4,+n: Nat,+d: Nat,+r: Nat,+expect: U32,word: {L.pow2(32n) == base : Nat},
    square: {L.pow2(64n) == Nat.mul(base,base) : Nat},cube: {L.pow2(96n) == Nat.mul(Nat.mul(base,base),base) : Nat},
    pos: N.lt(0n,W.rank(w,base)),balance: {Nat.add(Nat.mul(W.rank(w,base),d),r) == n : Nat},fit: N.lt(r,d),
    band: Band<n,d,U32.to_nat(expect)>) -> {F.W4.msb(w) == Some{expect} : Maybe<&2,U32>}:
  observed_at(n,d,F.W4.msb(w),expect,band,reader(base,w,n,d,r,word,square,cube,pos,balance,fit))

def scaled_edge(+d: Nat,+k: Nat,+z: Nat) -> {edge(Nat.mul(d,z),k) == Nat.mul(edge(d,k),z) : Nat}:
  Equal.sym(Nat,Nat.mul(edge(d,k),z),edge(Nat.mul(d,z),k),N.mul_assoc(L.pow2(k),d,z))

def scaled(+n: Nat,+d: Nat,+k: Nat,+z: Nat,pos: N.lt(0n,z),band: Band<n,d,k>) -> Band<Nat.mul(n,z),Nat.mul(d,z),k>:
  Band{lo,hi} = band
  Band{(%Equal.sym(Nat,edge(Nat.mul(d,z),k),Nat.mul(edge(d,k),z),scaled_edge(d,k,z)) : N.le(_,Nat.mul(n,z));
      N.mul_le_mul_right(edge(d,k),n,z,lo)),
    (%Equal.sym(Nat,edge(Nat.mul(d,z),1n+k),Nat.mul(edge(d,1n+k),z),scaled_edge(d,1n+k,z)) : N.lt(Nat.mul(n,z),_);
      %Equal.sym(Bool,Nat.is_lt(Nat.mul(n,z),Nat.mul(edge(d,1n+k),z)),Nat.is_lt(n,edge(d,1n+k)),Boundary.below_scaled(False{},n,edge(d,1n+k),z,pos)) : {_ == True{} : Bool};
      hi)}

def shift_edge(+d: Nat,+k: Nat,+s: Nat) -> {edge(d,Nat.add(k,s)) == Nat.mul(edge(d,k),L.pow2(s)) : Nat}:
  +a = L.pow2(k)
  +b = L.pow2(s)
  %Equal.sym(Nat,L.pow2(Nat.add(k,s)),Nat.mul(a,b),Field.pow2_add(k,s)) : {Nat.mul(_,d) == Nat.mul(Nat.mul(a,d),b) : Nat}
  Equal.trans(Nat,Nat.mul(Nat.mul(a,b),d),Nat.mul(a,Nat.mul(b,d)),Nat.mul(Nat.mul(a,d),b),N.mul_assoc(a,b,d),
    Equal.trans(Nat,Nat.mul(a,Nat.mul(b,d)),Nat.mul(a,Nat.mul(d,b)),Nat.mul(Nat.mul(a,d),b),
      Equal.cong(Nat,Nat,t => Nat.mul(a,t),Nat.mul(b,d),Nat.mul(d,b),N.mul_comm(b,d)),
      Equal.sym(Nat,Nat.mul(Nat.mul(a,d),b),Nat.mul(a,Nat.mul(d,b)),N.mul_assoc(a,d,b))))

def shifted(+n: Nat,+d: Nat,+k: Nat,+s: Nat,band: Band<n,d,k>) -> Band<Nat.mul(n,L.pow2(s)),d,Nat.add(k,s)>:
  Band{lo,hi} = band
  +f = L.pow2(s)
  Band{(%Equal.sym(Nat,edge(d,Nat.add(k,s)),Nat.mul(edge(d,k),f),shift_edge(d,k,s)) : N.le(_,Nat.mul(n,f));
      N.mul_le_mul_right(edge(d,k),n,f,lo)),
    (%Equal.sym(Nat,edge(d,1n+Nat.add(k,s)),Nat.mul(edge(d,1n+k),f),shift_edge(d,1n+k,s)) : N.lt(Nat.mul(n,f),_);
      %Equal.sym(Bool,Nat.is_lt(Nat.mul(n,f),Nat.mul(edge(d,1n+k),f)),Nat.is_lt(n,edge(d,1n+k)),Boundary.below_scaled(False{},n,edge(d,1n+k),f,Field.pow2_pos(s))) : {_ == True{} : Bool};
      hi)}

def rescale_index(+n: Nat,+d: Nat,+c: Nat,+e: Nat,+k: Nat,+j: Nat,+s: Nat,
    +left_pos: N.lt(0n,d),right_pos: N.lt(0n,e),
    cross: {Nat.mul(Nat.mul(n,L.pow2(s)),e) == Nat.mul(c,d) : Nat},
    native: Band<n,d,k>,midpoint: Band<c,e,j>) -> {Nat.add(k,s) == j : Nat}:
  +num = Nat.mul(Nat.mul(n,L.pow2(s)),e)
  +den = Nat.mul(d,e)
  +known : Band<num,den,j> = (
    %Equal.sym(Nat,num,Nat.mul(c,d),cross) : Band<_,den,j>
    %Equal.sym(Nat,den,Nat.mul(e,d),N.mul_comm(d,e)) : Band<Nat.mul(c,d),_,j>
    scaled(c,e,j,d,left_pos,midpoint))
  unique(num,den,Nat.add(k,s),j,scaled(Nat.mul(n,L.pow2(s)),d,Nat.add(k,s),e,right_pos,shifted(n,d,k,s,native)),known)
