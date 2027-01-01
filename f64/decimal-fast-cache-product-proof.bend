import Base
import ./f64.bend as F
import ./powers.bend as Pow
import ./decimal-add-proof.bend as Add
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-div10-proof.bend as D
import ./decimal-large-shift-proof.bend as Width
import ./decimal-mul-acc-proof.bend as Mul
import ./decimal-nearest-proof.bend as W2
import ./decimal-pack-proof.bend as Zero
import ./decimal-printer-band-proof.bend as Index
import ./decimal-quotient-word-proof.bend as W4
import ./decimal-wide-add-proof.bend as Sum
import ./decimal-whole-shift-proof.bend as Whole
import ./round-remainder-proof.bend as Rem
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def block(+cap: Nat) -> Nat: Nat.mul(cap,cap)
def two(+w: F.W4) -> F.W2:
  match w:
    case F.W4{a,b,_,_}: F.W2{a,b}

def tail(+w: F.W4) -> F.W2:
  match w:
    case F.W4{_,_,c,d}: F.W2{c,d}

def put(w: F.W2) -> F.W4:
  match w:
    case F.W2{a,b}: F.W4{0,0,a,b}

def at_block(+cap: Nat,w: F.W4) -> {W4.rank(w,cap) == D.push(block(cap),W2.rank(cap,two(w)),W2.rank(cap,tail(w))) : Nat}:
  match w:
    case F.W4{a,b,c,d}: Mul.group(cap,a,b,c,d)

def placed(+cap: Nat,w: F.W2) -> {W4.rank(put(w),cap) == W2.rank(cap,w) : Nat}:
  match w:
    case F.W2{_,_}: {==}

def add_block(+cap: Nat) -> {Nat.mul(block(cap),block(cap)) == Sum.capacity(cap) : Nat}:
  +p = block(cap)
  +a = Nat.mul(p,p)
  +b = Nat.mul(cap,Nat.mul(cap,p))
  Equal.trans(Nat,a,b,Sum.capacity(cap),N.mul_assoc(cap,cap,p),
    Equal.cong(Nat,Nat,j => Nat.mul(cap,j),Nat.mul(cap,p),Nat.mul(p,cap),N.mul_comm(cap,p)))

def width_two(+cap: Nat,word: {L.pow2(32n) == cap : Nat}) -> N.le(2n,block(cap)):
  +h = N.succ_le_of_lt(1n,cap,Index.word_fit(1n,cap,word,{==}))
  +le : N.le(cap,block(cap)) = (%N.one_mul(cap) : N.le(_,block(cap)); N.mul_le_mul_right(1n,cap,cap,N.le_trans(1n,2n,cap,{==},h)))
  N.le_trans(2n,cap,block(cap),h,le)

def narrow_low(+b: Nat,+m: Nat,+p: Nat,+u: Nat,+r: Nat,split: {D.push(b,u,r) == Nat.mul(m,p) : Nat},
    pos: N.lt(0n,m),p_fit: N.lt(p,b)) -> N.lt(u,m):
  +q = Nat.mul(u,b)
  +t = D.push(b,u,r)
  +v = Nat.mul(m,p)
  +o = Nat.mul(m,b)
  +lt = Cell.times_right_lt(p,b,m,pos,p_fit)
  N.lt_of_mul_lt_mul_right(u,m,b,N.lt_of_le_of_lt(q,t,o,N.le_add_right(q,r),D.lt_at(t,v,o,split,lt)))

def product_room(+m: Nat,+hi: Nat,+u: Nat,+b: Nat,m_fit: N.lt(m,b),h_fit: N.lt(hi,b),u_fit: N.lt(u,m),two_fit: N.le(2n,b)) ->
    N.lt(Nat.add(Nat.add(Nat.mul(m,hi),u),2n),Nat.mul(b,b)):
  +p = Nat.add(Nat.mul(m,hi),u)
  +q = Nat.mul(m,b)
  +r = Nat.add(q,b)
  +z = Nat.mul(b,b)
  +e = N.mul_comm(hi,m)
  +lt : N.lt(p,q) = (%e : N.lt(Nat.add(_,u),q); %N.mul_comm(b,m) : N.lt(Nat.add(Nat.mul(hi,m),u),_); Rem.rem_lt(m,hi,u,b,h_fit,u_fit))
  +step = N.add_lt_add_right(p,q,2n,lt)
  +a = N.add_le_add_left(2n,b,q,two_fit)
  +last = Cell.le_left_at(r,Nat.mul(1n+m,b),z,Equal.sym(Nat,Nat.mul(1n+m,b),r,N.succ_mul(m,b)),
    N.mul_le_mul_right(1n+m,b,b,N.succ_le_of_lt(m,b,m_fit)))
  N.lt_of_lt_of_le(Nat.add(p,2n),Nat.add(q,2n),z,step,N.le_trans(Nat.add(q,2n),r,z,a,last))

def reconstruct(+b: Nat,+m: Nat,+hi: Nat,+lo: Nat,+u: Nat,+r: Nat,eq: {D.push(b,u,r) == Nat.mul(m,lo) : Nat}) ->
    {D.push(b,Nat.add(Nat.mul(m,hi),u),r) == Nat.mul(m,D.push(b,hi,lo)) : Nat}:
  +a = Nat.mul(m,hi)
  +t = Nat.mul(a,b)
  +s = Nat.mul(u,b)
  +x = Nat.mul(m,lo)
  +p = Nat.mul(m,Nat.mul(hi,b))
  +out = Nat.mul(m,D.push(b,hi,lo))
  Equal.trans(Nat,D.push(b,Nat.add(a,u),r),Nat.add(Nat.add(t,s),r),out,
    Equal.cong(Nat,Nat,j => Nat.add(j,r),Nat.mul(Nat.add(a,u),b),Nat.add(t,s),N.add_mul(a,u,b)),
    Equal.trans(Nat,Nat.add(Nat.add(t,s),r),Nat.add(t,x),out,
      Equal.trans(Nat,Nat.add(Nat.add(t,s),r),Nat.add(t,Nat.add(s,r)),Nat.add(t,x),N.add_assoc(t,s,r),
        Equal.cong(Nat,Nat,j => Nat.add(t,j),Nat.add(s,r),x,eq)),
      Equal.trans(Nat,Nat.add(t,x),Nat.add(p,x),out,Equal.cong(Nat,Nat,j => Nat.add(j,x),t,p,N.mul_assoc(m,hi,b)),
        Equal.sym(Nat,out,Nat.add(p,x),N.mul_add(m,Nat.mul(hi,b),lo)))))

def zero_endpoint_at(z: Bool,+r: Nat,ne: {Nat.is_lt(0n,r) == Bool.not(z) : Bool}) -> Cell.Endpoint(z,0n,r):
  match z:
    case True{}: N.le_antisymm(0n,r,N.zero_le(r),N.le_of_not_lt(0n,r,ne))
    case False{}: ne

def zero_endpoint(+z: Bool,+r: Nat,eq: {Nat.is_eq(r,0n) == z : Bool}) -> Cell.Endpoint(z,0n,r):
  zero_endpoint_at(z,r,Equal.trans(Bool,Nat.is_lt(0n,r),Bool.not(Nat.is_eq(r,0n)),Bool.not(z),
    Equal.sym(Bool,Bool.not(Nat.is_eq(r,0n)),Nat.is_lt(0n,r),Whole.nonzero(r)),
    Equal.cong(Bool,Bool,Bool.not,Nat.is_eq(r,0n),z,eq)))

type CachedCell<-cap: Nat,-n: Nat,-d: Nat,-out: F.Cached> is Type:
  Certified{payload: F.W4,exact: Bool,
    native: {out == F.Cached{payload,exact} : F.Cached},
    room: N.lt(Nat.add(W4.rank(payload,cap),2n),Sum.capacity(cap)),
    known: Cell.ProductCell<block(cap),W4.rank(payload,cap),d,n,exact>}

def pack_cell(+cap: Nat,+m: Nat,+p: Nat,+d: Nat,+n: Nat,+r: Nat,+expected: F.Cached,+w: F.W4,+cached: Bool,+clean: Bool,
    same: {expected == F.Cached{w,Bool.and(cached,clean)} : F.Cached},room: N.lt(Nat.add(W4.rank(w,cap),2n),Sum.capacity(cap)),
    rank: {D.push(block(cap),W4.rank(w,cap),r) == Nat.mul(m,p) : Nat},pos: N.lt(0n,m),d_pos: N.lt(0n,d),
    r_fit: N.lt(r,block(cap)),m_fit: N.lt(m,block(cap)),table: Cell.TableCell<p,d,n,cached>,flag: Cell.Endpoint(clean,0n,r)) ->
    CachedCell<cap,Nat.mul(m,n),d,expected>:
  Certified{w,Bool.and(cached,clean),same,room,Cell.exact(p,d,n,m,block(cap),W4.rank(w,cap),r,cached,clean,rank,pos,d_pos,r_fit,m_fit,table,flag)}

def sum_at(+cap: Nat,+m: Nat,+p_hi: Nat,+p_lo: Nat,+l: Nat,+r: Nat,+x: F.W4,+y: F.W2,+pow: F.W4,
    +word: {L.pow2(32n) == cap : Nat},right: {W2.rank(cap,y) == l : Nat},left: {W4.rank(x,cap) == Nat.mul(m,p_hi) : Nat},
    power: {W4.rank(pow,cap) == D.push(block(cap),p_hi,p_lo) : Nat},low: {D.push(block(cap),l,r) == Nat.mul(m,p_lo) : Nat},
    +room: N.lt(Nat.add(Nat.add(Nat.mul(m,p_hi),l),2n),Sum.capacity(cap))) ->
    N.lt(Nat.add(W4.rank(F.W4.add(x,put(y)),cap),2n),Sum.capacity(cap)) &
    {D.push(block(cap),W4.rank(F.W4.add(x,put(y)),cap),r) == Nat.mul(m,W4.rank(pow,cap)) : Nat}:
  +b = block(cap)
  +a = W4.rank(x,cap)
  +t = W4.rank(put(y),cap)
  +s = Nat.add(Nat.mul(m,p_hi),l)
  +v = Nat.add(a,t)
  +w = F.W4.add(x,put(y))
  +e0 = Equal.trans(Nat,t,W2.rank(cap,y),l,placed(cap,y),right)
  +e = Equal.trans(Nat,v,Nat.add(Nat.mul(m,p_hi),t),s,Equal.cong(Nat,Nat,j => Nat.add(j,t),a,Nat.mul(m,p_hi),left),
    Equal.cong(Nat,Nat,j => Nat.add(Nat.mul(m,p_hi),j),t,l,e0))
  +fit = D.lt_at(v,s,Sum.capacity(cap),e,N.lt_of_le_of_lt(s,Nat.add(s,2n),Sum.capacity(cap),N.le_add_right(s,2n),room))
  +result = W4.rank(w,cap)
  +rank = Equal.trans(Nat,result,v,s,Sum.exact(cap,x,put(y),word,fit),e)
  (D.lt_at(Nat.add(result,2n),Nat.add(s,2n),Sum.capacity(cap),Equal.cong(Nat,Nat,j => Nat.add(j,2n),result,s,rank),room),
    Equal.trans(Nat,D.push(b,result,r),D.push(b,s,r),Nat.mul(m,W4.rank(pow,cap)),Equal.cong(Nat,Nat,j => D.push(b,j,r),result,s,rank),
      Equal.trans(Nat,D.push(b,s,r),Nat.mul(m,D.push(b,p_hi,p_lo)),Nat.mul(m,W4.rank(pow,cap)),reconstruct(b,m,p_hi,p_lo,l,r,low),
        Equal.cong(Nat,Nat,j => Nat.mul(m,j),D.push(b,p_hi,p_lo),W4.rank(pow,cap),Equal.sym(Nat,W4.rank(pow,cap),D.push(b,p_hi,p_lo),power)))))

def bounded(+cap: Nat,+m: Nat,+p_hi: Nat,+p_lo: Nat,+l: Nat,+r: Nat,+word: {L.pow2(32n) == cap : Nat},
    m_pos: N.lt(0n,m),m_fit: N.lt(m,block(cap)),hi_fit: N.lt(p_hi,block(cap)),lo_fit: N.lt(p_lo,block(cap)),
    low: {D.push(block(cap),l,r) == Nat.mul(m,p_lo) : Nat}) -> N.lt(Nat.add(Nat.add(Nat.mul(m,p_hi),l),2n),Sum.capacity(cap)):
  +b = block(cap)
  +t = Nat.add(Nat.add(Nat.mul(m,p_hi),l),2n)
  %add_block(cap) : N.lt(t,_)
  product_room(m,p_hi,l,b,m_fit,hi_fit,narrow_low(b,m,p_lo,l,r,low,m_pos,lo_fit),width_two(cap,word))

def finish(+cap: Nat,+m: Nat,+p: Nat,+d: Nat,+n: Nat,+r: Nat,+w: F.W4,+out: F.Cached,+cached: Bool,+clean: Bool,
    choice: {out == F.Cached{w,Bool.and(cached,clean)} : F.Cached},m_pos: N.lt(0n,m),d_pos: N.lt(0n,d),
    m_fit: N.lt(m,block(cap)),r_fit: N.lt(r,block(cap)),table: Cell.TableCell<p,d,n,cached>,flag: Cell.Endpoint(clean,0n,r),
    proof: N.lt(Nat.add(W4.rank(w,cap),2n),Sum.capacity(cap)) & {D.push(block(cap),W4.rank(w,cap),r) == Nat.mul(m,p) : Nat}) ->
    CachedCell<cap,Nat.mul(m,n),d,out>:
  (hi,rank) = proof
  pack_cell(cap,m,p,d,n,r,out,w,cached,clean,choice,hi,rank,m_pos,d_pos,r_fit,m_fit,table,flag)

def low_rank(+cap: Nat,+x: Nat,+q: Nat,+w: F.W4,e: {W4.rank(w,cap) == Nat.mul(x,q) : Nat}) ->
    {D.push(block(cap),W2.rank(cap,two(w)),W2.rank(cap,tail(w))) == Nat.mul(x,q) : Nat}:
  +a = D.push(block(cap),W2.rank(cap,two(w)),W2.rank(cap,tail(w)))
  +b = W4.rank(w,cap)
  Equal.trans(Nat,a,b,Nat.mul(x,q),Equal.sym(Nat,b,a,at_block(cap,w)),e)

def packed_words(+cap: Nat,+xh: U32,+xl: U32,+a: U32,+b: U32,+c: U32,+d: U32,+ex: Bool,+num: Nat,+den: Nat,low: F.W4,
    +word: {L.pow2(32n) == cap : Nat},cap_pos: N.lt(0n,cap),+m_pos: N.lt(0n,W2.rank(cap,F.W2{xh,xl})),d_pos: N.lt(0n,den),
    upper: {W4.rank(F.mul.wide(xh,xl,a,b),cap) == Nat.mul(W2.rank(cap,F.W2{xh,xl}),W2.rank(cap,F.W2{a,b})) : Nat},
    lower: {W4.rank(low,cap) == Nat.mul(W2.rank(cap,F.W2{xh,xl}),W2.rank(cap,F.W2{c,d})) : Nat},
    table: Cell.TableCell<W4.rank(F.W4{a,b,c,d},cap),den,num,ex>) ->
    CachedCell<cap,Nat.mul(W2.rank(cap,F.W2{xh,xl}),num),den,F.Fast.mul.lo(F.W2{xh,xl},a,b,ex,low)>:
  F.W4{+u,+v,+r,+s} = low
  +x : F.W2 = F.W2{xh,xl}
  +hi : F.W2 = F.W2{a,b}
  +lo : F.W2 = F.W2{c,d}
  +low_bits : F.W4 = F.W4{u,v,r,s}
  +pwr : F.W4 = F.W4{a,b,c,d}
  +p = W4.rank(pwr,cap)
  +h = W2.rank(cap,hi)
  +l = W2.rank(cap,lo)
  +m = W2.rank(cap,x)
  +crow = W2.rank(cap,F.W2{u,v})
  +rest = W2.rank(cap,F.W2{r,s})
  +clean = Bool.and(U32.is_zero(r),U32.is_zero(s))
  +high0 = F.mul.wide(xh,xl,a,b)
  +word0 = F.W4.add(high0,F.W4{0,0,u,v})
  +state = F.Fast.mul.lo(x,a,b,ex,low_bits)
  +rem_eq = low_rank(cap,m,l,low_bits,lower)
  +x_fit = Width.push_room(cap,xh,xl,word)
  +loose = bounded(cap,m,h,l,crow,rest,word,m_pos,x_fit,Width.push_room(cap,a,b,word),Width.push_room(cap,c,d,word),rem_eq)
  finish(cap,m,p,den,num,rest,word0,state,ex,clean,{==},m_pos,d_pos,x_fit,Width.push_room(cap,r,s,word),table,
    zero_endpoint(clean,rest,Equal.sym(Bool,clean,Nat.is_eq(rest,0n),Zero.zero_rank(r,s,cap,cap_pos))),
    sum_at(cap,m,h,l,crow,rest,high0,F.W2{u,v},pwr,word,{==},upper,at_block(cap,pwr),rem_eq,loose))

def power_rank(+cap: Nat,p: Pow.Power) -> Nat:
  match p:
    case Pow.Power{a,b,c,d,_,_}: W4.rank(F.W4{a,b,c,d},cap)

def power_exact(p: Pow.Power) -> Bool:
  match p:
    case Pow.Power{_,_,_,_,_,e}: e

def native(+half: Nat,+cap: Nat,x: F.W2,p: Pow.Power,+den: Nat,+num: Nat,+radix: Add.Radix<half,cap>,
    cap_pos: N.lt(0n,cap),m_pos: N.lt(0n,W2.rank(cap,x)),d_pos: N.lt(0n,den),
    table: Cell.TableCell<power_rank(cap,p),den,num,power_exact(p)>) ->
    CachedCell<cap,Nat.mul(W2.rank(cap,x),num),den,F.Fast.mul(x,p)>:
  match x p:
    case F.W2{+xh,+xl} Pow.Power{+a,+b,+c,+d,_,ex}:
      Add.Radix{_,world,_,_} = radix
      packed_words(cap,xh,xl,a,b,c,d,ex,num,den,F.mul.wide(xh,xl,c,d),world,cap_pos,m_pos,d_pos,
        Mul.wide(half,cap,xh,xl,a,b,radix),Mul.wide(half,cap,xh,xl,c,d,radix),table)