import Base
import ./f64.bend as F
import ./decimal-digit-replay-proof.bend as Replay
import ./decimal-generator-proof.bend as Gen
import ./decimal-render-count-proof.bend as Count
import ./decimal-render-value-proof.bend as Value
import ./decimal-estimate-word-proof.bend as Word
import ./decimal-printer-packed-proof.bend as Printer
import ./decimal-printer-band-proof.bend as Index
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-fast-div10-proof.bend as D
import ./round-remainder-proof.bend as Round
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def len(+ds: List<&2,U32>) -> Nat: List.length(&2,U32,ds)

def digits_lt(ds: List<&2,U32>,ok: Replay.digits(ds)) -> N.lt(Gen.digits(ds),Gen.grid(ds)):
  match ds:
    case Nil{}: {==}
    case Con{+d,+t}:
      (head,tail) = ok
      +grid = Gen.grid(t)
      Round.rem_lt(grid,U32.to_nat(d),Gen.digits(t),10n,head,digits_lt(t,tail))

def flag_at(zero: Bool,+n: U32,test: {U32.is_zero(n) == zero : Bool},live: N.lt(0n,U32.to_nat(n))) -> {U32.is_zero(n) == False{} : Bool}:
  match zero:
    case False{}: test
    case True{}:
      +eq = Equal.cong(U32,Nat,U32.to_nat,n,0,Packed.u32_eq_true(n,0,test))
      Empty.absurd({U32.is_zero(n) == False{} : Bool},N.lt_irrefl(0n)(Floor.lt_right_at(0n,U32.to_nat(n),0n,eq,live)))

def follows(+d: U32,+t: List<&2,U32>,+n: U32,flag: {U32.is_zero(n) == False{} : Bool}) ->
    {Count.count(Con{d,t},n) == Count.count(t,U32.add(n,1)) : U32}:
  %Equal.sym(Bool,U32.is_zero(n),False{},flag) : {Count.count(t,U32.add(n,F.u01(Count.sig(_,d)))) == Count.count(t,U32.add(n,1)) : U32}
  {==}

def all_step(+d: U32,+t: List<&2,U32>,+n: U32,+next: U32,+bound: Nat,+word: {L.pow2(32n) == bound : Nat},
    live: N.lt(0n,U32.to_nat(n)),+fit: N.le(Nat.add(U32.to_nat(n),1n+len(t)),2099n),
    +next_eq: {U32.add(n,1) == next : U32},
    rec: N.lt(0n,U32.to_nat(next)) -> N.le(Nat.add(U32.to_nat(next),len(t)),2099n) -> {U32.to_nat(Count.count(t,next)) == Nat.add(U32.to_nat(next),len(t)) : Nat}) ->
    {U32.to_nat(Count.count(Con{d,t},n)) == Nat.add(U32.to_nat(n),1n+len(t)) : Nat}:
  +u = U32.to_nat(n)
  +v = U32.to_nat(next)
  +s = Nat.add(u,1n)
  +r = len(t)
  +nice = N.add_assoc(u,1n,r)
  +sum = Nat.add(u,1n+r)
  +cut = Cell.le_right_at(s,Nat.add(s,r),sum,nice,N.le_add_right(s,r))
  +ok = Index.word_fit(s,bound,word,N.le_trans(s,sum,2099n,cut,fit))
  +v_eq = Equal.trans(Nat,v,U32.to_nat(U32.add(n,1)),s,
    Equal.cong(U32,Nat,U32.to_nat,next,U32.add(n,1),Equal.sym(U32,U32.add(n,1),next,next_eq)),Word.add_rank(n,1,1n,bound,word,{==},ok))
  +rank = Equal.trans(Nat,Nat.add(v,r),Nat.add(s,r),sum,Equal.cong(Nat,Nat,j => Nat.add(j,r),v,s,v_eq),nice)
  +after = Floor.lt_right_at(0n,Nat.add(u,1n),v,Equal.sym(Nat,v,s,v_eq),
    N.lt_of_lt_of_le(0n,1n,s,{==},N.le_add_left(1n,u)))
  +new = Count.count(t,next)
  +old = Count.count(Con{d,t},n)
  +word_eq = Equal.trans(U32,old,Count.count(t,U32.add(n,1)),new,follows(d,t,n,flag_at(U32.is_zero(n),n,{==},live)),
    Equal.cong(U32,U32,j => Count.count(t,j),U32.add(n,1),next,next_eq))
  Equal.trans(Nat,U32.to_nat(old),U32.to_nat(new),sum,Equal.cong(U32,Nat,U32.to_nat,old,new,word_eq),
    Equal.trans(Nat,U32.to_nat(new),Nat.add(v,r),sum,rec(after,Cell.le_left_at(Nat.add(v,r),sum,2099n,rank,fit)),rank))

def all(ds: List<&2,U32>,+n: U32,+bound: Nat,+word: {L.pow2(32n) == bound : Nat},live: N.lt(0n,U32.to_nat(n)),fit: N.le(Nat.add(U32.to_nat(n),len(ds)),2099n)) ->
    {U32.to_nat(Count.count(ds,n)) == Nat.add(U32.to_nat(n),len(ds)) : Nat}:
  match ds:
    case Nil{}: N.add_zero_sym(U32.to_nat(n))
    case Con{+d,+t}: all_step(d,t,n,U32.add(n,1),bound,word,live,fit,{==},p => q => all(t,U32.add(n,1),bound,word,p,q))

def width(k: Nat,+v: Nat) -> Type:
  match k:
    case 0n: {v == 0n : Nat}
    case 1n+p: N.le(Nat.pow(10n,p),v) & N.lt(v,Nat.pow(10n,1n+p))

type Counted<-v: Nat,-n: U32,-budget: Nat> is Type:
  Counted{k: Nat,rank: {U32.to_nat(n) == k : Nat},fit: N.le(k,budget),band: width(k,v)}

def zero_head(+d: U32,+t: List<&2,U32>,z: {d == 0 : U32}) ->
    {Count.count(Con{d,t},0) == Count.count(t,0) : U32} & {Gen.digits(Con{d,t}) == Gen.digits(t) : Nat}:
  %Equal.sym(U32,d,0,z) : {Count.count(Con{_,t},0) == Count.count(t,0) : U32} & {Gen.digits(Con{_,t}) == Gen.digits(t) : Nat}
  ({==},{==})

def same_zero(+d: U32,+t: List<&2,U32>,proof: Counted<Gen.digits(t),Count.count(t,0),len(t)>,
    copy: {Count.count(Con{d,t},0) == Count.count(t,0) : U32} & {Gen.digits(Con{d,t}) == Gen.digits(t) : Nat}) ->
    Counted<Gen.digits(Con{d,t}),Count.count(Con{d,t},0),1n+len(t)>:
  Counted{+k,rank,fit,band} = proof
  (a,b) = copy
  Counted{k,Equal.trans(Nat,U32.to_nat(Count.count(Con{d,t},0)),U32.to_nat(Count.count(t,0)),k,
    Equal.cong(U32,Nat,U32.to_nat,Count.count(Con{d,t},0),Count.count(t,0),a),rank),
    N.le_trans(k,len(t),1n+len(t),fit,N.le_succ(len(t))),(%Equal.sym(Nat,Gen.digits(Con{d,t}),Gen.digits(t),b) : width(k,_); band)}

def first_word(+d: U32,+t: List<&2,U32>,nz: {U32.is_zero(d) == False{} : Bool}) -> {Count.count(Con{d,t},0) == Count.count(t,1) : U32}:
  %Equal.sym(Bool,U32.is_zero(d),False{},nz) : {Count.count(t,U32.add(0,F.u01(Bool.not(_)))) == Count.count(t,1) : U32}
  {==}

def start(zero: Bool,+d: U32,+t: List<&2,U32>,+bound: Nat,word: {L.pow2(32n) == bound : Nat},+fit: N.le(1n+len(t),2099n),
    +nz: {U32.is_zero(d) == zero : Bool},ok: Replay.digits(Con{d,t}),rec: Replay.digits(t) -> N.le(len(t),2099n) -> Counted<Gen.digits(t),Count.count(t,0),len(t)>) ->
    Counted<Gen.digits(Con{d,t}),Count.count(Con{d,t},0),1n+len(t)>:
  match zero:
    case True{}:
      (_,tail) = ok
      same_zero(d,t,rec(tail,N.le_trans(len(t),1n+len(t),2099n,N.le_succ(len(t)),fit)),zero_head(d,t,Packed.u32_eq_true(d,0,nz)))
    case False{}:
      (digit,tail) = ok
      +g = Gen.grid(t)
      +v = Gen.digits(Con{d,t})
      +d0 = U32.to_nat(d)
      +pow = Value.grid_length(t)
      +pos = Printer.rank_nz(Nat.is_lt(0n,d0),d,nz,{==})
      +a = Nat.mul(1n,g)
      +b = Nat.mul(d0,g)
      +lo = Cell.le_left_at(Nat.pow(10n,len(t)),g,v,Equal.sym(Nat,g,Nat.pow(10n,len(t)),pow),
        Cell.le_left_at(g,a,v,Equal.sym(Nat,a,g,N.one_mul(g)),N.le_trans(a,b,v,N.mul_le_mul_right(1n,d0,g,N.succ_le_of_lt(0n,d0,pos)),N.le_add_right(b,Gen.digits(t)))))
      +hi = Round.rem_lt(g,d0,Gen.digits(t),10n,digit,digits_lt(t,tail))
      +k : Nat = 1n+len(t)
      +rank = Equal.trans(Nat,U32.to_nat(Count.count(Con{d,t},0)),U32.to_nat(Count.count(t,1)),k,
        Equal.cong(U32,Nat,U32.to_nat,Count.count(Con{d,t},0),Count.count(t,1),first_word(d,t,nz)),all(t,1,bound,word,{==},fit))
      Counted{k,rank,N.le_refl(k),(lo,Floor.lt_right_at(v,Nat.mul(10n,g),Nat.pow(10n,k),
        Equal.cong(Nat,Nat,j => Nat.mul(10n,j),g,Nat.pow(10n,len(t)),pow),hi))}

def trimmed(ds: List<&2,U32>,+bound: Nat,+word: {L.pow2(32n) == bound : Nat},fit: N.le(len(ds),2099n),ok: Replay.digits(ds)) ->
    Counted<Gen.digits(ds),Count.count(ds,0),len(ds)>:
  match ds:
    case Nil{}: Counted{0n,{==},{==},{==}}
    case Con{+d,+t}: start(U32.is_zero(d),d,t,bound,word,fit,{==},ok,p => r => trimmed(t,bound,word,r,p))
