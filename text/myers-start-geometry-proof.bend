import Base
import ./myers-clip-proof.bend as C
import ./myers-fill-proof.bend as Fill
import ./myers-index-probe-proof.bend as W
import ./myers-job-window-proof.bend as Job
import ./myers-segment-word-proof.bend as Word
import ./myers-window-meeting-proof.bend as Meet
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
def word(+xs: C.Chars()) -> U32: U32.from_nat(W.width(xs))
def off(+a: C.Chars(),+b: C.Chars()) -> U32: U32.add(U32.add(word(a),word(b)),2)
def size(+a: C.Chars(),+b: C.Chars()) -> Nat: 2n+Nat.add(W.width(a),W.width(b))

def small(+n: Nat,+cap: Nat,fit: N.lt(Meet.mass(n),cap)) -> N.lt(n,cap):
  N.lt_of_le_of_lt(n,Meet.mass(n),cap,N.le_add_right(n,n),fit)

def full(+xs: C.Chars(),+n: U32,+cap: Nat,bits: {U32.to_nat(n) == W.width(xs) : Nat},fit: N.lt(W.width(xs),cap)) ->
  Word.Slice<0,U32.sub(n,0),cap,xs,xs>:
  +k = U32.to_nat(n)
  +same = Equal.trans(Nat,U32.to_nat(U32.sub(n,0)),Nat.sub(k,0n),k,L.u32_sub_nat(n,0,N.zero_le(k)),N.sub_zero(k))
  Word.Slice{Nil{},Nil{},Equal.sym(C.Chars(),List.append(&2,Char,xs,Nil{}),xs,Fill.append_nil(Char,xs)),{==},
    Equal.trans(Nat,U32.to_nat(U32.sub(n,0)),k,W.width(xs),same,bits),fit}

def setup(+a: C.Chars(),+b: C.Chars(),+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},+fit: N.lt(Meet.mass(Meet.mass(size(a,b))),cap)) ->
  Job.Machine<a,b,off(a,b),cap> & Job.Segment<a,b,cap,0,word(a),0,word(b),a,b>:
  +x = W.width(a)
  +y = W.width(b)
  +mass = Nat.add(x,y)
  +all = size(a,b)
  +room = small(all,cap,small(Meet.mass(all),cap,fit))
  +massfit = N.lt_of_le_of_lt(mass,all,cap,N.le_add_left(mass,2n),room)
  +ax = N.lt_of_le_of_lt(x,mass,cap,N.le_add_right(x,y),massfit)
  +by = N.lt_of_le_of_lt(y,mass,cap,N.le_add_left(y,x),massfit)
  +nx = L.u32_to_from_nat(x,(%pow : N.lt(x,_); ax))
  +ny = L.u32_to_from_nat(y,(%pow : N.lt(y,_); by))
  +k = U32.add(word(a),word(b))
  +nk = Word.add_bound(word(a),word(b),x,y,cap,nx,ny,pow,massfit)
  +no : {U32.to_nat(off(a,b)) == all : Nat} = Equal.trans(Nat,U32.to_nat(off(a,b)),U32.to_nat(U32.add(2,k)),all,
    Equal.cong(U32,Nat,w => U32.to_nat(w),off(a,b),U32.add(2,k),U32.add_comm(k,2)),Word.add_bound(2,k,2n,mass,cap,{==},nk,pow,room))
  (Job.Machine{pow,no,(%Equal.sym(Nat,U32.to_nat(off(a,b)),all,no) : N.lt(Meet.mass(Meet.mass(_)),cap); fit)},
    Job.Segment{full(a,word(a),cap,nx,ax),full(b,word(b),cap,ny,by)})
