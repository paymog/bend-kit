import Base
import ./f64.bend as F
import ./decimal-fast-short-trace-proof.bend as Trace
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-estimate-balance-proof.bend as Balance
import ./decimal-estimate-signed-proof.bend as Signed
import ./decimal-printer-band-proof.bend as Index
import ./decimal-render-cursor-proof.bend as Cursor
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./trunc-proof.bend as Trunc
import bend-mathlib@0.8.0.0/nat.bend as N

def at(s: Trace.State,+t: Trace.State,+l: F.W2,+lr: U32,+h: F.W2,+hr: U32,+c: F.W2,+d: U32,
    room: N.le(1n,U32.to_nat(Trace.cursor(s))),valid: Trace.Valid(s,t,l,lr,h,hr,c,d)) ->
    {Nat.add(U32.to_nat(Trace.cursor(t)),1n) == U32.to_nat(Trace.cursor(s)) : Nat}:
  match s:
    case Trace.Cursor{_,_,_,+ix,+near,_,+tail}:
      (_,_,_,_,next) = valid
      +n = Trace.advance(F.Fast.inc(Bool.not(U32.is_zero(lr)),l),h,c,d,ix,near,tail)
      Equal.trans(Nat,Nat.add(U32.to_nat(Trace.cursor(t)),1n),Nat.add(U32.to_nat(U32.sub(ix,1)),1n),U32.to_nat(ix),
        Equal.cong(Trace.State,Nat,j => Nat.add(U32.to_nat(Trace.cursor(j)),1n),t,n,Equal.sym(Trace.State,n,t,next)),Offset.difference(ix,1,room))

def decrement(+s: Trace.State,+t: Trace.State,+room: N.le(1n,U32.to_nat(Trace.cursor(s))),step: Trace.Move<s,t>) ->
    {Nat.add(U32.to_nat(Trace.cursor(t)),1n) == U32.to_nat(Trace.cursor(s)) : Nat}:
  Trace.Step{+l,+lr,+h,hr,+c,+d,valid} = step
  at(s,t,l,lr,h,hr,c,d,room,valid)

def remaining(+rest: Nat,+start: U32,+next: U32,room: N.le(1n+rest,U32.to_nat(start)),step: {Nat.add(U32.to_nat(next),1n) == U32.to_nat(start) : Nat}) -> N.le(rest,U32.to_nat(next)):
  +s = U32.to_nat(start)
  +n = U32.to_nat(next)
  +e = Equal.trans(Nat,1n+n,Nat.add(n,1n),s,N.add_comm(1n,n),step)
  N.le_of_succ_le_succ(rest,n,(%Equal.sym(Nat,1n+n,s,e) : N.le(1n+rest,_); room))

def path(fuel: Nat,+start: Trace.State,+finish: Trace.State,+count: Nat,p: Trace.Path<start,finish,count>,fit: N.le(count,fuel),room: N.le(count,U32.to_nat(Trace.cursor(start)))) ->
    {Nat.add(U32.to_nat(Trace.cursor(finish)),count) == U32.to_nat(Trace.cursor(start)) : Nat}:
  match fuel p:
    case _ Trace.ShortStop{eq,count_zero}:
      +t = U32.to_nat(Trace.cursor(finish))
      Equal.trans(Nat,Nat.add(t,count),Nat.add(t,0n),U32.to_nat(Trace.cursor(start)),
        Equal.cong(Nat,Nat,j => Nat.add(t,j),count,0n,count_zero),
        Equal.trans(Nat,Nat.add(t,0n),t,U32.to_nat(Trace.cursor(start)),N.add_zero(t),Equal.cong(Trace.State,Nat,j => U32.to_nat(Trace.cursor(j)),finish,start,Equal.sym(Trace.State,start,finish,eq))))
    case 0n Trace.ShortMore{_,+rest,consumed,_,_}:
      Empty.absurd({Nat.add(U32.to_nat(Trace.cursor(finish)),count) == U32.to_nat(Trace.cursor(start)) : Nat},
        Trunc.false_true(Cell.le_left_at(1n+rest,count,0n,Equal.sym(Nat,count,1n+rest,consumed),fit)))
    case 1n+ +f Trace.ShortMore{+next,+rest,+consumed,step,cont}:
      +s = U32.to_nat(Trace.cursor(start))
      +n = U32.to_nat(Trace.cursor(next))
      +t = U32.to_nat(Trace.cursor(finish))
      +r = Cell.le_left_at(1n+rest,count,s,Equal.sym(Nat,count,1n+rest,consumed),room)
      +one = N.le_trans(1n,1n+rest,s,N.le_add_right(1n,rest),r)
      +eq = decrement(start,next,one,step)
      +smaller = N.le_of_succ_le_succ(rest,f,Cell.le_left_at(1n+rest,count,1n+f,Equal.sym(Nat,count,1n+rest,consumed),fit))
      +follow = path(f,next,finish,rest,cont,smaller,remaining(rest,Trace.cursor(start),Trace.cursor(next),r,eq))
      +join = Equal.trans(Nat,Nat.add(t,1n+rest),1n+Nat.add(t,rest),Nat.add(Nat.add(t,rest),1n),N.add_succ(t,rest),N.add_comm(1n,Nat.add(t,rest)))
      Equal.trans(Nat,Nat.add(t,count),Nat.add(Nat.add(t,rest),1n),s,
        Equal.trans(Nat,Nat.add(t,count),Nat.add(t,1n+rest),Nat.add(Nat.add(t,rest),1n),Equal.cong(Nat,Nat,j => Nat.add(t,j),count,1n+rest,consumed),join),
        Equal.trans(Nat,Nat.add(Nat.add(t,rest),1n),Nat.add(n,1n),s,Equal.cong(Nat,Nat,j => Nat.add(j,1n),Nat.add(t,rest),n,follow),eq))

def format_room(+len: Nat,+initial: Nat,+current: Nat,+steps: Nat,+rank: {Nat.add(current,steps) == initial : Nat},
    hi: N.le(initial,750n),lo: N.le(57n,initial),size: N.le(Nat.add(len,steps),21n)) ->
    N.le(current,750n) & N.le(Nat.add(len,750n),Nat.add(714n,current)):
  +lim = Nat.add(714n,current)
  +goal = Nat.add(len,750n)
  +mid = Nat.add(Nat.add(len,steps),750n)
  +top = Nat.add(Nat.add(714n,current),steps)
  +lower = N.add_le_add_left(57n,initial,714n,lo)
  +with_size = N.le_trans(mid,771n,Nat.add(714n,initial),N.add_le_add_right(Nat.add(len,steps),21n,750n,size),lower)
  +right = Equal.trans(Nat,top,Nat.add(714n,Nat.add(current,steps)),Nat.add(714n,initial),N.add_assoc(714n,current,steps),
    Equal.cong(Nat,Nat,j => Nat.add(714n,j),Nat.add(current,steps),initial,rank))
  +h = Cell.le_left_at(Nat.add(goal,steps),mid,top,Balance.sum_swap(len,750n,steps),
    Cell.le_right_at(mid,Nat.add(714n,initial),top,Equal.sym(Nat,top,Nat.add(714n,initial),right),with_size))
  (N.le_trans(current,Nat.add(current,steps),750n,N.le_add_right(current,steps),Cell.le_left_at(Nat.add(current,steps),initial,750n,rank,hi)),
    Signed.cancel(goal,lim,steps,h))

def initial_at(+k: U32,lo: N.le(70n,U32.to_nat(k)),+hi: N.le(U32.to_nat(k),710n)) ->
    N.le(58n,U32.to_nat(U32.sub(768,k))) & N.le(U32.to_nat(U32.sub(768,k)),698n):
  +v = U32.to_nat(k)
  +i = U32.to_nat(U32.sub(768,k))
  +rank = Offset.difference(768,k,N.le_trans(v,710n,768n,hi,{==}))
  +start = N.add_le_add_left(v,710n,58n,hi)
  +end = N.add_le_add_left(70n,v,i,lo)
  (Signed.cancel(58n,i,v,Cell.le_right_at(Nat.add(58n,v),768n,Nat.add(i,v),Equal.sym(Nat,Nat.add(i,v),768n,rank),start)),
    Signed.cancel(i,698n,70n,Cell.le_right_at(Nat.add(i,70n),Nat.add(i,v),768n,rank,end)))

def initial_bounds(+k: U32,pair: N.le(70n,U32.to_nat(k)) & N.le(U32.to_nat(k),710n)) ->
    N.le(58n,U32.to_nat(U32.sub(768,k))) & N.le(U32.to_nat(U32.sub(768,k)),698n):
  (lo,hi) = pair
  initial_at(k,lo,hi)

def initial(+e: U32,+bits: U32,+cap: Nat,word: {L.pow2(32n) == cap : Nat},e_fit: N.le(U32.to_nat(e),2046n),b_fit: N.le(U32.to_nat(bits),53n)) ->
    N.le(58n,U32.to_nat(U32.sub(768,Index.kword(e,bits)))) & N.le(U32.to_nat(U32.sub(768,Index.kword(e,bits))),698n):
  initial_bounds(Index.kword(e,bits),Cursor.initial(e,bits,cap,word,e_fit,b_fit))
