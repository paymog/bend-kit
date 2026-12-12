import Base
import bend-mathlib@0.8.0.0/nat.bend as N

# i is the byte cursor, d the number of open aggregates. A head/line/blob costs
# two extra ticks; a completed value costs three so its return can open a sibling.
def Need(+len: Nat,+d: Nat,+bias: Nat) -> Nat:
  Nat.add(Nat.add(Nat.mul(len,2n),d),bias)

def Credit(+f: Nat,+len: Nat,+i: Nat,+d: Nat,+bias: Nat) -> Type:
  N.le(Need(len,d,bias),Nat.add(f,Nat.mul(i,2n)))

def move_room(+f: Nat,+i: Nat,+j: Nat,step: N.le(Nat.add(i,2n),j)) ->
    N.le(Nat.add(Nat.add(1n+f,Nat.mul(i,2n)),2n),Nat.add(f,Nat.mul(j,2n))):
  +x = Nat.mul(i,2n)
  +y = Nat.mul(j,2n)
  +double = N.add_mul(i,2n,2n)
  +four : N.le(Nat.add(x,4n),y) = (
    %double : N.le(_,y)
    N.mul_le_mul_right(Nat.add(i,2n),j,2n,step))
  +three = N.le_trans(Nat.add(x,3n),Nat.add(x,4n),y,N.add_le_add_left(3n,4n,x,{==}),four)
  %Equal.sym(Nat,Nat.add(Nat.add(1n+f,x),2n),Nat.add(1n+f,Nat.add(x,2n)),N.add_assoc(1n+f,x,2n)) : N.le(_,Nat.add(f,y))
  %N.add_succ(f,Nat.add(x,2n)) : N.le(_,Nat.add(f,y))
  %N.add_succ(x,2n) : N.le(Nat.add(f,_),Nat.add(f,y))
  N.add_le_add_left(Nat.add(x,3n),y,f,three)

def grow_need(+len: Nat,+d: Nat,+e: Nat,+b: Nat,frames: N.le(e,1n+d),phase: N.le(b,3n)) ->
    N.le(Need(len,e,b),Nat.add(Need(len,d,2n),2n)):
  +base = Nat.mul(len,2n)
  +p = Nat.add(base,d)
  +q = Nat.add(base,e)
  +eq = N.add_succ(base,d)
  +dep = N.add_le_add_left(e,1n+d,base,frames)
  +bound : N.le(q,1n+p) = (%eq : N.le(q,_); dep)
  +result : N.le(Nat.add(q,b),Nat.add(Nat.add(p,2n),2n)) = (
    %Equal.sym(Nat,Nat.add(Nat.add(p,2n),2n),Nat.add(p,4n),N.add_assoc(p,2n,2n)) : N.le(Nat.add(q,b),_)
    %Equal.sym(Nat,Nat.add(p,4n),1n+Nat.add(p,3n),N.add_succ(p,3n)) : N.le(Nat.add(q,b),_)
    N.add_le_add(q,b,1n+p,3n,bound,phase))
  result

def advance(+f: Nat,+len: Nat,+i: Nat,+j: Nat,+d: Nat,+e: Nat,+b: Nat,
    step: N.le(Nat.add(i,2n),j),frames: N.le(e,1n+d),phase: N.le(b,3n),h: Credit(1n+f,len,i,d,2n)) -> Credit(f,len,j,e,b):
  +need = Need(len,d,2n)
  +room = Nat.add(1n+f,Nat.mul(i,2n))
  +top = Nat.add(f,Nat.mul(j,2n))
  +one = N.add_le_add_right(need,room,2n,h)
  N.le_trans(Need(len,e,b),Nat.add(need,2n),top,grow_need(len,d,e,b,frames,phase),
    N.le_trans(Nat.add(need,2n),Nat.add(room,2n),top,one,move_room(f,i,j,step)))

def settle(+f: Nat,+len: Nat,+i: Nat,+d: Nat,+e: Nat,+b: Nat,
    shrinks: {Need(len,d,3n) == 1n+Need(len,e,b) : Nat},h: Credit(1n+f,len,i,d,3n)) -> Credit(f,len,i,e,b):
  +n = Need(len,e,b)
  +x = Nat.mul(i,2n)
  +cap = Nat.add(f,x)
  +le : N.le(1n+n,1n+cap) = (
    %shrinks : N.le(_,1n+cap)
    h)
  N.le_of_succ_le_succ(n,cap,le)

def sibling(+len: Nat,+d: Nat) -> {Need(len,d,3n) == 1n+Need(len,d,2n) : Nat}:
  N.add_succ(Nat.add(Nat.mul(len,2n),d),2n)

def pop(+len: Nat,+d: Nat) -> {Need(len,1n+d,3n) == 1n+Need(len,d,3n) : Nat}:
  +l = Nat.mul(len,2n)
  %Equal.sym(Nat,Nat.add(l,1n+d),1n+Nat.add(l,d),N.add_succ(l,d)) : {Nat.add(_,3n) == 1n+Need(len,d,3n) : Nat}
  {==}

def zero(+len: Nat,+i: Nat,+d: Nat,+bias: Nat,room: N.le(i,len),positive: N.le(1n,bias),h: Credit(0n,len,i,d,bias)) -> Empty:
  +base = Nat.mul(len,2n)
  +n = Need(len,d,bias)
  +tail = Nat.add(d,bias)
  +lt : N.lt(base,n) = N.lt_of_lt_of_le(base,Nat.add(base,1n),n,N.lt_add_of_pos_right(base,0n),
    (%Equal.sym(Nat,n,Nat.add(base,tail),N.add_assoc(base,d,bias)) : N.le(Nat.add(base,1n),_);
      N.add_le_add_left(1n,tail,base,N.le_trans(1n,bias,tail,positive,N.le_add_left(bias,d)))))
  N.lt_irrefl(base)(N.lt_of_lt_of_le(base,n,base,lt,N.le_trans(n,Nat.mul(i,2n),base,h,N.mul_le_mul_right(i,len,2n,room))))

def fresh(+len: Nat) -> Credit(Nat.add(Nat.mul(len,2n),2n),len,0n,0n,2n):
  +base = Nat.mul(len,2n)
  +f = Nat.add(base,2n)
  %Equal.sym(Nat,Nat.add(base,0n),base,N.add_zero(base)) : N.le(Nat.add(_,2n),Nat.add(f,0n))
  %Equal.sym(Nat,Nat.add(f,0n),f,N.add_zero(f)) : N.le(f,_)
  N.le_refl(f)

def one_left(f: Nat,+len: Nat,+i: Nat,+d: Nat,+bias: Nat,room: N.le(i,len),phase: N.le(2n,bias),
    h: Credit(1n+f,len,i,d,bias)) -> N.le(1n,f):
  match f:
    case 1n+r: N.succ_le_succ(0n,r,N.zero_le(r))
    case 0n:
      +base = Nat.mul(len,2n)
      +x = Nat.mul(i,2n)
      +need = Need(len,d,bias)
      +above = N.add_le_add(Nat.mul(len,2n),2n,Nat.add(base,d),bias,N.le_add_right(base,d),phase)
      +limit = N.succ_le_succ(x,base,N.mul_le_mul_right(i,len,2n,room))
      +past = N.le_trans(Nat.add(base,2n),need,1n+base,above,N.le_trans(need,1n+x,1n+base,h,limit))
      +bad : N.le(2n+base,1n+base) = (%N.add_comm(base,2n) : N.le(_,1n+base); past)
      Empty.absurd(N.le(1n,0n),N.lt_irrefl(1n+base)(N.lt_of_succ_le(1n+base,1n+base,bad)))

def next_credit(+len: Nat,+i: Nat,+d: Nat,+bias: Nat,depth: N.le(d,i),phase: N.le(bias,4n)) ->
    Credit(Nat.add(Nat.mul(len,2n),4n),len,i,d,bias):
  +base = Nat.mul(len,2n)
  +x = Nat.mul(i,2n)
  +first : N.le(i,x) = (
    %Equal.sym(Nat,x,Nat.add(Nat.mul(i,1n),Nat.mul(i,1n)),N.mul_add(i,1n,1n)) : N.le(i,_)
    %Equal.sym(Nat,Nat.mul(i,1n),i,N.mul_one(i)) : N.le(i,Nat.add(_,_))
    N.le_add_right(i,i))
  +mid = N.add_le_add(d,bias,x,4n,N.le_trans(d,i,x,depth,first),phase)
  +result : N.le(Need(len,d,bias),Nat.add(Nat.add(base,4n),x)) = (
    %Equal.sym(Nat,Need(len,d,bias),Nat.add(base,Nat.add(d,bias)),N.add_assoc(base,d,bias)) : N.le(_,Nat.add(Nat.add(base,4n),x))
    %Equal.sym(Nat,Nat.add(Nat.add(base,4n),x),Nat.add(base,Nat.add(4n,x)),N.add_assoc(base,4n,x)) :
      N.le(Nat.add(base,Nat.add(d,bias)),_)
    %Equal.sym(Nat,Nat.add(4n,x),Nat.add(x,4n),N.add_comm(4n,x)) : N.le(Nat.add(base,Nat.add(d,bias)),Nat.add(base,_))
    N.add_le_add_left(Nat.add(d,bias),Nat.add(x,4n),base,mid))
  result
