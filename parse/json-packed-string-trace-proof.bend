import Base
import bend-kit-json@0.7.3.3/json.bend as Ref
import ./json-packed-string-proof.bend as Packed
import ../json/scan-proof.bend as Scan
import ../json/string-scan-proof.bend as Span
import ../json/hub/writer-proof.bend as Writer
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

type Run is Data:
  Run{plain: List<&2,U32>,first: U32,more: List<&2,U32>,value: U32}

def wire(runs: List<&2,Run>,+plain: List<&2,U32>,+tail: List<&2,U32>) -> List<&2,U32>:
  match runs:
    case Nil{}: List.append(&2,U32,plain,34 <> tail)
    case Con{Run{p,c,w,v},t}:
      List.append(&2,U32,p,c <> List.append(&2,U32,w,wire(t,plain,tail)))

def append(atoms: List<&2,Run>,+plain: List<&2,U32>,w: Ref.W) -> Ref.W:
  match atoms:
    case Nil{}: Writer.feed(plain,w)
    case Con{Run{p,c,s,v},t}: append(t,plain,Ref.w.cp(v,Writer.feed(p,w)))

def advance(runs: List<&2,Run>,+plain: List<&2,U32>,+i: U32) -> U32:
  match runs:
    case Nil{}: U32.add(U32.add(i,U32.from_nat(Scan.len(plain))),1)
    case Con{Run{p,c,w,v},t}:
      advance(t,plain,U32.add(U32.add(i,U32.from_nat(Scan.len(p))),U32.from_nat(1n+Scan.len(w))))

def fuel(runs: List<&2,Run>,+f: Nat) -> Nat:
  match runs:
    case Nil{}: 1n+f
    case Con{h,t}: 1n+fuel(t,f)

def skip(+p: List<&2,U32>,+r: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    +cur: Scan.Cur(List.append(&2,U32,p,r),t,n,i)) -> Scan.Cur(r,t,n,U32.add(i,U32.from_nat(Scan.len(p)))):
  +k = Scan.len(p)
  +m = U32.to_nat(n)
  +bounded = Span.room.of(p,r,t,n,i,m,N.le_refl(m),cur)
  Scan.cur.skip(p,r,t,n,i,U32.from_nat(k),L.u32_to_from_nat(k,N.lt_of_le_of_lt(k,m,L.pow2(32n),bounded,L.u32_to_nat_lt(n))),cur)

def stay(runs: List<&2,Run>,+plain: List<&2,U32>,+tail: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>) -> Type:
  match runs:
    case Nil{}: Scan.Oks(~Ref.plain,plain)
    case Con{Run{+p,+c,+w,+v},+xs}:
      +j = U32.add(i,U32.from_nat(Scan.len(p)))
      +k = U32.add(j,U32.from_nat(1n+Scan.len(w)))
      -before = Writer.feed(p,acc)
      -after = Ref.w.cp(v,before)
      Scan.Oks(~Ref.plain,p) & {Ref.plain(c) == False{} : Bool} &
        {Ref.esc.b(False{},(Tree.reify(U32,t),c),n,j,before,key,stack) == (Tree.reify(U32,t),Ref.BEsc{k,after,key,stack}) : Array<U32> & Ref.Sb} &
        stay(xs,plain,tail,t,n,k,after,key,stack)

def replay(runs: List<&2,Run>,+plain: List<&2,U32>,+tail: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+g: Nat,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,+depth: U32,+f: Nat,
    +cap: N.le(U32.to_nat(n),g),+cur: Scan.Cur(wire(runs,plain,tail),t,n,i),proof: stay(runs,plain,tail,t,n,i,acc,key,stack)) ->
    {Packed.R(fuel(runs,f),g,t,n,Ref.BEsc{i,acc,key,stack},depth) ==
      Packed.R(f,g,t,n,Ref.str.b.done(key,Ref.w.done(append(runs,plain,acc)),advance(runs,plain,i),stack),depth) : Maybe<&1,Ref.Val>}:
  match runs:
    case Nil{}:
      +r : List<&2,U32> = 34 <> tail
      +j = U32.add(i,U32.from_nat(Scan.len(plain)))
      Packed.close(plain,tail,t,n,g,i,j,acc,key,stack,depth,f,cur,proof,Span.room.of(plain,r,t,n,i,g,cap,cur),
        Scan.cur.len(r,t,n,j,skip(plain,r,t,n,i,cur)))
    case Con{Run{+p,+c,+w,+v},+xs}:
      (oks,stop,hit,rest) = proof
      +r = List.append(&2,U32,w,wire(xs,plain,tail))
      +j = U32.add(i,U32.from_nat(Scan.len(p)))
      +k = U32.add(j,U32.from_nat(1n+Scan.len(w)))
      -emit = Ref.w.cp(v,Writer.feed(p,acc))
      +curj = skip(p,c <> r,t,n,i,cur)
      +room = Span.room.of(p,c <> r,t,n,i,g,cap,cur)
      +pos = Scan.cur.len(c <> r,t,n,j,curj)
      +g1 = fuel(xs,f)
      Equal.trans(Maybe<&1,Ref.Val>,
        Packed.R(1n+g1,g,t,n,Ref.BEsc{i,acc,key,stack},depth),
        Packed.R(g1,g,t,n,Ref.BEsc{k,emit,key,stack},depth),
        Packed.R(f,g,t,n,Ref.str.b.done(key,Ref.w.done(append(xs,plain,emit)),advance(xs,plain,k),stack),depth),
        Packed.chunk(p,c,r,t,n,g,i,j,acc,key,stack,Ref.BEsc{k,emit,key,stack},depth,g1,cur,oks,room,stop,pos,hit),
        replay(xs,plain,tail,t,n,g,k,emit,key,stack,depth,f,cap,skip(c <> w,wire(xs,plain,tail),t,n,j,curj),rest))

def finish_cursor(xs: List<&2,Run>,+plain: List<&2,U32>,+tail: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    cur: Scan.Cur(wire(xs,plain,tail),t,n,i)) -> Scan.Cur(tail,t,n,advance(xs,plain,i)):
  match xs:
    case Nil{}:
      +j = U32.add(i,U32.from_nat(Scan.len(plain)))
      Scan.cur.next(34,tail,t,n,j,skip(plain,34 <> tail,t,n,i,cur))
    case Con{Run{+p,+c,+w,v},+rest}:
      +suffix = wire(rest,plain,tail)
      +after = List.append(&2,U32,w,suffix)
      +j = U32.add(i,U32.from_nat(Scan.len(p)))
      +k = U32.add(j,U32.from_nat(1n+Scan.len(w)))
      finish_cursor(rest,plain,tail,t,n,k,skip(c <> w,suffix,t,n,j,skip(p,c <> after,t,n,i,cur)))

def len_suffix(+p: List<&2,U32>,+r: List<&2,U32>) ->
    N.le(Scan.len(r),Scan.len(List.append(&2,U32,p,r))):
  %Equal.sym(Nat,Scan.len(List.append(&2,U32,p,r)),Nat.add(Scan.len(p),Scan.len(r)),Scan.len.append(p,r)) : N.le(Scan.len(r),_)
  N.le_add_left(Scan.len(r),Scan.len(p))

def fuel_room(xs: List<&2,Run>,+plain: List<&2,U32>,+tail: List<&2,U32>,+f: Nat) ->
    N.le(fuel(xs,f),Nat.add(f,Scan.len(wire(xs,plain,tail)))):
  match xs:
    case Nil{}:
      +r : List<&2,U32> = 34 <> tail
      +k = Scan.len(tail)
      +n = Scan.len(List.append(&2,U32,plain,r))
      +one = N.le_trans(1n,1n+k,n,N.succ_le_succ(0n,k,N.zero_le(k)),len_suffix(plain,r))
      N.le_trans(1n+f,Nat.add(f,1n),Nat.add(f,n),(
        %Equal.sym(Nat,Nat.add(f,1n),1n+Nat.add(f,0n),N.add_succ(f,0n)) : N.le(1n+f,_)
        %Equal.sym(Nat,Nat.add(f,0n),f,N.add_zero(f)) : N.le(1n+f,1n+_)
        N.le_refl(1n+f)),N.add_le_add_left(1n,n,f,one))
    case Con{Run{+p,+c,+w,v},+rest}:
      +r = wire(rest,plain,tail)
      +s : List<&2,U32> = c <> List.append(&2,U32,w,r)
      +a = Scan.len(r)
      +b = Scan.len(s)
      +n = Scan.len(List.append(&2,U32,p,s))
      +next = N.le_trans(1n+a,b,n,N.succ_le_succ(a,Scan.len(List.append(&2,U32,w,r)),len_suffix(w,r)),len_suffix(p,s))
      +move : N.le(1n+Nat.add(f,a),Nat.add(f,n)) = (
        %N.add_succ(f,a) : N.le(_,Nat.add(f,n))
        N.add_le_add_left(1n+a,n,f,next))
      N.le_trans(1n+fuel(rest,f),1n+Nat.add(f,a),Nat.add(f,n),N.succ_le_succ(fuel(rest,f),Nat.add(f,a),fuel_room(rest,plain,tail,f)),move)
