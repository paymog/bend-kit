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
