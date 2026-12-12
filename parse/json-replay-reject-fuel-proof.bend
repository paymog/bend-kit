import Base
import ./json-whitespace-proof.bend as Space
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N

def prefix(+f: Nat,+extra: Nat,+g: Nat,r: Array<U32> & Ref.Sb & U32,+n: U32,+strict: Bool,+cap: U32,
    bad: {Ref.runb(Nat.add(f,extra),g,r,n,strict,cap) == None{} : Maybe<&1,Ref.Val>}) ->
    {Ref.runb(f,g,r,n,strict,cap) == None{} : Maybe<&1,Ref.Val>}:
  match f:
    case 0n: {==}
    case 1n+ +left:
      (a,s,d) = r
      match s:
        case Ref.BOk{v}: bad
        case Ref.BFail{}: {==}
        case Ref.BValue{+i,stack}:
          prefix(left,extra,g,Ref.level.r(d,Ref.value.r(n,stack,Ref.run(~Ref.is_ws,g,a,n,i))),n,strict,cap,bad)
        case Ref.BFirst{+i,open,stack}:
          prefix(left,extra,g,Ref.first.limit(cap,d,open,stack,Ref.run(~Ref.is_ws,g,a,n,i)),n,strict,cap,bad)
        case Ref.BKey{+i,stack}:
          prefix(left,extra,g,Ref.level.r(d,Ref.key.r(stack,Ref.run(~Ref.is_ws,g,a,n,i))),n,strict,cap,bad)
        case Ref.BColon{k,+i,stack}:
          prefix(left,extra,g,Ref.level.r(d,Ref.colon.r(k,stack,Ref.run(~Ref.is_ws,g,a,n,i))),n,strict,cap,bad)
        case Ref.BEsc{+i,acc,key,stack}:
          prefix(left,extra,g,Ref.level.r(d,Ref.esc.r(strict,n,i,acc,key,stack,Ref.run(~Ref.plain,g,a,n,i))),n,strict,cap,bad)
        case Ref.BNum{+i,+start,+st,stack}:
          prefix(left,extra,g,Ref.level.r(d,Ref.num.r(start,st,stack,Ref.num.run(U32.is_eq(st,3) || U32.is_eq(st,5) || U32.is_eq(st,8),g,a,n,i))),n,strict,cap,bad)
        case Ref.BAfter{v,+i,stack}:
          prefix(left,extra,g,(a,Ref.after.b(v,i,stack),d),n,strict,cap,bad)
        case Ref.BSep{+i,open,stack}:
          prefix(left,extra,g,Ref.sep.r(d,open,stack,Ref.run(~Ref.is_ws,g,a,n,i)),n,strict,cap,bad)
        case Ref.BEnd{v,+i}:
          prefix(left,extra,g,Ref.level.r(d,Ref.end.r(v,Ref.run(~Ref.is_ws,g,a,n,i))),n,strict,cap,bad)

def shorter(+f: Nat,+long: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,s: Ref.Sb,+d: U32,fit: N.le(f,long),
    bad: {Space.run(long,g,t,n,s,d) == None{} : Maybe<&1,Ref.Val>}) ->
    {Space.run(f,g,t,n,s,d) == None{} : Maybe<&1,Ref.Val>}:
  prefix(f,Nat.sub(long,f),g,(Tree.reify(U32,t),s,d),n,False{},n,
    (%Equal.sym(Nat,Nat.add(f,Nat.sub(long,f)),long,N.add_sub_of_le(f,long,fit)) : {Space.run(_,g,t,n,s,d) == None{} : Maybe<&1,Ref.Val>}; bad))
