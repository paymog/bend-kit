import Base
import ./json-quote-packed-failure-proof.bend as Fault
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def at(+c: U32,+v: U32,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    rank: {U32.to_nat(c) == U32.to_nat(v) : Nat},known: Fault.Escape(t,n,i,v,acc,key,stack,Ref.BFail{})) -> Fault.Escape(t,n,i,c,acc,key,stack,Ref.BFail{}):
  %Equal.sym(U32,c,v,L.u32_to_nat_inj(c,v,rank)) : Fault.Escape(t,n,i,_,acc,key,stack,Ref.BFail{})
  known

def ranked(k: Nat,+c: U32,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    rank: {U32.to_nat(c) == k : Nat},lt: N.lt(k,32n)) -> Fault.Escape(t,n,i,c,acc,key,stack,Ref.BFail{}):
  match k:
    case 0n: at(c,0,t,n,i,acc,key,stack,rank,{==})
    case 1n: at(c,1,t,n,i,acc,key,stack,rank,{==})
    case 2n: at(c,2,t,n,i,acc,key,stack,rank,{==})
    case 3n: at(c,3,t,n,i,acc,key,stack,rank,{==})
    case 4n: at(c,4,t,n,i,acc,key,stack,rank,{==})
    case 5n: at(c,5,t,n,i,acc,key,stack,rank,{==})
    case 6n: at(c,6,t,n,i,acc,key,stack,rank,{==})
    case 7n: at(c,7,t,n,i,acc,key,stack,rank,{==})
    case 8n: at(c,8,t,n,i,acc,key,stack,rank,{==})
    case 9n: at(c,9,t,n,i,acc,key,stack,rank,{==})
    case 10n: at(c,10,t,n,i,acc,key,stack,rank,{==})
    case 11n: at(c,11,t,n,i,acc,key,stack,rank,{==})
    case 12n: at(c,12,t,n,i,acc,key,stack,rank,{==})
    case 13n: at(c,13,t,n,i,acc,key,stack,rank,{==})
    case 14n: at(c,14,t,n,i,acc,key,stack,rank,{==})
    case 15n: at(c,15,t,n,i,acc,key,stack,rank,{==})
    case 16n: at(c,16,t,n,i,acc,key,stack,rank,{==})
    case 17n: at(c,17,t,n,i,acc,key,stack,rank,{==})
    case 18n: at(c,18,t,n,i,acc,key,stack,rank,{==})
    case 19n: at(c,19,t,n,i,acc,key,stack,rank,{==})
    case 20n: at(c,20,t,n,i,acc,key,stack,rank,{==})
    case 21n: at(c,21,t,n,i,acc,key,stack,rank,{==})
    case 22n: at(c,22,t,n,i,acc,key,stack,rank,{==})
    case 23n: at(c,23,t,n,i,acc,key,stack,rank,{==})
    case 24n: at(c,24,t,n,i,acc,key,stack,rank,{==})
    case 25n: at(c,25,t,n,i,acc,key,stack,rank,{==})
    case 26n: at(c,26,t,n,i,acc,key,stack,rank,{==})
    case 27n: at(c,27,t,n,i,acc,key,stack,rank,{==})
    case 28n: at(c,28,t,n,i,acc,key,stack,rank,{==})
    case 29n: at(c,29,t,n,i,acc,key,stack,rank,{==})
    case 30n: at(c,30,t,n,i,acc,key,stack,rank,{==})
    case 31n: at(c,31,t,n,i,acc,key,stack,rank,{==})
    case 32n+p: Empty.absurd(Fault.Escape(t,n,i,c,acc,key,stack,Ref.BFail{}),N.lt_zero(p)(lt))

def control(+c: U32,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    lt: N.lt(U32.to_nat(c),32n)) -> Fault.Escape(t,n,i,c,acc,key,stack,Ref.BFail{}):
  ranked(U32.to_nat(c),c,t,n,i,acc,key,stack,{==},lt)
