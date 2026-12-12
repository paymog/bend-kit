import Base
import ./pure.bend as T
import ./timestamp-padding-proof.bend as P
import ./timestamp-scan-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def replay(+names: List<&2,String>,+i: U32,+vs: List<&2,U32>,+tail: String) -> Data:
  {T.word(names,T.P{vs,P.cat(T.name(names,i),tail)}) == Some{T.P{Con{i,vs},tail}} : Maybe<&2,T.P>}
def name(+names: List<&2,String>,+i: U32,+vs: List<&2,U32>,+tail: String,
  len: {String.length(T.name(names,i)) == 3n : Nat},value: {T.index.go(names,T.name(names,i),0) == i : U32},
  bound: {U32.is_lt(i,U32.from_nat(List.length(&2,String,names))) == True{} : Bool}) -> replay(names,i,vs,tail):
  +s = T.name(names,i)
  +a = P.cat(s,tail)
  +n = U32.from_nat(List.length(&2,String,names))
  %len : {T.lit.if(U32.is_lt(T.index.go(names,String.take(a,_),0),n),Con{T.index.go(names,String.take(a,_),0),vs},String.drop(a,_)) == Some{T.P{Con{i,vs},tail}} : Maybe<&2,T.P>}
  %Equal.sym(String,String.take(a,String.length(s)),s,S.take_append(s,tail)) :
    {T.lit.if(U32.is_lt(T.index.go(names,_,0),n),Con{T.index.go(names,_,0),vs},String.drop(a,String.length(s))) == Some{T.P{Con{i,vs},tail}} : Maybe<&2,T.P>}
  %Equal.sym(U32,T.index.go(names,s,0),i,value) :
    {T.lit.if(U32.is_lt(_,n),Con{_,vs},String.drop(a,String.length(s))) == Some{T.P{Con{i,vs},tail}} : Maybe<&2,T.P>}
  %Equal.sym(String,String.drop(a,String.length(s)),tail,S.drop_append(s,tail)) :
    {T.lit.if(U32.is_lt(i,n),Con{i,vs},_) == Some{T.P{Con{i,vs},tail}} : Maybe<&2,T.P>}
  %Equal.sym(Bool,U32.is_lt(i,n),True{},bound) :
    {T.lit.if(_,Con{i,vs},tail) == Some{T.P{Con{i,vs},tail}} : Maybe<&2,T.P>}
  {==}


def move(+names: List<&2,String>,+i: U32,+j: U32,+vs: List<&2,U32>,+tail: String,
  e: {U32.to_nat(i) == U32.to_nat(j) : Nat},h: replay(names,j,vs,tail)) -> replay(names,i,vs,tail):
  %Equal.sym(U32,i,j,L.u32_to_nat_inj(i,j,e)) : replay(names,_,vs,tail)
  h

def week_at(+i: U32,n: Nat,+vs: List<&2,U32>,+tail: String,e: {U32.to_nat(i) == n : Nat},h: N.lt(n,7n)) -> replay(T.WEEKDAYS(),i,vs,tail):
  match n:
    case 0n: move(T.WEEKDAYS(),i,0,vs,tail,e,name(T.WEEKDAYS(),0,vs,tail,{==},{==},{==}))
    case 1n: move(T.WEEKDAYS(),i,1,vs,tail,e,name(T.WEEKDAYS(),1,vs,tail,{==},{==},{==}))
    case 2n: move(T.WEEKDAYS(),i,2,vs,tail,e,name(T.WEEKDAYS(),2,vs,tail,{==},{==},{==}))
    case 3n: move(T.WEEKDAYS(),i,3,vs,tail,e,name(T.WEEKDAYS(),3,vs,tail,{==},{==},{==}))
    case 4n: move(T.WEEKDAYS(),i,4,vs,tail,e,name(T.WEEKDAYS(),4,vs,tail,{==},{==},{==}))
    case 5n: move(T.WEEKDAYS(),i,5,vs,tail,e,name(T.WEEKDAYS(),5,vs,tail,{==},{==},{==}))
    case 6n: move(T.WEEKDAYS(),i,6,vs,tail,e,name(T.WEEKDAYS(),6,vs,tail,{==},{==},{==}))
    case 7n+k: Empty.absurd(replay(T.WEEKDAYS(),i,vs,tail),N.lt_zero(k)(h))

def month_at(+i: U32,n: Nat,+vs: List<&2,U32>,+tail: String,e: {U32.to_nat(i) == n : Nat},h: N.lt(n,12n)) -> replay(T.MONTHS(),i,vs,tail):
  match n:
    case 0n: move(T.MONTHS(),i,0,vs,tail,e,name(T.MONTHS(),0,vs,tail,{==},{==},{==}))
    case 1n: move(T.MONTHS(),i,1,vs,tail,e,name(T.MONTHS(),1,vs,tail,{==},{==},{==}))
    case 2n: move(T.MONTHS(),i,2,vs,tail,e,name(T.MONTHS(),2,vs,tail,{==},{==},{==}))
    case 3n: move(T.MONTHS(),i,3,vs,tail,e,name(T.MONTHS(),3,vs,tail,{==},{==},{==}))
    case 4n: move(T.MONTHS(),i,4,vs,tail,e,name(T.MONTHS(),4,vs,tail,{==},{==},{==}))
    case 5n: move(T.MONTHS(),i,5,vs,tail,e,name(T.MONTHS(),5,vs,tail,{==},{==},{==}))
    case 6n: move(T.MONTHS(),i,6,vs,tail,e,name(T.MONTHS(),6,vs,tail,{==},{==},{==}))
    case 7n: move(T.MONTHS(),i,7,vs,tail,e,name(T.MONTHS(),7,vs,tail,{==},{==},{==}))
    case 8n: move(T.MONTHS(),i,8,vs,tail,e,name(T.MONTHS(),8,vs,tail,{==},{==},{==}))
    case 9n: move(T.MONTHS(),i,9,vs,tail,e,name(T.MONTHS(),9,vs,tail,{==},{==},{==}))
    case 10n: move(T.MONTHS(),i,10,vs,tail,e,name(T.MONTHS(),10,vs,tail,{==},{==},{==}))
    case 11n: move(T.MONTHS(),i,11,vs,tail,e,name(T.MONTHS(),11,vs,tail,{==},{==},{==}))
    case 12n+k: Empty.absurd(replay(T.MONTHS(),i,vs,tail),N.lt_zero(k)(h))

def week(+i: U32,+vs: List<&2,U32>,+tail: String,h: N.lt(U32.to_nat(i),7n)) -> replay(T.WEEKDAYS(),i,vs,tail):
  week_at(i,U32.to_nat(i),vs,tail,{==},h)

def month(+i: U32,+vs: List<&2,U32>,+tail: String,h: N.lt(U32.to_nat(i),12n)) -> replay(T.MONTHS(),i,vs,tail):
  month_at(i,U32.to_nat(i),vs,tail,{==},h)
