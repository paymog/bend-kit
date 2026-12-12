import Base
import ./patch-header-proof.bend as H
import ./patch-physical-proof.bend as R
import ./patch-stream-proof.bend as S
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Apply at the exact old-file positions in the header; no offset search.
def origin_if(empty: Bool,n: Nat) -> Nat:
  match empty:
    case True{}: n
    case False{}: Nat.sub(n,1n)

def origin(r: H.OldRange) -> Nat:
  H.OldRange{o,c} = r
  origin_if(U32.is_eq(c,0),U32.to_nat(o))

def emit(l: String,r: Maybe<&2,List<&2,String>>) -> Maybe<&2,List<&2,String>>:
  match r:
    case None{}: None{}
    case Some{ls}: Some{l <> ls}

def copy(gap: Nat,old: List<&2,String>,rest: List<&2,String> -> Maybe<&2,List<&2,String>>) -> Maybe<&2,List<&2,String>>:
  match gap old:
    case 0n _: rest(old)
    case 1n+_ Nil{}: None{}
    case 1n+k Con{l,t}: emit(l,copy(k,t,rest))

def seek(backward: Bool,+from: Nat,+to: Nat,old: List<&2,String>,rest: List<&2,String> -> Maybe<&2,List<&2,String>>) -> Maybe<&2,List<&2,String>>:
  match backward:
    case True{}: None{}
    case False{}: copy(Nat.sub(to,from),old,rest)

def edit_step(mode: S.Mode,text: String,old: List<&2,String>,+cursor: Nat,
  rest: Nat -> List<&2,String> -> Maybe<&2,List<&2,String>>) -> Maybe<&2,List<&2,String>>:
  match mode old:
    case S.Insert{} _: emit(text,rest(cursor,old))
    case S.Context{} Con{_,t}: emit(text,rest(1n+cursor,t))
    case S.Delete{} Con{_,t}: rest(1n+cursor,t)
    case _ _: None{}

def replay(xs: List<&2,S.Command>,+cursor: Nat,old: List<&2,String>) -> Maybe<&2,List<&2,String>>:
  match xs:
    case Nil{}: Some{old}
    case Con{S.Seek{r},t}:
      +goal = origin(r)
      seek(Nat.is_lt(goal,cursor),cursor,goal,old,ls => replay(t,goal,ls))
    case Con{S.Edit{k,l},t}: edit_step(k,l,old,cursor,at => ls => replay(t,at,ls))

def decoded(p: Maybe<&2,List<&2,S.Command>>,old: List<&2,String>) -> Maybe<&2,List<&2,String>>:
  match p:
    case None{}: None{}
    case Some{cs}: replay(cs,0n,old)

def patch_body(p: Maybe<&2,String>,n: Nat,old: List<&2,String>) -> Maybe<&2,List<&2,String>>:
  match p:
    case None{}: None{}
    case Some{s}: decoded(S.parse(n,s),old)

def apply(n: Nat,patch: String,old: List<&2,String>) -> Maybe<&2,List<&2,String>>:
  match patch:
    case SNil{}: Some{old}
    case SCon{c,t}: patch_body(R.files(SCon{c,t}),n,old)

def add_value(+a: U32,+b: U32,+out: Nat,+e: {Nat.add(U32.to_nat(a),U32.to_nat(b)) == out : Nat},
  fit: N.lt(out,L.pow2(32n))) -> {U32.to_nat(U32.add(a,b)) == out : Nat}:
  +m = Nat.add(U32.to_nat(a),U32.to_nat(b))
  Equal.trans(Nat,U32.to_nat(U32.add(a,b)),m,out,L.u32_add_nat(a,b,L.lt_rw(m,out,L.pow2(32n),e,fit)),e)

def origin_succ(+p: U32,fit: N.lt(1n+U32.to_nat(p),L.pow2(32n))) ->
  {origin_if(False{},U32.to_nat(U32.add(p,1))) == U32.to_nat(p) : Nat}:
  +n = U32.to_nat(p)
  +v = U32.add(1,p)
  %Equal.sym(U32,U32.add(p,1),v,U32.add_comm(p,1)) : {origin_if(False{},U32.to_nat(_)) == n : Nat}
  %Equal.sym(Nat,U32.to_nat(v),1n+n,add_value(1,p,1n+n,{==},fit)) : {origin_if(False{},_) == n : Nat}
  N.sub_zero(n)

def origin_pos(+p: U32,+c: U32,b: Bool,e: {U32.is_eq(c,0) == b : Bool},
  fits: {b == False{} : Bool} -> N.lt(1n+U32.to_nat(p),L.pow2(32n))) ->
  {origin(H.OldRange{H.written_origin(b,p),c}) == U32.to_nat(p) : Nat}:
  match b:
    case True{}:
      %Equal.sym(Bool,U32.is_eq(c,0),True{},e) : {origin_if(_,U32.to_nat(p)) == U32.to_nat(p) : Nat}
      {==}
    case False{}:
      %Equal.sym(Bool,U32.is_eq(c,0),False{},e) : {origin_if(_,U32.to_nat(U32.add(p,1))) == U32.to_nat(p) : Nat}
      origin_succ(p,fits({==}))

