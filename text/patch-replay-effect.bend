import Base
import ./patch-stream-proof.bend as S
import ./patch-apply-proof.bend as A
import ./patch-header-proof.bend as H
import bend-mathlib@0.8.0.0/nat.bend as N

type Cursor is Data:
  Cursor{position: Nat,old: List<&2,String>}

def replay(cs: List<&2,S.Command>,p: Cursor) -> Maybe<&2,List<&2,String>>:
  Cursor{i,old} = p
  A.replay(cs,i,old)

def append_lines(a: List<&2,String>,b: List<&2,String>) -> List<&2,String>:
  List.append(&2,String,a,b)

def append_cmds(a: List<&2,S.Command>,b: List<&2,S.Command>) -> List<&2,S.Command>:
  List.append(&2,S.Command,a,b)

def append_assoc(-A: Data,a: List<&2,A>,+b: List<&2,A>,+c: List<&2,A>) ->
  {List.append(&2,A,List.append(&2,A,a,b),c) == List.append(&2,A,a,List.append(&2,A,b,c)) : List<&2,A>}:
  match a:
    case Nil{}: {==}
    case Con{+x,+t}:
      Equal.cong(List<&2,A>,List<&2,A>,xs => x <> xs,List.append(&2,A,List.append(&2,A,t,b),c),
        List.append(&2,A,t,List.append(&2,A,b,c)),append_assoc(A,t,b,c))

def append_nil(-A: Data,a: List<&2,A>) -> {List.append(&2,A,a,Nil{}) == a : List<&2,A>}:
  match a:
    case Nil{}: {==}
    case Con{+x,+t}: Equal.cong(List<&2,A>,List<&2,A>,xs => x <> xs,List.append(&2,A,t,Nil{}),t,append_nil(A,t))

def output(prefix: List<&2,String>,r: Maybe<&2,List<&2,String>>) -> Maybe<&2,List<&2,String>>:
  match r:
    case None{}: None{}
    case Some{tail}: Some{append_lines(prefix,tail)}

def output_nil(r: Maybe<&2,List<&2,String>>) -> {output(Nil{},r) == r : Maybe<&2,List<&2,String>>}:
  match r:
    case None{}: {==}
    case Some{_}: {==}

def output_cons(+l: String,+p: List<&2,String>,r: Maybe<&2,List<&2,String>>) ->
  {A.emit(l,output(p,r)) == output(l <> p,r) : Maybe<&2,List<&2,String>>}:
  match r:
    case None{}: {==}
    case Some{_}: {==}

def output_join(+a: List<&2,String>,+b: List<&2,String>,r: Maybe<&2,List<&2,String>>) ->
  {output(a,output(b,r)) == output(append_lines(a,b),r) : Maybe<&2,List<&2,String>>}:
  match r:
    case None{}: {==}
    case Some{+t}: Equal.cong(List<&2,String>,Maybe<&2,List<&2,String>>,ls => Some{ls},append_lines(a,append_lines(b,t)),
      append_lines(append_lines(a,b),t),Equal.sym(List<&2,String>,append_lines(append_lines(a,b),t),append_lines(a,append_lines(b,t)),append_assoc(String,a,b,t)))

def Effect(+cs: List<&2,S.Command>,+start: Cursor,+end: Cursor,+out: List<&2,String>) -> Type:
  @+tail: List<&2,S.Command> -> {replay(append_cmds(cs,tail),start) == output(out,replay(tail,end)) : Maybe<&2,List<&2,String>>}

def unchanged(+p: Cursor) -> Effect(Nil{},p,p,Nil{}):
  tail => Equal.sym(Maybe<&2,List<&2,String>>,output(Nil{},replay(tail,p)),replay(tail,p),output_nil(replay(tail,p)))

def plus.k(+a: List<&2,S.Command>,+b: List<&2,S.Command>,+start: Cursor,+mid: Cursor,+end: Cursor,
  +x: List<&2,String>,+y: List<&2,String>,left: Effect(a,start,mid,x),right: Effect(b,mid,end,y),+tail: List<&2,S.Command>) ->
  {replay(append_cmds(append_cmds(a,b),tail),start) == output(append_lines(x,y),replay(tail,end)) : Maybe<&2,List<&2,String>>}:
  +u = append_cmds(b,tail)
  +p = replay(tail,end)
  %Equal.sym(List<&2,S.Command>,append_cmds(append_cmds(a,b),tail),append_cmds(a,u),append_assoc(S.Command,a,b,tail)) :
    {replay(_,start) == output(append_lines(x,y),p) : Maybe<&2,List<&2,String>>}
  %Equal.sym(Maybe<&2,List<&2,String>>,replay(append_cmds(a,u),start),output(x,replay(u,mid)),left(u)) :
    {_ == output(append_lines(x,y),p) : Maybe<&2,List<&2,String>>}
  %Equal.sym(Maybe<&2,List<&2,String>>,replay(u,mid),output(y,p),right(tail)) :
    {output(x,_) == output(append_lines(x,y),p) : Maybe<&2,List<&2,String>>}
  output_join(x,y,p)

def plus(+a: List<&2,S.Command>,+b: List<&2,S.Command>,+start: Cursor,+mid: Cursor,+end: Cursor,
  +x: List<&2,String>,+y: List<&2,String>,left: Effect(a,start,mid,x),right: Effect(b,mid,end,y)) ->
  Effect(append_cmds(a,b),start,end,append_lines(x,y)):
  tail => plus.k(a,b,start,mid,end,x,y,left,right,tail)

def emit_one(+l: String,r: Maybe<&2,List<&2,String>>) -> {A.emit(l,r) == output(l <> Nil{},r) : Maybe<&2,List<&2,String>>}:
  match r:
    case None{}: {==}
    case Some{_}: {==}

def context(+i: Nat,+old: String,+new: String,+ls: List<&2,String>) ->
  Effect(S.Edit{S.Context{},new} <> Nil{},Cursor{i,old <> ls},Cursor{1n+i,ls},new <> Nil{}):
  tail => emit_one(new,replay(tail,Cursor{1n+i,ls}))

def deletion(+i: Nat,+old: String,+text: String,+ls: List<&2,String>) ->
  Effect(S.Edit{S.Delete{},text} <> Nil{},Cursor{i,old <> ls},Cursor{1n+i,ls},Nil{}):
  tail => unchanged(Cursor{1n+i,ls})(tail)

def insertion(+i: Nat,+new: String,+ls: List<&2,String>) ->
  Effect(S.Edit{S.Insert{},new} <> Nil{},Cursor{i,ls},Cursor{i,ls},new <> Nil{}):
  tail => emit_one(new,replay(tail,Cursor{i,ls}))

def copy_prefix(p: List<&2,String>,+ls: List<&2,String>,+tail: List<&2,S.Command>,+j: Nat) ->
  {A.copy(List.length(&2,String,p),append_lines(p,ls),xs => A.replay(tail,j,xs)) == output(p,A.replay(tail,j,ls)) : Maybe<&2,List<&2,String>>}:
  match p:
    case Nil{}:
      +r = A.replay(tail,j,ls)
      Equal.sym(Maybe<&2,List<&2,String>>,output(Nil{},r),r,output_nil(r))
    case Con{+l,+t}:
      +r = A.replay(tail,j,ls)
      %Equal.sym(Maybe<&2,List<&2,String>>,A.copy(List.length(&2,String,t),append_lines(t,ls),xs => A.replay(tail,j,xs)),
        output(t,r),copy_prefix(t,ls,tail,j)) :
        {A.emit(l,_) == output(l <> t,r) : Maybe<&2,List<&2,String>>}
      output_cons(l,t,r)

def seek_effect.k(+r: H.OldRange,+i: Nat,+p: List<&2,String>,+ls: List<&2,String>,
  e: {A.origin(r) == Nat.add(i,List.length(&2,String,p)) : Nat},+tail: List<&2,S.Command>) ->
  {replay(S.Seek{r} <> tail,Cursor{i,append_lines(p,ls)}) ==
    output(p,replay(tail,Cursor{Nat.add(i,List.length(&2,String,p)),ls})) : Maybe<&2,List<&2,String>>}:
  +k = List.length(&2,String,p)
  +j = Nat.add(i,k)
  +old = append_lines(p,ls)
  +w = replay(tail,Cursor{j,ls})
  %Equal.sym(Nat,A.origin(r),j,e) :
    {A.seek(Nat.is_lt(_,i),i,_,old,t => A.replay(tail,_,t)) == output(p,w) : Maybe<&2,List<&2,String>>}
  %Equal.sym(Bool,Nat.is_lt(j,i),False{},N.not_lt_of_le(i,j,N.le_add_right(i,k))) :
    {A.seek(_,i,j,old,t => A.replay(tail,j,t)) == output(p,w) : Maybe<&2,List<&2,String>>}
  %Equal.sym(Nat,Nat.sub(j,i),k,N.add_sub_cancel_left(i,k)) :
    {A.copy(_,old,t => A.replay(tail,j,t)) == output(p,w) : Maybe<&2,List<&2,String>>}
  copy_prefix(p,ls,tail,j)

def seek_effect(+r: H.OldRange,+i: Nat,+p: List<&2,String>,+ls: List<&2,String>,
  e: {A.origin(r) == Nat.add(i,List.length(&2,String,p)) : Nat}) ->
  Effect(S.Seek{r} <> Nil{},Cursor{i,append_lines(p,ls)},Cursor{Nat.add(i,List.length(&2,String,p)),ls},p):
  tail => seek_effect.k(r,i,p,ls,e,tail)
