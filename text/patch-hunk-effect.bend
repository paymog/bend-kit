import Base
import ./patch-header-proof.bend as H
import ./patch-emit-proof.bend as E
import ./patch-stream-proof.bend as S
import ./patch-render-proof.bend as V
import ./patch-apply-proof.bend as A
import ./patch-replay-effect.bend as R

def row_acc.if(k: Maybe<&2,S.Mode>,s: String,+p: List<&2,S.Command>,+q: List<&2,S.Command>) ->
  {V.row_cmd.if(k,s,R.append_cmds(p,q)) == R.append_cmds(V.row_cmd.if(k,s,p),q) : List<&2,S.Command>}:
  match k:
    case None{}: {==}
    case Some{_}: {==}

def row_acc(s: String,+p: List<&2,S.Command>,+q: List<&2,S.Command>) ->
  {V.row_cmd(s,R.append_cmds(p,q)) == R.append_cmds(V.row_cmd(s,p),q) : List<&2,S.Command>}:
  match s:
    case SNil{}: {==}
    case SCon{c,t}: row_acc.if(V.mode(c),t,p,q)

def body_acc(ls: List<&2,String>,+p: List<&2,S.Command>,+q: List<&2,S.Command>) ->
  {V.body_cmds(ls,R.append_cmds(p,q)) == R.append_cmds(V.body_cmds(ls,p),q) : List<&2,S.Command>}:
  match ls:
    case Nil{}: {==}
    case Con{+l,+t}:
      +r = V.row_cmd(l,p)
      %Equal.sym(List<&2,S.Command>,V.row_cmd(l,R.append_cmds(p,q)),R.append_cmds(r,q),row_acc(l,p,q)) :
        {V.body_cmds(t,_) == R.append_cmds(V.body_cmds(t,r),q) : List<&2,S.Command>}
      body_acc(t,r,q)

def hunk_acc(hs: List<&2,E.PatchHunk>,+p: List<&2,S.Command>,+q: List<&2,S.Command>) ->
  {V.hunk_stream(hs,R.append_cmds(p,q)) == R.append_cmds(V.hunk_stream(hs,p),q) : List<&2,S.Command>}:
  match hs:
    case Nil{}: {==}
    case Con{+h,+t}:
      +c = V.hunk_cmds(h)
      %R.append_assoc(S.Command,c,p,q) :
        {V.hunk_stream(t,_) == R.append_cmds(V.hunk_stream(t,R.append_cmds(c,p)),q) : List<&2,S.Command>}
      hunk_acc(t,R.append_cmds(c,p),q)

def raw_body(h: E.PatchHunk) -> List<&2,String>:
  E.PatchHunk{_,_,_,_,ls} = h
  ls

def pos(h: E.PatchHunk) -> U32:
  E.PatchHunk{o,_,_,_,_} = h
  o

def body_add(h: E.PatchHunk,+s: String,+o: U32,+n: U32) ->
  {V.body_cmds(raw_body(E.add(h,s,o,n)),Nil{}) == R.append_cmds(V.body_cmds(raw_body(h),Nil{}),V.row_cmd(s,Nil{})) : List<&2,S.Command>}:
  match h:
    case E.PatchHunk{_,_,_,_,ls}: body_acc(ls,Nil{},V.row_cmd(s,Nil{}))

def extend(+h: E.PatchHunk,+s: String,+o: U32,+n: U32,+start: R.Cursor,+mid: R.Cursor,+stop: R.Cursor,
  +pre: List<&2,String>,+suffix: List<&2,String>,before: R.Effect(V.body_cmds(raw_body(h),Nil{}),start,mid,pre),
  after: R.Effect(V.row_cmd(s,Nil{}),mid,stop,suffix)) ->
  R.Effect(V.body_cmds(raw_body(E.add(h,s,o,n)),Nil{}),start,stop,R.append_lines(pre,suffix)):
  +cs = V.body_cmds(raw_body(h),Nil{})
  +line = V.row_cmd(s,Nil{})
  %Equal.sym(List<&2,S.Command>,V.body_cmds(raw_body(E.add(h,s,o,n)),Nil{}),R.append_cmds(cs,line),body_add(h,s,o,n)) :
    R.Effect(_,start,stop,R.append_lines(pre,suffix))
  R.plus(cs,line,start,mid,stop,pre,suffix,before,after)

def range(h: E.PatchHunk) -> H.OldRange:
  E.PatchHunk{+o,_,+c,_,_} = h
  H.OldRange{H.written_origin(U32.is_eq(c,0),o),c}

def hunk_done(h: E.PatchHunk,+k: Nat,+gaps: List<&2,String>,+old: List<&2,String>,+stop: R.Cursor,+out: List<&2,String>,
  ep: {A.origin(range(h)) == Nat.add(k,List.length(&2,String,gaps)) : Nat},
  body: R.Effect(V.body_cmds(raw_body(h),Nil{}),R.Cursor{Nat.add(k,List.length(&2,String,gaps)),old},stop,out)) ->
  R.Effect(V.hunk_cmds(h),R.Cursor{k,R.append_lines(gaps,old)},stop,R.append_lines(gaps,out)):
  match h:
    case E.PatchHunk{+o,_,+c,_,+ls}:
      +r : H.OldRange = H.OldRange{H.written_origin(U32.is_eq(c,0),o),c}
      +beg : R.Cursor = R.Cursor{k,R.append_lines(gaps,old)}
      +at = Nat.add(k,List.length(&2,String,gaps))
      +mid : R.Cursor = R.Cursor{at,old}
      R.plus(S.Seek{r} <> Nil{},V.body_cmds(ls,Nil{}),beg,mid,stop,gaps,out,R.seek_effect(r,k,gaps,old,ep),body)

def flush(+out: List<&2,E.PatchHunk>,+h: E.PatchHunk,+begin: R.Cursor,+cut: R.Cursor,+end: R.Cursor,
  +prefix: List<&2,String>,+suffix: List<&2,String>,l: R.Effect(V.hunk_stream(out,Nil{}),begin,cut,prefix),
  r: R.Effect(V.hunk_cmds(h),cut,end,suffix)) -> R.Effect(V.hunk_stream(h <> out,Nil{}),begin,end,R.append_lines(prefix,suffix)):
  +a = V.hunk_stream(out,Nil{})
  +b = V.hunk_cmds(h)
  %Equal.sym(List<&2,S.Command>,R.append_cmds(b,Nil{}),b,R.append_nil(S.Command,b)) :
    R.Effect(V.hunk_stream(out,_),begin,end,R.append_lines(prefix,suffix))
  %Equal.sym(List<&2,S.Command>,V.hunk_stream(out,b),R.append_cmds(a,b),hunk_acc(out,Nil{},b)) :
    R.Effect(_,begin,end,R.append_lines(prefix,suffix))
  R.plus(a,b,begin,cut,end,prefix,suffix,l,r)
