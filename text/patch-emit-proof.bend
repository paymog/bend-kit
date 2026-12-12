import Base
import ./text.bend as T

type PatchHunk is Data:
  PatchHunk{old_pos: U32,new_pos: U32,old_count: U32,new_count: U32,reverse_body: List<&2,String>}

def body(lines: List<&2,String>) -> List<&2,String>:
  match lines:
    case Nil{}: Nil{}
    case Con{+l,t}: (l ++ T.eol(l)) <> body(t)

def pack(h: PatchHunk) -> T.Hunk:
  PatchHunk{o,n,ol,nl,ls} = h
  T.Hunk{o,n,ol,nl,body(ls)}

def optional(h: Maybe<&2,PatchHunk>) -> Maybe<&2,T.Hunk>:
  match h:
    case None{}: None{}
    case Some{x}: Some{pack(x)}

def open_hunk(cur: Maybe<&2,PatchHunk>,+o: U32,+n: U32) -> PatchHunk:
  match cur:
    case None{}: PatchHunk{o,n,0,0,Nil{}}
    case Some{h}: h

def add(h: PatchHunk,text: String,+old: U32,+new: U32) -> PatchHunk:
  PatchHunk{o,n,ol,nl,ls} = h
  PatchHunk{o,n,(ol + old : U32),(nl + new : U32),text <> ls}

def close_hunk(cur: Maybe<&2,PatchHunk>,out: List<&2,PatchHunk>) -> List<&2,PatchHunk>:
  match cur:
    case None{}: out
    case Some{h}: h <> out

def render(hs: List<&2,PatchHunk>) -> List<&2,String>:
  match hs:
    case Nil{}: Nil{}
    case Con{h,t}: T.hunk.show(pack(h)) <> render(t)

def emit(rs: List<&2,T.Row>,+o: U32,+n: U32,cur: Maybe<&2,PatchHunk>,out: List<&2,PatchHunk>) -> List<&2,PatchHunk>:
  match rs:
    case Nil{}: close_hunk(cur,out)
    case Con{T.Gap{},t}:
      emit(t,(o + 1 : U32),(n + 1 : U32),None{},close_hunk(cur,out))
    case Con{T.Line{text,+old,+new},t}:
      emit(t,(o + old : U32),(n + new : U32),Some{add(open_hunk(cur,o,n),text,old,new)},out)

def open_pack(+cur: Maybe<&2,PatchHunk>,+o: U32,+n: U32) -> {T.open(optional(cur),o,n) == pack(open_hunk(cur,o,n)) : T.Hunk}:
  match cur:
    case None{}: {==}
    case Some{h}: {==}

def add_pack(+h: PatchHunk,+text: String,+o: U32,+n: U32) -> {T.hunk.add(pack(h),text,o,n) == pack(add(h,text,o,n)) : T.Hunk}:
  match h:
    case PatchHunk{os,ns,ol,nl,lines}: {==}

def close_pack(+cur: Maybe<&2,PatchHunk>,+out: List<&2,PatchHunk>) -> {T.close(optional(cur),render(out)) == render(close_hunk(cur,out)) : List<&2,String>}:
  match cur:
    case None{}: {==}
    case Some{h}: {==}

def emitted(+rs: List<&2,T.Row>,+o: U32,+n: U32,+cur: Maybe<&2,PatchHunk>,+out: List<&2,PatchHunk>) ->
  {T.emit(rs,o,n,optional(cur),render(out)) == render(emit(rs,o,n,cur,out)) : List<&2,String>}:
  match rs:
    case Nil{}: close_pack(cur,out)
    case Con{T.Gap{},+t}:
      +i = (o + 1 : U32)
      +j = (n + 1 : U32)
      +next = close_hunk(cur,out)
      %Equal.sym(List<&2,String>,T.close(optional(cur),render(out)),render(next),close_pack(cur,out)) :
        {T.emit(t,i,j,None{},_) == render(emit(t,i,j,None{},next)) : List<&2,String>}
      emitted(t,i,j,None{},next)
    case Con{T.Line{+text,+old,+new},+t}:
      +h = open_hunk(cur,o,n)
      +a = T.hunk.add(T.open(optional(cur),o,n),text,old,new)
      +b = T.hunk.add(pack(h),text,old,new)
      +c = pack(add(h,text,old,new))
      +i = (o + old : U32)
      +j = (n + new : U32)
      +next : Maybe<&2,PatchHunk> = Some{add(h,text,old,new)}
      +e = Equal.trans(T.Hunk,a,b,c,Equal.cong(T.Hunk,T.Hunk,x => T.hunk.add(x,text,old,new),T.open(optional(cur),o,n),pack(h),open_pack(cur,o,n)),add_pack(h,text,old,new))
      %Equal.sym(T.Hunk,a,c,e) : {T.emit(t,i,j,Some{_},render(out)) == render(emit(t,i,j,next,out)) : List<&2,String>}
      emitted(t,i,j,next,out)

def unified(+old: String,+new: String,+es: List<&2,T.Edit<String>>,+ctx: U32) ->
  {T.unified(old,new,es,ctx) == T.unified.fin(render(emit(T.rows(es,T.ahead(String,es),ctx,T.far()),0,0,None{},Nil{})),old,new) : String}:
  +rs = T.rows(es,T.ahead(String,es),ctx,T.far())
  Equal.cong(List<&2,String>,String,h => T.unified.fin(h,old,new),T.emit(rs,0,0,None{},Nil{}),render(emit(rs,0,0,None{},Nil{})),emitted(rs,0,0,None{},Nil{}))
