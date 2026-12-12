import Base
import ./text.bend as T

def Aligned(es: List<&2,T.Edit<String>>) -> Type:
  match es:
    case Nil{}: Unit
    case Con{T.Same{old,new},t}: {old == new : String} & Aligned(t)
    case Con{T.Del{_},t}: Aligned(t)
    case Con{T.Ins{_},t}: Aligned(t)

def payload(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{_,t}: t

def copy_head(old: List<&2,String>,rest: List<&2,String>) -> List<&2,String>:
  match old:
    case Nil{}: rest
    case Con{l,_}: l <> rest

def skip_head(old: List<&2,String>) -> List<&2,String>:
  match old:
    case Nil{}: Nil{}
    case Con{_,t}: t

def write_line(produced: Bool,text: String,out: List<&2,String>) -> List<&2,String>:
  match produced:
    case True{}: payload(text) <> out
    case False{}: out

def replay(rs: List<&2,T.Row>,+old: List<&2,String>) -> List<&2,String>:
  match rs:
    case Nil{}: old
    case Con{T.Gap{},t}:
      copy_head(old,replay(t,skip_head(old)))
    case Con{T.Line{txt,+consumed,+produced},t}:
      write_line(U32.is_eq(produced,1),txt,replay(t,Bool.pick(List<&2,String>,U32.is_eq(consumed,1),skip_head(old),old)))

def same_row(show: Bool,+old: String,+new: String,+a: List<&2,String>,+b: List<&2,String>,+rs: List<&2,T.Row>,e: {old == new : String},h: {replay(rs,a) == b : List<&2,String>}) ->
  {replay(Bool.pick(T.Row,show,T.Line{" " ++ new,1,1},T.Gap{}) <> rs,old <> a) == new <> b : List<&2,String>}:
  match show:
    case True{}:
      Equal.cong(List<&2,String>,List<&2,String>,r => new <> r,replay(rs,a),b,h)
    case False{}:
      %e : {old <> replay(rs,a) == _ <> b : List<&2,String>}
      Equal.cong(List<&2,String>,List<&2,String>,r => old <> r,replay(rs,a),b,h)

def replay_rows(+es: List<&2,T.Edit<String>>,+ctx: U32,+back: U32,ok: Aligned(es)) ->
  {replay(T.rows(es,T.ahead(String,es),ctx,back),T.before(String,es)) == T.after(String,es) : List<&2,String>}:
  match es:
    case Nil{}: {==}
    case Con{T.Same{+o,+n},+t}:
      (e,rest) = ok
      +b = U32.min((back + 1 : U32),T.far())
      +d = T.ahead.next(T.ahead(String,t))
      same_row(U32.is_le(b,ctx) || U32.is_le(d,ctx),o,n,T.before(String,t),T.after(String,t),T.rows(t,T.ahead(String,t),ctx,b),e,replay_rows(t,ctx,b,rest))
    case Con{T.Del{+o},+t}: replay_rows(t,ctx,0,ok)
    case Con{T.Ins{+n},+t}:
      Equal.cong(List<&2,String>,List<&2,String>,r => n <> r,replay(T.rows(t,T.ahead(String,t),ctx,0),T.before(String,t)),T.after(String,t),replay_rows(t,ctx,0,ok))
