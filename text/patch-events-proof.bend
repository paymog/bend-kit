import Base
import ./text.bend as T
import ./patch-stream-proof.bend as S
import ./patch-render-shape.bend as F
import ./patch-rows-proof.bend as R

type RowEvent is Data:
  Copy{line: String}
  Change{mode: S.Mode,line: String}

def row(e: RowEvent) -> T.Row:
  match e:
    case Copy{_}: T.Gap{}
    case Change{+k,l}: T.Line{SCon{S.sign(k),l},F.old_lines(k),F.new_lines(k)}

def rows(es: List<&2,RowEvent>) -> List<&2,T.Row>:
  match es:
    case Nil{}: Nil{}
    case Con{x,t}: row(x) <> rows(t)

def before(es: List<&2,RowEvent>,tail: List<&2,String>) -> List<&2,String>:
  match es:
    case Nil{}: tail
    case Con{Copy{l},t}: l <> before(t,tail)
    case Con{Change{S.Insert{},_},t}: before(t,tail)
    case Con{Change{_,l},t}: l <> before(t,tail)

def after(es: List<&2,RowEvent>,tail: List<&2,String>) -> List<&2,String>:
  match es:
    case Nil{}: tail
    case Con{Copy{l},t}: l <> after(t,tail)
    case Con{Change{S.Delete{},_},t}: after(t,tail)
    case Con{Change{_,l},t}: l <> after(t,tail)

def context(show: Bool,l: String) -> RowEvent:
  match show:
    case False{}: Copy{l}
    case True{}: Change{S.Context{},l}

def context_row(show: Bool,+l: String) -> {row(context(show,l)) == Bool.pick(T.Row,show,T.Line{" " ++ l,1,1},T.Gap{}) : T.Row}:
  match show:
    case False{}: {==}
    case True{}: {==}

def context_before(show: Bool,+l: String,+es: List<&2,RowEvent>,+tail: List<&2,String>) ->
  {before(context(show,l) <> es,tail) == l <> before(es,tail) : List<&2,String>}:
  match show:
    case False{}: {==}
    case True{}: {==}

def context_after(show: Bool,+l: String,+es: List<&2,RowEvent>,+tail: List<&2,String>) ->
  {after(context(show,l) <> es,tail) == l <> after(es,tail) : List<&2,String>}:
  match show:
    case False{}: {==}
    case True{}: {==}

def events(es: List<&2,T.Edit<String>>,+ctx: U32,+back: U32) -> List<&2,RowEvent>:
  match es:
    case Nil{}: Nil{}
    case Con{T.Same{_,l},+t}:
      +b = U32.min(U32.add(back,1),T.far())
      +d = T.ahead.next(T.ahead(String,t))
      context(U32.is_le(b,ctx) || U32.is_le(d,ctx),l) <> events(t,ctx,b)
    case Con{T.Del{l},t}: Change{S.Delete{},l} <> events(t,ctx,0)
    case Con{T.Ins{l},t}: Change{S.Insert{},l} <> events(t,ctx,0)

def rows_events(es: List<&2,T.Edit<String>>,+ctx: U32,+back: U32) -> {rows(events(es,ctx,back)) == T.rows(es,T.ahead(String,es),ctx,back) : List<&2,T.Row>}:
  match es:
    case Nil{}: {==}
    case Con{T.Same{_,+l},+t}:
      +b = U32.min(U32.add(back,1),T.far())
      +d = T.ahead.next(T.ahead(String,t))
      +show = U32.is_le(b,ctx) || U32.is_le(d,ctx)
      %context_row(show,l) : {row(context(show,l)) <> rows(events(t,ctx,b)) == _ <> T.rows(t,T.ahead(String,t),ctx,b) : List<&2,T.Row>}
      Equal.cong(List<&2,T.Row>,List<&2,T.Row>,rs => row(context(show,l)) <> rs,rows(events(t,ctx,b)),T.rows(t,T.ahead(String,t),ctx,b),rows_events(t,ctx,b))
    case Con{T.Del{+l},+t}:
      Equal.cong(List<&2,T.Row>,List<&2,T.Row>,rs => T.Line{"-" ++ l,1,0} <> rs,rows(events(t,ctx,0)),T.rows(t,T.ahead(String,t),ctx,0),rows_events(t,ctx,0))
    case Con{T.Ins{+l},+t}:
      Equal.cong(List<&2,T.Row>,List<&2,T.Row>,rs => T.Line{"+" ++ l,0,1} <> rs,rows(events(t,ctx,0)),T.rows(t,T.ahead(String,t),ctx,0),rows_events(t,ctx,0))

def before_events(es: List<&2,T.Edit<String>>,+ctx: U32,+back: U32,h: R.Aligned(es)) ->
  {before(events(es,ctx,back),Nil{}) == T.before(String,es) : List<&2,String>}:
  match es:
    case Nil{}: {==}
    case Con{T.Same{+old,+l},+t}:
      (e,rest) = h
      +b = U32.min(U32.add(back,1),T.far())
      +d = T.ahead.next(T.ahead(String,t))
      +show = U32.is_le(b,ctx) || U32.is_le(d,ctx)
      +xs = events(t,ctx,b)
      %Equal.sym(List<&2,String>,before(context(show,l) <> xs,Nil{}),l <> before(xs,Nil{}),context_before(show,l,xs,Nil{})) :
        {_ == old <> T.before(String,t) : List<&2,String>}
      %Equal.sym(String,old,l,e) : {l <> before(xs,Nil{}) == _ <> T.before(String,t) : List<&2,String>}
      Equal.cong(List<&2,String>,List<&2,String>,xs2 => l <> xs2,before(xs,Nil{}),T.before(String,t),before_events(t,ctx,b,rest))
    case Con{T.Del{+l},+t}:
      Equal.cong(List<&2,String>,List<&2,String>,xs => l <> xs,before(events(t,ctx,0),Nil{}),T.before(String,t),before_events(t,ctx,0,h))
    case Con{T.Ins{_},t}: before_events(t,ctx,0,h)

def after_events(es: List<&2,T.Edit<String>>,+ctx: U32,+back: U32) -> {after(events(es,ctx,back),Nil{}) == T.after(String,es) : List<&2,String>}:
  match es:
    case Nil{}: {==}
    case Con{T.Same{_,+l},+t}:
      +b = U32.min(U32.add(back,1),T.far())
      +d = T.ahead.next(T.ahead(String,t))
      +show = U32.is_le(b,ctx) || U32.is_le(d,ctx)
      +xs = events(t,ctx,b)
      %Equal.sym(List<&2,String>,after(context(show,l) <> xs,Nil{}),l <> after(xs,Nil{}),context_after(show,l,xs,Nil{})) :
        {_ == l <> T.after(String,t) : List<&2,String>}
      Equal.cong(List<&2,String>,List<&2,String>,xs2 => l <> xs2,after(xs,Nil{}),T.after(String,t),after_events(t,ctx,b))
    case Con{T.Del{_},t}: after_events(t,ctx,0)
    case Con{T.Ins{+l},+t}:
      Equal.cong(List<&2,String>,List<&2,String>,xs => l <> xs,after(events(t,ctx,0),Nil{}),T.after(String,t),after_events(t,ctx,0))
