import Base
import ./text.bend as T
import ./patch-shape-proof.bend as F
import ./patch-stream-proof.bend as S
import ./patch-emit-proof.bend as E

def old_lines(k: S.Mode) -> U32:
  match k:
    case S.Insert{}: 0
    case _: 1

def new_lines(k: S.Mode) -> U32:
  match k:
    case S.Delete{}: 0
    case _: 1

def Signed(+s: String) -> Type:
  &k: S.Mode -> &l: String -> {s == SCon{S.sign(k),l} : String} & F.LineShape(l)

def RowShape(r: T.Row) -> Type:
  match r:
    case T.Gap{}: Unit
    case T.Line{text,o,n}: &k: S.Mode -> &l: String -> {text == SCon{S.sign(k),l} : String} &
      ({o == old_lines(k) : U32} & ({n == new_lines(k) : U32} & F.LineShape(l)))

def RowsShape(rs: List<&2,T.Row>) -> Type:
  match rs:
    case Nil{}: Unit
    case Con{h,t}: RowShape(h) & RowsShape(t)

def signed_row(+s: String,+o: U32,+n: U32,h: RowShape(T.Line{s,o,n})) -> Signed(s):
  (k,p) = h
  (l,q) = p
  (same,r) = q
  (_,u) = r
  (_,shape) = u
  (k,(l,(same,shape)))

def same_shape(show: Bool,+n: String,h: F.LineShape(n)) -> RowShape(Bool.pick(T.Row,show,T.Line{" " ++ n,1,1},T.Gap{})):
  match show:
    case True{}: (S.Context{},(n,({==},({==},({==},h)))))
    case False{}: Unit{}

def rows_shape(+es: List<&2,T.Edit<String>>,+ctx: U32,+back: U32,h: F.EditShape(es)) ->
  RowsShape(T.rows(es,T.ahead(String,es),ctx,back)):
  match es:
    case Nil{}: Unit{}
    case Con{T.Same{_,+n},+t}:
      (l,rest) = h
      +b = U32.min(U32.add(back,1),T.far())
      +d = T.ahead.next(T.ahead(String,t))
      (same_shape(U32.is_le(b,ctx) || U32.is_le(d,ctx),n,l),rows_shape(t,ctx,b,rest))
    case Con{T.Del{+o},+t}:
      (l,rest) = h
      ((S.Delete{},(o,({==},({==},({==},l))))),rows_shape(t,ctx,0,rest))
    case Con{T.Ins{+n},+t}:
      (l,rest) = h
      ((S.Insert{},(n,({==},({==},({==},l))))),rows_shape(t,ctx,0,rest))

def BodyShape(ls: List<&2,String>) -> Type:
  match ls:
    case Nil{}: Unit
    case Con{l,t}: Signed(l) & BodyShape(t)

def HunkShape(h: E.PatchHunk) -> Type:
  E.PatchHunk{_,_,_,_,body} = h
  BodyShape(body)

def OptionalShape(h: Maybe<&2,E.PatchHunk>) -> Type:
  match h:
    case None{}: Unit
    case Some{p}: HunkShape(p)

def HunksShape(hs: List<&2,E.PatchHunk>) -> Type:
  match hs:
    case Nil{}: Unit
    case Con{h,t}: HunkShape(h) & HunksShape(t)

def open_shape(cur: Maybe<&2,E.PatchHunk>,+o: U32,+n: U32,h: OptionalShape(cur)) -> HunkShape(E.open_hunk(cur,o,n)):
  match cur:
    case None{}: Unit{}
    case Some{_}: h

def add_shape(h: E.PatchHunk,+s: String,+o: U32,+n: U32,line: Signed(s),rest: HunkShape(h)) -> HunkShape(E.add(h,s,o,n)):
  match h:
    case E.PatchHunk{_,_,_,_,_}: (line,rest)

def close_shape(cur: Maybe<&2,E.PatchHunk>,+out: List<&2,E.PatchHunk>,h: OptionalShape(cur),tail: HunksShape(out)) ->
  HunksShape(E.close_hunk(cur,out)):
  match cur:
    case None{}: tail
    case Some{_}: (h,tail)

def emitted_shape(rs: List<&2,T.Row>,+o: U32,+n: U32,+cur: Maybe<&2,E.PatchHunk>,+out: List<&2,E.PatchHunk>,
  rows: RowsShape(rs),active: OptionalShape(cur),closed: HunksShape(out)) -> HunksShape(E.emit(rs,o,n,cur,out)):
  match rs:
    case Nil{}: close_shape(cur,out,active,closed)
    case Con{T.Gap{},t}:
      (_,ht) = rows
      emitted_shape(t,U32.add(o,1),U32.add(n,1),None{},E.close_hunk(cur,out),ht,Unit{},close_shape(cur,out,active,closed))
    case Con{T.Line{+s,+old,+new},t}:
      (line,ht) = rows
      +h = E.open_hunk(cur,o,n)
      emitted_shape(t,U32.add(o,old),U32.add(n,new),Some{E.add(h,s,old,new)},out,ht,
        add_shape(h,s,old,new,signed_row(s,old,new,line),open_shape(cur,o,n,active)),closed)
