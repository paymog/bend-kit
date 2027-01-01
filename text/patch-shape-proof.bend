import Base
import ./text.bend as T
import ./patch-body-proof.bend as B
import ./patch-line-proof.bend as P
import ./patch-header-proof.bend as H
import ../lemmas/perfect.bend as Q

# A line contains no LF except for an optional final terminator.
def LineShape(+s: String) -> Type:
  &ended: Bool -> &data: String -> {s == B.line(ended,data) : String} & P.NoLF(data)

def LinesShape(ls: List<&2,String>) -> Type:
  match ls:
    case Nil{}: Unit
    case Con{l,t}: LineShape(l) & LinesShape(t)

def push_line.at(ended: Bool,+c: Char,+s: String,+data: String,e: {s == B.line(ended,data) : String},
  hc: {P.is_lf(c) == False{} : Bool},hd: P.NoLF(data)) -> LineShape(SCon{c,s}):
  match ended:
    case True{}:
      (True{},(SCon{c,data},(Equal.cong(String,String,x => SCon{c,x},s,data ++ "\n",e),(hc,hd))))
    case False{}:
      (False{},(SCon{c,data},(Equal.cong(String,String,x => SCon{c,x},s,data,e),(hc,hd))))

def push_line(+c: Char,+s: String,hc: {P.is_lf(c) == False{} : Bool},h: LineShape(s)) -> LineShape(SCon{c,s}):
  (ended,rest) = h
  (data,tail) = rest
  (e,hd) = tail
  push_line.at(ended,c,s,data,e,hc,hd)

def push_lines(+c: Char,ls: List<&2,String>,hc: {P.is_lf(c) == False{} : Bool},h: LinesShape(ls)) -> LinesShape(T.lines.push(c,ls)):
  match ls:
    case Nil{}: ((False{},(SCon{c,SNil{}},({==},(hc,Unit{})))),Unit{})
    case Con{+l,t}:
      (first,rest) = h
      (push_line(c,l,hc,first),rest)

def no_split(c: U32,+t: String,e: {P.is_lf(Chr{c}) == False{} : Bool}) ->
  {T.lines(SCon{Chr{c},t}) == T.lines.push(Chr{c},T.lines(t)) : List<&2,String>}:
  match c:
    case 10: Empty.absurd({T.lines(SCon{Chr{10},t}) == T.lines.push(Chr{10},T.lines(t)) : List<&2,String>},
      Q.ft(Equal.sym(Bool,True{},False{},e)))
    case U32{WCon{True{},_}}: {==}
    case U32{WCon{False{},WCon{False{},_}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{True{},_}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{False{},_}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}
    case U32{WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}

def line_case(lf: Bool,+c: U32,+t: String,+e: {P.is_lf(Chr{c}) == lf : Bool},h: LinesShape(T.lines(t))) ->
  LinesShape(T.lines(SCon{Chr{c},t})):
  match lf:
    case True{}:
      %Equal.sym(U32,c,10,H.word_eq(c,10,e)) : LinesShape(T.lines(SCon{Chr{_},t}))
      ((True{},(SNil{},({==},Unit{}))),h)
    case False{}:
      %Equal.sym(List<&2,String>,T.lines(SCon{Chr{c},t}),T.lines.push(Chr{c},T.lines(t)),no_split(c,t,e)) : LinesShape(_)
      push_lines(Chr{c},T.lines(t),e,h)

def lines_shape(s: String) -> LinesShape(T.lines(s)):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c},+t}: line_case(P.is_lf(Chr{c}),c,t,{==},lines_shape(t))

def EditShape(es: List<&2,T.Edit<String>>) -> Type:
  match es:
    case Nil{}: Unit
    case Con{T.Same{_,n},t}: LineShape(n) & EditShape(t)
    case Con{T.Del{o},t}: LineShape(o) & EditShape(t)
    case Con{T.Ins{n},t}: LineShape(n) & EditShape(t)

def edit_shape(es: List<&2,T.Edit<String>>,ha: LinesShape(T.before(String,es)),hb: LinesShape(T.after(String,es))) -> EditShape(es):
  match es:
    case Nil{}: Unit{}
    case Con{T.Same{_,_},t}:
      (_,a) = ha
      (l,b) = hb
      (l,edit_shape(t,a,b))
    case Con{T.Del{_},t}:
      (l,a) = ha
      (l,edit_shape(t,a,hb))
    case Con{T.Ins{_},t}:
      (l,b) = hb
      (l,edit_shape(t,ha,b))
