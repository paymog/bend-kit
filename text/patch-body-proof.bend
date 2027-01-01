import Base
import ./text.bend as T
import ./patch-line-proof.bend as P
import ./patch-header-proof.bend as H

def line(ended: Bool,s: String) -> String:
  match ended:
    case False{}: s
    case True{}: s ++ "\n"

def append_nil(s: String) -> {s ++ SNil{} == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{+c,+t}:
      Equal.cong(String,String,x => SCon{c,x},t ++ SNil{},t,append_nil(t))

def starts_lf_step(b: Bool,s: String) -> {String.starts_with.go.if(SNil{},s,b) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def ends_true(s: String,+a: String) -> {String.starts_with.go("\n",String.reverse.go(s ++ "\n",a)) == True{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{c,t}: ends_true(t,SCon{c,a})

def ends_false(s: String,+a: String,hs: P.NoLF(s),ha: {String.starts_with.go("\n",a) == False{} : Bool}) ->
  {String.starts_with.go("\n",String.reverse.go(s,a)) == False{} : Bool}:
  match s:
    case SNil{}: ha
    case SCon{+c,+t}:
      (first,rest) = hs
      +b : String = SCon{c,a}
      ends_false(t,b,rest,
        Equal.trans(Bool,String.starts_with.go("\n",b),P.is_lf(c),False{},starts_lf_step(P.is_lf(c),a),first))

def record(+sign: Char,+l: String) -> String:
  +s : String = SCon{sign,l}
  s ++ T.eol(s)

def both_no_lf(-R: Type,s: String,h: P.NoLF(s),k: P.NoLF(s) -> P.NoLF(s) -> R) -> R:
  match s:
    case SNil{}: k(Unit{},Unit{})
    case SCon{+c,+t}:
      (first,rest) = h
      +e : {P.is_lf(c) == False{} : Bool} = first
      both_no_lf(R,t,rest,a => b => k((e,a),(e,b)))

def body_written_no_end(+sign: Char,+s: String,+tail: String,+hc: {P.is_lf(sign) == False{} : Bool},
  h_end: P.NoLF(s),h_split: P.NoLF(s)) ->
  {P.body_record(P.physical(record(sign,s) ++ tail)) == Some{P.BodyLine{sign,s,tail}} : Maybe<&2,P.BodyLine>}:
  +text : String = SCon{sign,s}
  %Equal.sym(Bool,String.ends_with(text,"\n"),False{},ends_false(text,SNil{},(hc,h_end),{==})) :
    {P.body_record(P.physical((text ++ Bool.pick(String,_,"","\n\\ No newline at end of file\n")) ++ tail)) ==
      Some{P.BodyLine{sign,s,tail}} : Maybe<&2,P.BodyLine>}
  %Equal.sym(String,(text ++ "\n\\ No newline at end of file\n") ++ tail,text ++ "\n\\ No newline at end of file\n" ++ tail,
    H.append_assoc(text,"\n\\ No newline at end of file\n",tail)) :
    {P.body_record(P.physical(_)) == Some{P.BodyLine{sign,s,tail}} : Maybe<&2,P.BodyLine>}
  P.no_newline(sign,s,tail,hc,h_split)

def body_written(ended: Bool,+sign: Char,+s: String,+tail: String,hs: P.NoLF(s),hc: {P.is_lf(sign) == False{} : Bool},
  hm: {P.marker(tail) == False{} : Bool}) ->
  {P.body_record(P.physical(record(sign,line(ended,s)) ++ tail)) == Some{P.BodyLine{sign,line(ended,s),tail}} : Maybe<&2,P.BodyLine>}:
  match ended:
    case True{}:
      +text : String = SCon{sign,s ++ "\n"}
      %Equal.sym(Bool,String.ends_with(text,"\n"),True{},ends_true(SCon{sign,s},SNil{})) :
        {P.body_record(P.physical((text ++ Bool.pick(String,_,"","\n\\ No newline at end of file\n")) ++ tail)) ==
          Some{P.BodyLine{sign,s ++ "\n",tail}} : Maybe<&2,P.BodyLine>}
      %Equal.sym(String,text ++ SNil{},text,append_nil(text)) :
        {P.body_record(P.physical(_ ++ tail)) == Some{P.BodyLine{sign,s ++ "\n",tail}} : Maybe<&2,P.BodyLine>}
      %Equal.sym(String,text ++ tail,SCon{sign,s} ++ "\n" ++ tail,H.append_assoc(SCon{sign,s},"\n",tail)) :
        {P.body_record(P.physical(_)) == Some{P.BodyLine{sign,s ++ "\n",tail}} : Maybe<&2,P.BodyLine>}
      P.newline(sign,s,tail,hc,hs,hm)
    case False{}:
      both_no_lf({P.body_record(P.physical(record(sign,s) ++ tail)) == Some{P.BodyLine{sign,s,tail}} : Maybe<&2,P.BodyLine>},
        s,hs,a => b => body_written_no_end(sign,s,tail,hc,a,b))

