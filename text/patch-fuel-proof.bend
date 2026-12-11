import Base
import ./patch-stream-proof.bend as S
import ./patch-body-proof.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def prefix_le(s: String,+t: String) -> N.le(String.length(t),String.length(s ++ t)):
  match s:
    case SNil{}: N.le_refl(String.length(t))
    case SCon{_,+tail}:
      +n = String.length(tail ++ t)
      N.le_trans(String.length(t),n,1n+n,prefix_le(tail,t),N.le_add_left(n,1n))

def Nonempty(+s: String) -> Type:
  &c: Char -> &tail: String -> {s == SCon{c,tail} : String}

def strip(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{_,t}: t

def nonempty_record(k: S.Mode,+e: Bool,+s: String) -> Nonempty(B.record(S.sign(k),B.line(e,s))):
  match k:
    case S.Context{}: (Chr{32},(strip(B.record(Chr{32},B.line(e,s))),{==}))
    case S.Delete{}: (Chr{45},(strip(B.record(Chr{45},B.line(e,s))),{==}))
    case S.Insert{}: (Chr{43},(strip(B.record(Chr{43},B.line(e,s))),{==}))

def nonempty_atom(x: S.Atom) -> Nonempty(S.atom_text(x)):
  match x:
    case S.Range{+o,+n,+c,+d}: (Chr{64},(strip(S.atom_text(S.Range{o,n,c,d})),{==}))
    case S.Record{k,e,s}: nonempty_record(k,e,s)

def prepend_room(+s: String,+t: String,+n: Nat,h: N.le(n,String.length(t)),some: Nonempty(s)) ->
  N.le(1n+n,String.length(s ++ t)):
  (+c,rest) = some
  (+tail,eq) = rest
  %Equal.sym(String,s,SCon{c,tail},eq) : N.le(1n+n,String.length(_ ++ t))
  +j = String.length(tail ++ t)
  N.succ_le_succ(n,j,N.le_trans(n,String.length(t),j,h,prefix_le(tail,t)))

def printed_room(xs: List<&2,S.Atom>) -> N.le(List.length(&2,S.Atom,xs),String.length(S.printed(xs))):
  match xs:
    case Nil{}: {==}
    case Con{+x,+t}:
      prepend_room(S.atom_text(x),S.printed(t),List.length(&2,S.Atom,t),printed_room(t),nonempty_atom(x))

def parse_room(+xs: List<&2,S.Atom>,+fuel: Nat,h: N.le(List.length(&2,S.Atom,xs),fuel),readable: S.Readable(xs)) ->
  {S.parse(fuel,S.printed(xs)) == Some{S.commands(xs)} : Maybe<&2,List<&2,S.Command>>}:
  +n = List.length(&2,S.Atom,xs)
  %N.add_sub_of_le(n,fuel,h) : {S.parse(_,S.printed(xs)) == Some{S.commands(xs)} : Maybe<&2,List<&2,S.Command>>}
  S.parse_printed(xs,Nat.sub(fuel,n),readable)
