import Base
import ./text.bend as T
import ./patch-line-proof.bend as P
import ./patch-header-proof.bend as H
import ./patch-physical-proof.bend as R
import ./patch-body-proof.bend as B

type Mode is Data:
  Context{}
  Delete{}
  Insert{}

def sign(k: Mode) -> Char:
  match k:
    case Context{}: Chr{32}
    case Delete{}: Chr{45}
    case Insert{}: Chr{43}

type Command is Data:
  Seek{old: H.OldRange}
  Edit{mode: Mode,line: String}

type Next is Data:
  Next{command: Command,rest: String}

def opened(h: Maybe<&2,R.OpenHunk>) -> Maybe<&2,Next>:
  match h:
    case None{}: None{}
    case Some{R.OpenHunk{old,rest}}: Some{Next{Seek{old},rest}}

def line_read(mode: Mode,p: Maybe<&2,P.BodyLine>) -> Maybe<&2,Next>:
  match p:
    case None{}: None{}
    case Some{P.BodyLine{_,line,rest}}: Some{Next{Edit{mode,line},rest}}

def read_edit(k: Mode,s: String) -> Maybe<&2,Next>:
  line_read(k,P.body_record(P.physical(s)))

def next(s: String) -> Maybe<&2,Next>:
  match s:
    case SCon{Chr{64},t}: opened(R.open_hunk(SCon{Chr{64},t}))
    case SCon{Chr{32},t}: read_edit(Context{},SCon{Chr{32},t})
    case SCon{Chr{45},t}: read_edit(Delete{},SCon{Chr{45},t})
    case SCon{Chr{43},t}: read_edit(Insert{},SCon{Chr{43},t})
    case _: None{}

def prepend(cmd: Command,p: Maybe<&2,List<&2,Command>>) -> Maybe<&2,List<&2,Command>>:
  match p:
    case None{}: None{}
    case Some{xs}: Some{cmd <> xs}

def parse_step(r: Maybe<&2,Next>,more: String -> Maybe<&2,List<&2,Command>>) -> Maybe<&2,List<&2,Command>>:
  match r:
    case None{}: None{}
    case Some{Next{cmd,rest}}: prepend(cmd,more(rest))

def parse(fuel: Nat,s: String) -> Maybe<&2,List<&2,Command>>:
  match fuel s:
    case _ SNil{}: Some{Nil{}}
    case 0n _: None{}
    case 1n+f SCon{+c,+t}: parse_step(next(SCon{c,t}),rest => parse(f,rest))

# A rendering model remembers a body's optional LF separately. The decoder
# receives only bytes of text, never these records or the original edits.
type Atom is Data:
  Range{old_pos: U32,new_pos: U32,old_count: U32,new_count: U32}
  Record{mode: Mode,ended: Bool,payload: String}

def atom_text(x: Atom) -> String:
  match x:
    case Range{o,n,c,d}: T.hunk.show(T.Hunk{o,n,c,d,Nil{}})
    case Record{k,e,s}: B.record(sign(k),B.line(e,s))

def command(x: Atom) -> Command:
  match x:
    case Range{+o,_,+c,_}: Seek{H.OldRange{H.written_origin(U32.is_eq(c,0),o),c}}
    case Record{k,e,s}: Edit{k,B.line(e,s)}

def printed(xs: List<&2,Atom>) -> String:
  match xs:
    case Nil{}: SNil{}
    case Con{x,t}: atom_text(x) ++ printed(t)

def commands(xs: List<&2,Atom>) -> List<&2,Command>:
  match xs:
    case Nil{}: Nil{}
    case Con{x,t}: command(x) <> commands(t)

def WellFormed(x: Atom) -> Type:
  match x:
    case Range{_,_,_,_}: Unit
    case Record{_,_,s}: P.NoLF(s)

def Readable(xs: List<&2,Atom>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{x,t}: WellFormed(x) & Readable(t)

def mark_record(k: Mode,+e: Bool,+s: String,+tail: String) -> {P.marker(B.record(sign(k),B.line(e,s)) ++ tail) == False{} : Bool}:
  match k:
    case Context{}: {==}
    case Delete{}: {==}
    case Insert{}: {==}

def mark_printed(xs: List<&2,Atom>) -> {P.marker(printed(xs)) == False{} : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{Range{_,_,_,_},_}: {==}
    case Con{Record{k,e,s},t}: mark_record(k,e,s,printed(t))

def classify_record(k: Mode,+e: Bool,+s: String,+tail: String) ->
  {next(B.record(sign(k),B.line(e,s)) ++ tail) == read_edit(k,B.record(sign(k),B.line(e,s)) ++ tail) : Maybe<&2,Next>}:
  match k:
    case Context{}: {==}
    case Delete{}: {==}
    case Insert{}: {==}

def sign_not_lf(k: Mode) -> {P.is_lf(sign(k)) == False{} : Bool}:
  match k:
    case Context{}: {==}
    case Delete{}: {==}
    case Insert{}: {==}

def next_record(+s: String,hs: P.NoLF(s),+k: Mode,+e: Bool,+tail: String,hm: {P.marker(tail) == False{} : Bool}) ->
  {next(B.record(sign(k),B.line(e,s)) ++ tail) == Some{Next{Edit{k,B.line(e,s)},tail}} : Maybe<&2,Next>}:
  +str = B.record(sign(k),B.line(e,s)) ++ tail
  %Equal.sym(Maybe<&2,Next>,next(str),read_edit(k,str),classify_record(k,e,s,tail)) :
    {_ == Some{Next{Edit{k,B.line(e,s)},tail}} : Maybe<&2,Next>}
  Equal.cong(Maybe<&2,P.BodyLine>,Maybe<&2,Next>,p => line_read(k,p),P.body_record(P.physical(str)),Some{P.BodyLine{sign(k),B.line(e,s),tail}},
    B.body_written(e,sign(k),s,tail,hs,sign_not_lf(k),hm))

def next_written(x: Atom,+tail: String,h: WellFormed(x),hm: {P.marker(tail) == False{} : Bool}) ->
  {next(atom_text(x) ++ tail) == Some{Next{command(x),tail}} : Maybe<&2,Next>}:
  match x:
    case Range{+o,+n,+c,+d}:
      +str = T.hunk.show(T.Hunk{o,n,c,d,Nil{}}) ++ tail
      +old : H.OldRange = H.OldRange{H.written_origin(U32.is_eq(c,0),o),c}
      Equal.cong(Maybe<&2,R.OpenHunk>,Maybe<&2,Next>,opened,R.open_hunk(str),Some{R.OpenHunk{old,tail}},R.hunk_opened(o,n,c,d,Nil{},tail))
    case Record{+k,+e,+s}: next_record(s,h,k,e,tail,hm)

def parse_atom_record(k: Mode,+e: Bool,+s: String,+tail: String,+f: Nat) ->
  {parse(1n+f,B.record(sign(k),B.line(e,s)) ++ tail) ==
    parse_step(next(B.record(sign(k),B.line(e,s)) ++ tail),rest => parse(f,rest)) : Maybe<&2,List<&2,Command>>}:
  match k:
    case Context{}: {==}
    case Delete{}: {==}
    case Insert{}: {==}

def parse_atom(x: Atom,+tail: String,+f: Nat) ->
  {parse(1n+f,atom_text(x) ++ tail) == parse_step(next(atom_text(x) ++ tail),rest => parse(f,rest)) : Maybe<&2,List<&2,Command>>}:
  match x:
    case Range{_,_,_,_}: {==}
    case Record{k,e,s}:
      parse_atom_record(k,e,s,tail,f)

def parse_empty(slack: Nat) -> {parse(slack,SNil{}) == Some{Nil{}} : Maybe<&2,List<&2,Command>>}:
  match slack:
    case 0n: {==}
    case 1n+_: {==}

def parse_printed(xs: List<&2,Atom>,+slack: Nat,h: Readable(xs)) ->
  {parse(Nat.add(List.length(&2,Atom,xs),slack),printed(xs)) == Some{commands(xs)} : Maybe<&2,List<&2,Command>>}:
  match xs:
    case Nil{}:
      parse_empty(slack)
    case Con{+x,+t}:
      (one,rest) = h
      +s = printed(t)
      +f = Nat.add(List.length(&2,Atom,t),slack)
      +out : Command = command(x)
      %Equal.sym(Maybe<&2,List<&2,Command>>,parse(1n+f,atom_text(x) ++ s),parse_step(next(atom_text(x) ++ s),r => parse(f,r)),parse_atom(x,s,f)) :
        {_ == Some{out <> commands(t)} : Maybe<&2,List<&2,Command>>}
      %Equal.sym(Maybe<&2,Next>,next(atom_text(x) ++ s),Some{Next{out,s}},next_written(x,s,one,mark_printed(t))) :
        {parse_step(_,r => parse(f,r)) == Some{out <> commands(t)} : Maybe<&2,List<&2,Command>>}
      Equal.cong(Maybe<&2,List<&2,Command>>,Maybe<&2,List<&2,Command>>,p => prepend(out,p),parse(f,s),Some{commands(t)},parse_printed(t,slack,rest))

