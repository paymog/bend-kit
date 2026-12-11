import Base
import ./text.bend as T
import ./patch-decimal-proof.bend as D
import ./patch-token-proof.bend as K

# The old range is the only header field needed to apply the patch.
type OldRange is Data:
  OldRange{origin: U32,count: U32}

def with_count(+origin: U32,parsed: Maybe<&2,U32>) -> Maybe<&2,OldRange>:
  match parsed:
    case None{}: None{}
    case Some{count}: Some{OldRange{origin,count}}

def count(x: Maybe<&2,K.Token>,+origin: U32) -> Maybe<&2,OldRange>:
  match x:
    case Some{K.Token{digit,32,_}}: with_count(origin,U32.read.go(digit,0))
    case _: None{}

def origin(x: Maybe<&2,U32>,+comma: Bool,rest: String) -> Maybe<&2,OldRange>:
  match x:
    case None{}: None{}
    case Some{+o}:
      match comma:
        case False{}: Some{OldRange{o,1}}
        case True{}: count(K.take(rest),o)

def range(r: Maybe<&2,K.Token>) -> Maybe<&2,OldRange>:
  match r:
    case Some{K.Token{digits,+delim,rest}}: origin(U32.read.go(digits,0),U32.is_eq(delim,44),rest)
    case None{}: None{}

def header(line: String) -> Maybe<&2,OldRange>:
  match line:
    case SCon{Chr{64},SCon{Chr{64},SCon{Chr{32},SCon{Chr{45},t}}}}: range(K.take(t))
    case _: None{}

def sing(+o: U32,+suffix: String) ->
  {range(K.take(U32.show(o) ++ SCon{Chr{32},suffix})) == Some{OldRange{o,1}} : Maybe<&2,OldRange>}:
  +s = U32.show(o)
  +p = K.take(s ++ SCon{Chr{32},suffix})
  +q : Maybe<&2,K.Token> = Some{K.Token{s,32,suffix}}
  +r : Maybe<&2,OldRange> = Some{OldRange{o,1}}
  Equal.trans(Maybe<&2,OldRange>,range(p),range(q),r,
    Equal.cong(Maybe<&2,K.Token>,Maybe<&2,OldRange>,range,p,q,K.shown(o,32,suffix,{==})),
    Equal.cong(Maybe<&2,U32>,Maybe<&2,OldRange>,x => origin(x,False{},suffix),U32.read.go(s,0),Some{o},D.shown(o)))

def counted(+o: U32,+c: U32,+suffix: String) ->
  {count(K.take(U32.show(c) ++ SCon{Chr{32},suffix}),o) == Some{OldRange{o,c}} : Maybe<&2,OldRange>}:
  +s = U32.show(c)
  +p = K.take(s ++ SCon{Chr{32},suffix})
  +q : Maybe<&2,K.Token> = Some{K.Token{s,32,suffix}}
  +r : Maybe<&2,OldRange> = Some{OldRange{o,c}}
  Equal.trans(Maybe<&2,OldRange>,count(p,o),count(q,o),r,
    Equal.cong(Maybe<&2,K.Token>,Maybe<&2,OldRange>,x => count(x,o),p,q,K.shown(c,32,suffix,{==})),
    Equal.cong(Maybe<&2,U32>,Maybe<&2,OldRange>,x => with_count(o,x),U32.read.go(s,0),Some{c},D.shown(c)))

def multiple(+o: U32,+c: U32,+suffix: String) ->
  {range(K.take(U32.show(o) ++ SCon{Chr{44},U32.show(c) ++ SCon{Chr{32},suffix}})) == Some{OldRange{o,c}} : Maybe<&2,OldRange>}:
  +s = U32.show(o)
  +t : String = U32.show(c) ++ SCon{Chr{32},suffix}
  +p = K.take(s ++ SCon{Chr{44},t})
  +q : Maybe<&2,K.Token> = Some{K.Token{s,44,t}}
  +r : Maybe<&2,OldRange> = Some{OldRange{o,c}}
  +z = origin(Some{o},True{},t)
  Equal.trans(Maybe<&2,OldRange>,range(p),range(q),r,
    Equal.cong(Maybe<&2,K.Token>,Maybe<&2,OldRange>,range,p,q,K.shown(o,44,t,{==})),
    Equal.trans(Maybe<&2,OldRange>,range(q),z,r,
      Equal.cong(Maybe<&2,U32>,Maybe<&2,OldRange>,x => origin(x,True{},t),U32.read.go(s,0),Some{o},D.shown(o)),counted(o,c,suffix)))
