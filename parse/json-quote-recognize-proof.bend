import Base
import ./json-quote-token-proof.bend as Token
import ./json-string-grammar-proof.bend as G
import ./json-string-spans-proof.bend as Span
import ../bytes/append-proof.bend as Word
import bend-mathlib@0.8.0.0/nat.bend as N

def body(+xs: List<&2,G.ScalarPiece>,tail: String) -> String:
  Span.spelling(G.glyphs(xs),SCon{Chr{34},tail})

type BadPath<-s: String> is Type:
  Here{reason: Token.Reject<s>}
  Later{piece: G.ScalarPiece,rest: String,form: {s == Token.Write(piece,rest) : String},allowed: G.allowed(piece,rest),bad: BadPath<rest>}

type Decision<-s: String> is Type:
  Recognized{pieces: List<&2,G.ScalarPiece>,tail: String,form: {s == body(pieces,tail) : String},valid: G.valid(pieces,SCon{Chr{34},tail})}
  Rejected{path: BadPath<s>}

def glyph_spelling(g: Span.Glyph,+xs: List<&2,Span.Glyph>,+tail: String) ->
    {Token.write_glyph(g,Span.spelling(xs,tail)) == Span.spelling(g <> xs,tail) : String}:
  match g:
    case Span.Glyph{c,w,v}: {==}

def prepend(+p: G.ScalarPiece,+xs: List<&2,G.ScalarPiece>,+tail: String) ->
    {Token.Write(p,body(xs,tail)) == body(p <> xs,tail) : String}:
  +s = body(xs,tail)
  Equal.trans(String,Token.Write(p,s),Token.write(p,s),body(p <> xs,tail),Token.write_exact(p,s),
    glyph_spelling(G.glyph(p),G.glyphs(xs),SCon{Chr{34},tail}))

def extend(+s: String,+p: G.ScalarPiece,+rest: String,form: {s == Token.Write(p,rest) : String},allowed: G.allowed(p,rest),
    child: Decision<rest>) -> Decision<s>:
  match child:
    case Rejected{path}: Rejected{Later{p,rest,form,allowed,path}}
    case Recognized{+xs,+tail,+same,valid}:
      +before = Token.Write(p,rest)
      +after = Token.Write(p,body(xs,tail))
      +all = body(p <> xs,tail)
      +eq = Equal.trans(String,s,before,all,form,Equal.trans(String,before,after,all,
        Equal.cong(String,String,t => Token.Write(p,t),rest,body(xs,tail),same),prepend(p,xs,tail)))
      Recognized{p <> xs,tail,eq,((%same : G.allowed(p,_); allowed),valid)}

def glyph_progress(g: Span.Glyph,+s: String) -> N.lt(String.length(s),String.length(Token.write_glyph(g,s))):
  match g:
    case Span.Glyph{c,+w,v}:
      +x = String.length(s)
      +y = String.length(w)
      +z = String.length(w ++ s)
      +le : N.le(x,z) = (%Equal.sym(Nat,z,Nat.add(y,x),Word.length_append(w,s)) : N.le(x,_); N.le_add_left(x,y))
      N.lt_of_le_of_lt(x,z,1n+z,le,N.lt_succ_self(z))

def progress(+s: String,+p: G.ScalarPiece,+tail: String,form: {s == Token.Write(p,tail) : String}) -> N.lt(String.length(tail),String.length(s)):
  %Equal.sym(String,s,Token.Write(p,tail),form) : N.lt(String.length(tail),String.length(_))
  %Equal.sym(String,Token.Write(p,tail),Token.write(p,tail),Token.write_exact(p,tail)) : N.lt(String.length(tail),String.length(_))
  glyph_progress(G.glyph(p),tail)

def child_room(+f: Nat,+s: String,+t: String,step: N.lt(String.length(t),String.length(s)),room: N.lt(String.length(s),1n+f)) ->
    N.lt(String.length(t),f):
  +l = String.length(s)
  +r = String.length(t)
  N.lt_of_lt_of_le(r,l,f,step,N.succ_le_of_lt(l,1n+f,room))

def nearest(+f: Nat,+s: String,room: N.lt(String.length(s),1n+f),view: Token.Token<s>,
    recur: @+t: String -> N.lt(String.length(t),f) -> Decision<t>) -> Decision<s>:
  match view:
    case Token.TokenClose{tail,form}: Recognized{Nil{},tail,form,Unit{}}
    case Token.TokenReject{why}: Rejected{Here{why}}
    case Token.TokenGlyph{+p,+tail,+form,allowed}:
      extend(s,p,tail,form,allowed,recur(tail,child_room(f,s,tail,progress(s,p,tail,form),room)))

def read(f: Nat,+s: String,room: N.lt(String.length(s),f)) -> Decision<s>:
  match f:
    case 0n:
      +n = String.length(s)
      Empty.absurd(Decision<s>,N.lt_irrefl(0n)(N.lt_of_le_of_lt(0n,n,0n,N.zero_le(n),room)))
    case 1n+ +p:
      nearest(p,s,room,Token.split(s),+t => fit => read(p,t,fit))

def recognize(+s: String) -> Decision<s>:
  read(1n+String.length(s),s,N.lt_succ_self(String.length(s)))
