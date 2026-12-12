import Base
import ./json.bend as J
import ./json-unicode-unit-proof.bend as U
import ./json-string-grammar-proof.bend as G
import ./json-string-spans-proof.bend as Span

def Dup(-T: Type) -> Type:
  T & T

def copy(-T: Data,+x: T) -> Dup(T):
  (x,x)

def quads(+a: U32,+b: U32,+c: U32,+d: U32,+ha: {J.is_hex(a) == True{} : Bool},+hb: {J.is_hex(b) == True{} : Bool},
    +hc: {J.is_hex(c) == True{} : Bool},+hd: {J.is_hex(d) == True{} : Bool}) -> Dup(U.digits(U.Quad{a,b,c,d})):
  ((ha,hb,hc,hd),(ha,hb,hc,hd))

def quad(q: U.Quad,ds: U.digits(q)) -> Dup(U.digits(q)):
  U.Quad{+a,+b,+c,+d} = q
  (ha,hb,hc,hd) = ds
  quads(a,b,c,d,ha,hb,hc,hd)

def low_unit(+s: String,+q: U.Quad,+tail: String,+form: {s == U.spell(q,tail) : String},+no: {J.is_lo(U.value(q)) == False{} : Bool},
    both: Dup(U.digits(q))) -> Dup(G.NotLow<s>):
  (a,b) = both
  (G.NonLowUnit{q,tail,form,a,no},G.NonLowUnit{q,tail,form,b,no})

def not_low(+s: String,proof: G.NotLow<s>) -> Dup(G.NotLow<s>):
  match proof:
    case G.NonUnicode{+miss}: (G.NonUnicode{miss},G.NonUnicode{miss})
    case G.NonLowUnit{+q,+tail,form,ds,no}: low_unit(s,q,tail,form,no,quad(q,ds))

def short(+e: U32,+s: String,+plain: {U32.is_eq(e,117) == False{} : Bool},+good: {J.is_simple(e) == True{} : Bool}) -> Dup(G.allowed(G.ShortForm{e},s)):
  ((plain,good),(plain,good))

def simple(low: Bool,+q: U.Quad,+s: String,+hi: {J.is_hi(U.value(q)) == False{} : Bool},+lo: {J.is_lo(U.value(q)) == low : Bool},
    both: Dup(U.digits(q))) -> Dup(G.allowed(Bool.pick(G.ScalarPiece,low,G.LoneLow{q},G.HexScalar{q}),s)):
  match low:
    case False{}:
      (a,b) = both
      ((a,hi,lo),(b,hi,lo))
    case True{}:
      (a,b) = both
      ((a,hi,lo),(b,hi,lo))

def lone(+q: U.Quad,+s: String,+hi: {J.is_hi(U.value(q)) == True{} : Bool},digits: Dup(U.digits(q)),tail: Dup(G.NotLow<s>)) ->
    Dup(G.allowed(G.LoneHigh{q},s)):
  (a,b) = digits
  (l,r) = tail
  ((a,hi,l),(b,hi,r))

def pair(+q: U.Quad,+r: U.Quad,+s: String,+hi: {J.is_hi(U.value(q)) == True{} : Bool},+lo: {J.is_lo(U.value(r)) == True{} : Bool},
    da: Dup(U.digits(q)),db: Dup(U.digits(r))) -> Dup(G.allowed(G.SurrogatePair{q,r},s)):
  (a,b) = da
  (c,d) = db
  ((a,c,hi,lo),(b,d,hi,lo))

def piece(p: G.ScalarPiece,+s: String,proof: G.allowed(p,s)) -> Dup(G.allowed(p,s)):
  match p:
    case G.Direct{+c}: copy({J.is_plain(c) == True{} : Bool},proof)
    case G.ShortForm{+e}:
      (not_u,ok) = proof
      short(e,s,not_u,ok)
    case G.HexScalar{+q}:
      (ds,hi,lo) = proof
      simple(False{},q,s,hi,lo,quad(q,ds))
    case G.LoneLow{+q}:
      (ds,hi,lo) = proof
      simple(True{},q,s,hi,lo,quad(q,ds))
    case G.LoneHigh{+q}:
      (ds,hi,no) = proof
      lone(q,s,hi,quad(q,ds),not_low(s,no))
    case G.SurrogatePair{+q,+r}:
      (da,db,hi,lo) = proof
      pair(q,r,s,hi,lo,quad(q,da),quad(r,db))

def join(+p: G.ScalarPiece,+ps: List<&2,G.ScalarPiece>,+s: String,d: Dup(G.allowed(p,Span.spelling(G.glyphs(ps),s))),
    tails: Dup(G.valid(ps,s))) -> Dup(G.valid(p <> ps,s)):
  (a,b) = d
  (l,r) = tails
  ((a,l),(b,r))

def valid(ps: List<&2,G.ScalarPiece>,+s: String,proof: G.valid(ps,s)) -> Dup(G.valid(ps,s)):
  match ps:
    case Nil{}: (Unit{},Unit{})
    case Con{+p,+t}:
      (good,tail) = proof
      join(p,t,s,piece(p,Span.spelling(G.glyphs(t),s),good),valid(t,s,tail))
