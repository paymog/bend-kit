import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-string-run-proof.bend as Run
import ./json-simple-escape-proof.bend as Short
import ./json-unicode-unit-proof.bend as U
import ./json-unicode-span-proof.bend as Unicode
import ./json-string-spans-proof.bend as Spans
import ./json-string-span-bounds-proof.bend as Bounds
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type ScalarPiece is Data:
  Direct{code: U32}
  ShortForm{letter: U32}
  HexScalar{unit: U.Quad}
  LoneLow{unit: U.Quad}
  LoneHigh{unit: U.Quad}
  SurrogatePair{high: U.Quad,low: U.Quad}

def glyph(p: ScalarPiece) -> Spans.Glyph:
  match p:
    case Direct{+c}: Spans.Glyph{c,SNil{},c}
    case ShortForm{+e}: Spans.Glyph{92,SCon{Chr{e},SNil{}},J.esc.simple(e)}
    case HexScalar{+q}: Spans.Glyph{92,SCon{Chr{117},U.text(q)},U.value(q)}
    case LoneLow{+q}: Spans.Glyph{92,SCon{Chr{117},U.text(q)},65533}
    case LoneHigh{+q}: Spans.Glyph{92,SCon{Chr{117},U.text(q)},65533}
    case SurrogatePair{+q,+r}: Spans.Glyph{92,Unicode.pair_tail(q,r),J.join((U.value(q),U.value(r)))}

def glyphs(ps: List<&2,ScalarPiece>) -> List<&2,Spans.Glyph>:
  match ps:
    case Nil{}: Nil{}
    case Con{h,t}: Con{glyph(h),glyphs(t)}

type NotLow<-s: String> is Type:
  NonUnicode{miss: {String.starts_with(s,"\\u") == False{} : Bool}}
  NonLowUnit{unit: U.Quad,rest: String,form: {s == U.spell(unit,rest) : String},
    digits: U.digits(unit),not_low: {J.is_lo(U.value(unit)) == False{} : Bool}}

def allowed(p: ScalarPiece,+s: String) -> Type:
  match p:
    case Direct{c}: {J.is_plain(c) == True{} : Bool}
    case ShortForm{+e}: {U32.is_eq(e,117) == False{} : Bool} & {J.is_simple(e) == True{} : Bool}
    case HexScalar{+q}: U.digits(q) & {J.is_hi(U.value(q)) == False{} : Bool} & {J.is_lo(U.value(q)) == False{} : Bool}
    case LoneLow{+q}: U.digits(q) & {J.is_hi(U.value(q)) == False{} : Bool} & {J.is_lo(U.value(q)) == True{} : Bool}
    case LoneHigh{+q}: U.digits(q) & {J.is_hi(U.value(q)) == True{} : Bool} & NotLow<s>
    case SurrogatePair{+q,+r}: U.digits(q) & U.digits(r) & {J.is_hi(U.value(q)) == True{} : Bool} & {J.is_lo(U.value(r)) == True{} : Bool}

def valid(ps: List<&2,ScalarPiece>,+tail: String) -> Type:
  match ps:
    case Nil{}: Unit
    case Con{p,+t}: allowed(p,Spans.spelling(glyphs(t),tail)) & valid(t,tail)

def take_piece(g: Spans.Glyph,+tail: String,+o: U32,+n: Nat) -> Type:
  match g:
    case Spans.Glyph{+c,+w,v}:
      +d = Spans.skip(c,w,o,n)
      {J.str.char(P.Cur{SCon{Chr{c},w ++ tail},o,n}) == P.Ok{v,P.Cur{tail,P.off(d),P.fuel(d)}} : P.Res<U32>}

def extent(g: Spans.Glyph,+tail: String,+o: U32) -> Nat:
  match g:
    case Spans.Glyph{c,w,v}: Nat.add(1n+String.length(w ++ tail),U32.to_nat(o))

def unicode_room(+q: U.Quad,+s: String,+o: U32,+limit: Nat,
    bound: N.lt(Nat.add(2n+String.length(U.text(q) ++ s),U32.to_nat(o)),limit)) -> N.lt(Nat.add(U32.to_nat(o),Nat.add(2n,String.length(U.text(q)))),limit):
  +w = U.text(q)
  +p : Nat = 2n+String.length(w)
  +k = String.length(s)
  +x = U32.to_nat(o)
  +e : {2n+String.length(w ++ s) == Nat.add(p,k) : Nat} =
    Equal.cong(Nat,Nat,l => 2n+l,String.length(w ++ s),Nat.add(String.length(w),k),Packed.length_append(w,s))
  +whole : N.lt(Nat.add(Nat.add(p,k),x),limit) = (%e : N.lt(Nat.add(_,x),limit); bound)
  %N.add_comm(p,x) : N.lt(_,limit)
  N.lt_of_le_of_lt(Nat.add(p,x),Nat.add(Nat.add(p,k),x),limit,N.add_le_add_right(p,Nat.add(p,k),x,N.le_add_right(p,k)),whole)

def remaining(+o: U32,+j: U32,+tail: String,+limit: Nat,
    checked: {U32.is_lt(o,j) == True{} : Bool} & N.lt(Nat.add(String.length(tail),U32.to_nat(j)),limit)) ->
    N.lt(Nat.add(String.length(tail),U32.to_nat(j)),limit):
  (progress,room) = checked
  room

def move_extent(+s: String,+t: String,+o: U32,+limit: Nat,eq: {s == t : String},
    bound: N.lt(Nat.add(String.length(t),U32.to_nat(o)),limit)) ->
    N.lt(Nat.add(String.length(s),U32.to_nat(o)),limit):
  %Equal.sym(String,s,t,eq) : N.lt(Nat.add(String.length(_),U32.to_nat(o)),limit)
  bound

def pair_piece(+q: U.Quad,+r: U.Quad,+s: String,+o: U32,+n: Nat,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    good: allowed(SurrogatePair{q,r},s),+bound: N.lt(extent(glyph(SurrogatePair{q,r}),s,o),limit)) ->
    take_piece(glyph(SurrogatePair{q,r}),s,o,n):
  (qa,qb,high,low) = good
  +t = U.spell(r,s)
  +w : String = SCon{Chr{117},U.text(q)}
  +j = P.off(Spans.skip(92,w,o,n))
  +rewritten : N.lt(Nat.add(2n+String.length(U.text(q) ++ t),U32.to_nat(o)),limit) =
    move_extent(U.spell(q,t),SCon{Chr{92},Unicode.pair_tail(q,r) ++ s},o,limit,Unicode.pair_spelling(q,r,s),bound)
  +first_bound : N.lt(Nat.add(U32.to_nat(o),Nat.add(2n,String.length(U.text(q)))),limit) =
    unicode_room(q,t,o,limit,rewritten)
  +room = remaining(o,j,t,limit,Bounds.advance(92,w,t,o,n,limit,fit,rewritten))
  Unicode.pair_with(q,r,s,o,n,qa,qb,high,low,
    Unicode.prefix_room(q,o,limit,fit,first_bound),Unicode.prefix_room(r,j,limit,fit,unicode_room(r,s,j,limit,room)))

def next(g: Spans.Glyph,+o: U32,+n: Nat) -> P.Cur:
  match g:
    case Spans.Glyph{c,w,v}: Spans.skip(c,w,o,n)

def high_with(+q: U.Quad,+r: U.Quad,+s: String,+o: U32,+n: Nat,+limit: Nat,fit: N.le(limit,L.pow2(32n)),
    digits: U.digits(q),high: {J.is_hi(U.value(q)) == True{} : Bool},next_digits: U.digits(r),not_low: {J.is_lo(U.value(r)) == False{} : Bool},
    bound: N.lt(Nat.add(U32.to_nat(o),Nat.add(2n,String.length(U.text(q)))),limit),
    first: {U32.add(o,2) == U32.add(U32.add(o,1),1) : U32} &
      N.lt(Nat.add(U32.to_nat(U32.add(o,2)),String.length(U.text(q))),L.pow2(32n)),
    second: {U32.add(P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),2) ==
      U32.add(U32.add(P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),1),1) : U32} &
      N.lt(Nat.add(U32.to_nat(U32.add(P.off(Spans.skip(92,SCon{Chr{117},U.text(q)},o,n)),2)),String.length(U.text(r))),L.pow2(32n))) ->
    take_piece(glyph(LoneHigh{q}),U.spell(r,s),o,n):
  (off,first_room) = first
  (second_off,second_room) = second
  Unicode.high_before_non_low(q,r,s,o,n,limit,fit,bound,digits,high,next_digits,not_low,off,second_room)

def high_non_low(+q: U.Quad,+r: U.Quad,+s: String,+o: U32,+n: Nat,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    digits: U.digits(q),high: {J.is_hi(U.value(q)) == True{} : Bool},next_digits: U.digits(r),not_low: {J.is_lo(U.value(r)) == False{} : Bool},
    +bound: N.lt(extent(glyph(LoneHigh{q}),U.spell(r,s),o),limit)) ->
    take_piece(glyph(LoneHigh{q}),U.spell(r,s),o,n):
  +tail = U.spell(r,s)
  +w : String = SCon{Chr{117},U.text(q)}
  +j = P.off(Spans.skip(92,w,o,n))
  +first = unicode_room(q,tail,o,limit,bound)
  +rest = remaining(o,j,tail,limit,Bounds.advance(92,w,tail,o,n,limit,fit,bound))
  high_with(q,r,s,o,n,limit,fit,digits,high,next_digits,not_low,first,
    Unicode.prefix_room(q,o,limit,fit,first),Unicode.prefix_room(r,j,limit,fit,unicode_room(r,s,j,limit,rest)))

def high_lookahead(+q: U.Quad,+s: String,+o: U32,+n: Nat,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    digits: U.digits(q),high: {J.is_hi(U.value(q)) == True{} : Bool},look: NotLow<s>,
    bound: N.lt(extent(glyph(LoneHigh{q}),s,o),limit)) ->
    take_piece(glyph(LoneHigh{q}),s,o,n):
  match look:
    case NonUnicode{miss}: Unicode.high_before_non_unicode(q,s,o,n,limit,fit,unicode_room(q,s,o,limit,bound),digits,high,miss)
    case NonLowUnit{+r,+tail,+form,next_digits,not_low}:
      +w = U.spell(r,tail)
      +e = Equal.cong(String,String,x => U.spell(q,x),s,w,form)
      +room = move_extent(U.spell(q,w),U.spell(q,s),o,limit,Equal.sym(String,U.spell(q,s),U.spell(q,w),e),bound)
      %Equal.sym(String,s,w,form) : take_piece(glyph(LoneHigh{q}),_,o,n)
      high_non_low(q,r,tail,o,n,limit,fit,digits,high,next_digits,not_low,room)

def decide(p: ScalarPiece,+s: String,+o: U32,+n: Nat,+limit: Nat,fit: N.le(limit,L.pow2(32n)),
    good: allowed(p,s),bound: N.lt(extent(glyph(p),s,o),limit)) -> take_piece(glyph(p),s,o,n):
  match p:
    case Direct{+c}: Run.plain_char(c,s,o,n,good)
    case ShortForm{+e}:
      (not_u,known) = good
      Short.simple(e,s,o,n,not_u,known)
    case HexScalar{+q}:
      (digits,high,low) = good
      Unicode.ordinary(q,s,o,n,limit,fit,unicode_room(q,s,o,limit,bound),digits,high,low)
    case LoneLow{+q}:
      (digits,high,low) = good
      Unicode.low_lone(q,s,o,n,limit,fit,unicode_room(q,s,o,limit,bound),digits,high,low)
    case LoneHigh{+q}:
      (digits,high,look) = good
      high_lookahead(q,s,o,n,limit,fit,digits,high,look,bound)
    case SurrogatePair{+q,+r}: pair_piece(q,r,s,o,n,limit,fit,good,bound)

def consume(g: Spans.Glyph,+tail: String,+o: U32,+n: Nat,+limit: Nat,fit: N.le(limit,L.pow2(32n)),
    h: N.lt(extent(g,tail,o),limit)) ->
    {U32.is_lt(o,P.off(next(g,o,n))) == True{} : Bool} &
      N.lt(Nat.add(String.length(tail),U32.to_nat(P.off(next(g,o,n)))),limit):
  Spans.Glyph{+c,+w,v} = g
  Bounds.advance(c,w,tail,o,n,limit,fit,h)

def extent_eq(g: Spans.Glyph,+t: List<&2,Spans.Glyph>,+tail: String,+o: U32) ->
    {extent(g,Spans.spelling(t,tail),o) == Nat.add(String.length(Spans.spelling(Con{g,t},tail)),U32.to_nat(o)) : Nat}:
  match g:
    case Spans.Glyph{c,w,v}: {==}

def chain(+p: Spans.Glyph,+ps: List<&2,Spans.Glyph>,+tail: String,+o: U32,+n: Nat,+limit: Nat,
    one: take_piece(p,Spans.spelling(ps,tail),o,n),
    proof: {U32.is_lt(o,P.off(next(p,o,n))) == True{} : Bool} &
      N.lt(Nat.add(String.length(Spans.spelling(ps,tail)),U32.to_nat(P.off(next(p,o,n)))),limit),
    resume: N.lt(Nat.add(String.length(Spans.spelling(ps,tail)),U32.to_nat(P.off(next(p,o,n)))),limit) ->
      Spans.moves(ps,tail,P.off(next(p,o,n)),P.fuel(next(p,o,n)))) ->
    Spans.moves(Con{p,ps},tail,o,n):
  Spans.Glyph{+c,+w,+v} = p
  (inc,room) = proof
  (one,inc,resume(room))

def moves(ps: List<&2,ScalarPiece>,+tail: String,+o: U32,+n: Nat,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    good: valid(ps,tail),bound: N.lt(Nat.add(String.length(Spans.spelling(glyphs(ps),tail)),U32.to_nat(o)),limit)) ->
    Spans.moves(glyphs(ps),tail,o,n):
  match ps:
    case Nil{}: Unit{}
    case Con{+p,+t}:
      (h,more) = good
      +g = glyph(p)
      +ts = glyphs(t)
      +s = Spans.spelling(ts,tail)
      +d = next(g,o,n)
      +room : N.lt(extent(g,s,o),limit) = (%Equal.sym(Nat,extent(g,s,o),Nat.add(String.length(Spans.spelling(Con{g,ts},tail)),U32.to_nat(o)),
        extent_eq(g,ts,tail,o)) : N.lt(_,limit); bound)
      chain(g,ts,tail,o,n,limit,decide(p,s,o,n,limit,fit,h,room),consume(g,s,o,n,limit,fit,room),
        left => moves(t,tail,P.off(d),P.fuel(d),limit,fit,more,left))

def quoted(+ps: List<&2,ScalarPiece>,+tail: String,+limit: Nat,fit: N.le(limit,L.pow2(32n)),good: valid(ps,SCon{Chr{34},tail}),
    bound: N.lt(1n+String.length(Spans.spelling(glyphs(ps),SCon{Chr{34},tail})),limit)) ->
    {J.str(P.Cur{SCon{Chr{34},Spans.spelling(glyphs(ps),SCon{Chr{34},tail})},0,1n+String.length(Spans.spelling(glyphs(ps),SCon{Chr{34},tail}))}) ==
      P.Ok{J.chars(Spans.codes(glyphs(ps))),Spans.finish_at(glyphs(ps),tail,1,String.length(Spans.spelling(glyphs(ps),SCon{Chr{34},tail})))} : P.Res<String>}:
  +p = glyphs(ps)
  +r : String = SCon{Chr{34},tail}
  +n = String.length(Spans.spelling(p,r))
  +room : N.lt(Nat.add(n,1n),limit) = (
    %Equal.sym(Nat,Nat.add(n,1n),1n+Nat.add(n,0n),N.add_succ(n,0n)) : N.lt(_,limit)
    %Equal.sym(Nat,Nat.add(n,0n),n,N.add_zero(n)) : N.lt(1n+_,limit)
    bound)
  Spans.quoted(p,tail,0,moves(ps,r,1,n,limit,fit,good,room))
