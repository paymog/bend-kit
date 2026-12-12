import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-string-grammar-proof.bend as Grammar
import ./json-string-spans-proof.bend as Spans
import ./json-string-driver-proof.bend as Driver
import ./json-container-proof.bend as Cur
import ./json-hex-proof.bend as Hex
import ./json-unicode-span-proof.bend as Unicode
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def top(+xs: List<&2,Grammar.ScalarPiece>,+limit: Nat,+fit: N.le(limit,L.pow2(32n)),
    good: Grammar.valid(xs,"\""),+bound: N.lt(1n+String.length(Spans.spelling(Grammar.glyphs(xs),"\"")),limit)) ->
    {J.parse(SCon{Chr{34},Spans.spelling(Grammar.glyphs(xs),"\"")}) == Some{J.Str{J.chars(Spans.codes(Grammar.glyphs(xs)))}} : Maybe<&2,J.Val>}:
  +pieces = Grammar.glyphs(xs)
  +s = Spans.spelling(pieces,"\"")
  +n = String.length(s)
  +c = Cur.at(s,SNil{},1,n)
  +j = P.off(c)
  +k = P.fuel(c)
  +v = J.chars(Spans.codes(pieces))
  +ok : {J.str(P.Cur{SCon{Chr{34},s},0,1n+n}) == P.Ok{v,P.Cur{SNil{},j,k}} : P.Res<String>} = (
    %Unicode.cursor_suffix(s,SNil{},1,n) : {J.str(P.Cur{SCon{Chr{34},s},0,1n+n}) == P.Ok{v,_} : P.Res<String>}
    %Spans.finish_spelling(pieces,SNil{},1,n) : {J.str(P.Cur{SCon{Chr{34},s},0,1n+n}) == P.Ok{v,_} : P.Res<String>}
    Grammar.quoted(xs,SNil{},limit,fit,good,bound))
  +room : N.lt(Nat.add(n,1n),limit) = (
    %Equal.sym(Nat,Nat.add(n,1n),1n+Nat.add(n,0n),N.add_succ(n,0n)) : N.lt(_,limit)
    %Equal.sym(Nat,Nat.add(n,0n),n,N.add_zero(n)) : N.lt(1n+_,limit)
    bound)
  +actual = Hex.advance_nat(s,SNil{},1,n,limit,fit,room)
  +positive : {U32.is_lt(0,j) == True{} : Bool} = (
    %Equal.sym(Bool,U32.is_lt(0,j),Nat.is_lt(0n,U32.to_nat(j)),L.u32_is_lt_nat(0,j)) : {_ == True{} : Bool}
    %Equal.sym(Nat,U32.to_nat(j),Nat.add(n,1n),actual) : {Nat.is_lt(0n,_) == True{} : Bool}
    %Equal.sym(Nat,Nat.add(n,1n),1n+Nat.add(n,0n),N.add_succ(n,0n)) : {Nat.is_lt(0n,_) == True{} : Bool}
    N.lt_of_succ_le(0n,1n+Nat.add(n,0n),N.succ_le_succ(0n,Nat.add(n,0n),N.zero_le(Nat.add(n,0n)))))
  Driver.top(s,v,j,k,ok,positive)
