import Base
import ./text.bend as T
import ./patch-line-proof.bend as P
import ./patch-token-proof.bend as K
import ./patch-header-proof.bend as H
import ../lemmas/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def no_lf_append(a: String,+b: String,ha: P.NoLF(a),hb: P.NoLF(b)) -> P.NoLF(a ++ b):
  match a:
    case SNil{}: hb
    case SCon{c,t}:
      (first,rest) = ha
      (first,no_lf_append(t,b,rest,hb))

def digit_lf(+r: U32,h: N.lt(U32.to_nat(r),10n)) -> {P.is_lf(Chr{U32.add(48,r)}) == False{} : Bool}:
  +c = U32.add(48,r)
  +n = U32.to_nat(c)
  +lo = K.digit_lower(r,L.pow2(32n),{==},{==},h)
  K.eq_false(c,10,e => K.smaller(10,c,N.lt_of_lt_of_le(10n,48n,n,{==},lo),e),U32.is_eq(c,10),{==})

def no_lf_show_go(f: Nat,z: Bool,+n: U32,+s: String,e: {U32.is_zero(n) == z : Bool},h: P.NoLF(s)) -> P.NoLF(U32.show.go(f,n,s)):
  match f z:
    case 0n _: h
    case 1n+p True{}:
      %Equal.sym(Bool,U32.is_zero(n),True{},e) : P.NoLF(U32.show.fin(p,s,n,_))
      h
    case 1n+p False{}:
      +q = U32.div(n,10)
      +r = U32.mod(n,10)
      +next : String = SCon{Chr{U32.add(48,r)},s}
      %Equal.sym(Bool,U32.is_zero(n),False{},e) : P.NoLF(U32.show.fin(p,s,n,_))
      no_lf_show_go(p,U32.is_zero(q),q,next,{==},(digit_lf(r,K.remainder(n,L.u32_divmod_nat(n,10,{==}))),h))

def no_lf_show_if(z: Bool,+n: U32) -> P.NoLF(U32.show.if(n,z)):
  match z:
    case True{}: ({==},Unit{})
    case False{}: no_lf_show_go(10n,U32.is_zero(n),n,SNil{},{==},Unit{})

def no_lf_show(+n: U32) -> P.NoLF(U32.show(n)):
  no_lf_show_if(U32.is_zero(n),n)

def no_lf_range_if(empty: Bool,single: Bool,+o: U32,+c: U32) ->
  P.NoLF(Bool.pick(String,empty,U32.show(o) ++ ",0",
    Bool.pick(String,single,U32.show(U32.add(o,1)),U32.show(U32.add(o,1)) ++ "," ++ U32.show(c)))):
  match empty single:
    case True{} _: no_lf_append(U32.show(o),",0",no_lf_show(o),({==},({==},Unit{})))
    case False{} True{}: no_lf_show(U32.add(o,1))
    case False{} False{}:
      no_lf_append(U32.show(U32.add(o,1)),"," ++ U32.show(c),no_lf_show(U32.add(o,1)),({==},no_lf_show(c)))

def no_lf_range.pick(empty: Bool,+o: U32,+c: U32) -> P.NoLF(T.range.pick(empty,o,c)):
  match empty:
    case True{}: no_lf_range_if(True{},False{},o,c)
    case False{}: no_lf_range_if(False{},U32.is_eq(c,1),o,c)

def no_lf_range(+o: U32,+c: U32) -> P.NoLF(T.range(o,c)):
  no_lf_range.pick(U32.is_eq(c,0),o,c)

def header_line(+o: U32,+n: U32,+c: U32,+d: U32) -> String:
  "@@ -" ++ T.range(o,c) ++ " +" ++ T.range(n,d) ++ " @@"

def header_line_no_lf(+o: U32,+n: U32,+c: U32,+d: U32) -> P.NoLF(header_line(o,n,c,d)):
  +old = T.range(o,c)
  +new = T.range(n,d)
  new_tail : P.NoLF(new ++ " @@") = no_lf_append(new," @@",no_lf_range(n,d),({==},({==},({==},Unit{}))))
  tail : P.NoLF(old ++ " +" ++ new ++ " @@") = no_lf_append(old," +" ++ new ++ " @@",no_lf_range(o,c),({==},({==},new_tail)))
  ({==},({==},({==},({==},tail))))

def line_append(+a: String,+b: String,+tail: String) ->
  {("@@ -" ++ a ++ " +" ++ b ++ " @@") ++ tail == "@@ -" ++ a ++ " +" ++ b ++ " @@" ++ tail : String}:
  +p = " +" ++ b ++ " @@"
  %Equal.sym(String,(a ++ p) ++ tail,a ++ (p ++ tail),H.append_assoc(a,p,tail)) :
    {"@@ -" ++ _ == "@@ -" ++ a ++ " +" ++ b ++ " @@" ++ tail : String}
  Equal.cong(String,String,x => "@@ -" ++ a ++ " +" ++ x,(b ++ " @@") ++ tail,b ++ " @@" ++ tail,H.append_assoc(b," @@",tail))

def hunk_line(+o: U32,+n: U32,+c: U32,+d: U32,+body: List<&2,String>,+suffix: String) ->
  {P.physical(T.hunk.show(T.Hunk{o,n,c,d,body}) ++ suffix) ==
    Some{P.Physical{header_line(o,n,c,d),String.concat(List.reverse(&2,String,body)) ++ suffix}} : Maybe<&2,P.Physical>}:
  +header = header_line(o,n,c,d)
  +lines = String.concat(List.reverse(&2,String,body))
  %line_append(T.range(o,c),T.range(n,d),"\n" ++ lines) :
    {P.physical(_ ++ suffix) == Some{P.Physical{header,lines ++ suffix}} : Maybe<&2,P.Physical>}
  %Equal.sym(String,(header ++ "\n" ++ lines) ++ suffix,header ++ "\n" ++ (lines ++ suffix),H.append_assoc(header,"\n" ++ lines,suffix)) :
    {P.physical(_) == Some{P.Physical{header,lines ++ suffix}} : Maybe<&2,P.Physical>}
  P.split(header,lines ++ suffix,header_line_no_lf(o,n,c,d))

type OpenHunk is Data:
  OpenHunk{old: H.OldRange,rest: String}

def open_fields(r: Maybe<&2,H.OldRange>,s: String) -> Maybe<&2,OpenHunk>:
  match r:
    case None{}: None{}
    case Some{old}: Some{OpenHunk{old,s}}

def open_line(p: Maybe<&2,P.Physical>) -> Maybe<&2,OpenHunk>:
  match p:
    case None{}: None{}
    case Some{P.Physical{line,s}}: open_fields(H.header(line),s)

def open_hunk(s: String) -> Maybe<&2,OpenHunk>:
  open_line(P.physical(s))

def hunk_opened(+o: U32,+n: U32,+c: U32,+d: U32,+body: List<&2,String>,+suffix: String) ->
  {open_hunk(T.hunk.show(T.Hunk{o,n,c,d,body}) ++ suffix) ==
    Some{OpenHunk{H.OldRange{H.written_origin(U32.is_eq(c,0),o),c},String.concat(List.reverse(&2,String,body)) ++ suffix}} : Maybe<&2,OpenHunk>}:
  +s = String.concat(List.reverse(&2,String,body)) ++ suffix
  +line = header_line(o,n,c,d)
  %Equal.sym(Maybe<&2,P.Physical>,P.physical(T.hunk.show(T.Hunk{o,n,c,d,body}) ++ suffix),Some{P.Physical{line,s}},
    hunk_line(o,n,c,d,body,suffix)) :
    {open_line(_) == Some{OpenHunk{H.OldRange{H.written_origin(U32.is_eq(c,0),o),c},s}} : Maybe<&2,OpenHunk>}
  Equal.cong(Maybe<&2,H.OldRange>,Maybe<&2,OpenHunk>,x => open_fields(x,s),H.header(line),
    Some{H.OldRange{H.written_origin(U32.is_eq(c,0),o),c}},H.header_written(o,c,"+" ++ T.range(n,d) ++ " @@"))

def new_file(p: Maybe<&2,P.Physical>) -> Maybe<&2,String>:
  match p:
    case Some{P.Physical{SCon{Chr{43},SCon{Chr{43},SCon{Chr{43},SCon{Chr{32},_}}}},rest}}: Some{rest}
    case _: None{}

def old_file(p: Maybe<&2,P.Physical>) -> Maybe<&2,String>:
  match p:
    case Some{P.Physical{SCon{Chr{45},SCon{Chr{45},SCon{Chr{45},SCon{Chr{32},_}}}},rest}}: new_file(P.physical(rest))
    case _: None{}

def files(s: String) -> Maybe<&2,String>:
  old_file(P.physical(s))

def files_written(+a: String,+b: String,+s: String,ha: P.NoLF(a),hb: P.NoLF(b)) ->
  {files("--- " ++ a ++ "\n+++ " ++ b ++ "\n" ++ s) == Some{s} : Maybe<&2,String>}:
  +line = "--- " ++ a
  +tail = "+++ " ++ b
  +rest = tail ++ "\n" ++ s
  %Equal.sym(Maybe<&2,P.Physical>,P.physical(line ++ "\n" ++ rest),Some{P.Physical{line,rest}},
    P.split(line,rest,({==},({==},({==},({==},ha)))))) : {old_file(_) == Some{s} : Maybe<&2,String>}
  Equal.cong(Maybe<&2,P.Physical>,Maybe<&2,String>,new_file,P.physical(rest),Some{P.Physical{tail,s}},
    P.split(tail,s,({==},({==},({==},({==},hb))))))
