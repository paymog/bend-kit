import Base
import bend-kit-json@0.7.3.3/json.bend as Ref
import ./json-string-spans-proof.bend as Spans
import ./json-valid.bend as Text
import ./json-packed-point-proof.bend as Point
import ../regex/utf8-proof.bend as Decode
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/utf8-arithmetic-proof.bend as A
import ../bits/field-proof.bend as Field
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def g2(+c: U32) -> Spans.Glyph:
  Spans.Glyph{Decode.two.lead(c),SCon{Chr{Utf8.digit(c,0n)},SNil{}},c}

def g3(+c: U32) -> Spans.Glyph:
  Spans.Glyph{Decode.three.lead(c),SCon{Chr{Utf8.digit(c,6n)},SCon{Chr{Utf8.digit(c,0n)},SNil{}}},c}

def g4(+c: U32) -> Spans.Glyph:
  Spans.Glyph{Decode.four.lead(c),SCon{Chr{Utf8.digit(c,12n)},SCon{Chr{Utf8.digit(c,6n)},SCon{Chr{Utf8.digit(c,0n)},SNil{}}}},c}

def glyph3(small: Bool,+c: U32) -> Spans.Glyph:
  match small:
    case True{}: g3(c)
    case False{}: g4(c)

def glyph2(small: Bool,+c: U32) -> Spans.Glyph:
  match small:
    case True{}: g2(c)
    case False{}: glyph3(U32.is_lt(c,65536),c)

def glyph(+c: U32) -> Spans.Glyph:
  glyph2(U32.is_lt(c,2048),c)

def input(g: Spans.Glyph,tail: List<&2,U32>) -> List<&2,U32>:
  Spans.Glyph{c,w,v} = g
  c <> List.append(&2,U32,Text.codes(w),tail)

def hit(g: Spans.Glyph,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>) -> Type:
  Spans.Glyph{+c,w,v} = g
  {Ref.esc.b(False{},(Tree.reify(U32,t),c),n,i,acc,key,stack) ==
    (Tree.reify(U32,t),Ref.BEsc{U32.add(i,U32.from_nat(1n+Scan.len(Text.codes(w)))),Ref.w.cp(v,acc),key,stack}) : Array<U32> & Ref.Sb}

def stop(g: Spans.Glyph) -> Type:
  Spans.Glyph{c,w,v} = g
  {Ref.plain(c) == False{} : Bool}

def high_stop(+c: U32,h: {U32.is_le(128,c) == True{} : Bool}) -> {Ref.plain(c) == False{} : Bool}:
  +lo = U32.is_le(32,c)
  %Equal.sym(Bool,U32.is_lt(c,128),False{},A.not.lt(c,128,h)) : {lo && _ && U32.is_ne(c,34) && U32.is_ne(c,92) == False{} : Bool}
  %Equal.sym(Bool,Bool.and(lo,False{}),False{},Field.and_false(lo)) : {_ && U32.is_ne(c,34) && U32.is_ne(c,92) == False{} : Bool}
  {==}

def lead_stop(+tag: U32,+q: U32,+max: U32,h: {U32.is_le(q,max) == True{} : Bool},fit: N.le(Nat.add(U32.to_nat(tag),U32.to_nat(max)),L.pow2(8n)),
    tag_hi: {U32.is_le(128,tag) == True{} : Bool}) -> {Ref.plain(U32.add(tag,q)) == False{} : Bool}:
  high_stop(U32.add(tag,q),A.le.trans(128,tag,U32.add(tag,q),tag_hi,
    A.le.tag(tag,q,0,tag,A.u32.le(0,q,N.zero_le(U32.to_nat(q))),
      Equal.sym(Nat,Nat.add(U32.to_nat(tag),0n),U32.to_nat(tag),N.add_zero(U32.to_nat(tag))),A.tag.nat(tag,q,max,h,fit))))

def step3(small: Bool,+c: U32,+r: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    cur: Scan.Cur(input(glyph3(small,c),r),t,n,i),lower: {U32.is_le(2048,c) == True{} : Bool},
    range: {U32.is_lt(c,65536) == small : Bool},scalar: Utf8.scalar(c)) ->
    stop(glyph3(small,c)) & hit(glyph3(small,c),t,n,i,acc,key,stack):
  match small:
    case True{}:
      (cap,valid) = scalar
      +upper = A.lt.prev(c,65536,65535,{==},{==},range)
      (lead_stop(224,U32.shrn(c,12n),15,A.shift12.le(c,65535,upper),{==},{==}),Point.three(c,r,t,n,i,acc,key,stack,cur,lower,upper,valid))
    case False{}:
      (+upper,valid) = scalar
      (lead_stop(240,U32.shrn(c,18n),4,A.shift18.le(c,1114111,upper),{==},{==}),Point.four(c,r,t,n,i,acc,key,stack,cur,A.not.lt.le(c,65536,range),upper))

def step2(small: Bool,+c: U32,+r: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    cur: Scan.Cur(input(glyph2(small,c),r),t,n,i),lower: {U32.is_lt(c,128) == False{} : Bool},
    range: {U32.is_lt(c,2048) == small : Bool},scalar: Utf8.scalar(c)) ->
    stop(glyph2(small,c)) & hit(glyph2(small,c),t,n,i,acc,key,stack):
  match small:
    case True{}:
      +upper = A.lt.prev(c,2048,2047,{==},{==},range)
      (lead_stop(192,U32.shrn(c,6n),31,A.shift6.le(c,2047,upper),{==},{==}),Point.two(c,r,t,n,i,acc,key,stack,cur,A.not.lt.le(c,128,lower),upper))
    case False{}:
      step3(U32.is_lt(c,65536),c,r,t,n,i,acc,key,stack,cur,A.not.lt.le(c,2048,range),{==},scalar)

def step(+c: U32,+r: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,
    cur: Scan.Cur(input(glyph(c),r),t,n,i),lower: {U32.is_lt(c,128) == False{} : Bool},scalar: Utf8.scalar(c)) ->
    stop(glyph(c)) & hit(glyph(c),t,n,i,acc,key,stack):
  step2(U32.is_lt(c,2048),c,r,t,n,i,acc,key,stack,cur,lower,{==},scalar)

def source(g: Spans.Glyph) -> String:
  Spans.Glyph{c,w,v} = g
  SCon{Chr{c},w}

def spelling3(small: Bool,+c: U32) -> {source(glyph3(small,c)) == Utf8.point.three(small,c,SNil{}) : String}:
  match small:
    case True{}: {==}
    case False{}: {==}

def spelling2(small: Bool,+c: U32) -> {source(glyph2(small,c)) == Utf8.point.two(small,c,SNil{}) : String}:
  match small:
    case True{}: {==}
    case False{}: spelling3(U32.is_lt(c,65536),c)

def spelling(+c: U32,ascii: {U32.is_lt(c,128) == False{} : Bool}) ->
    {source(glyph(c)) == Utf8.encode(SCon{Chr{c},SNil{}}) : String}:
  %Equal.sym(Bool,U32.is_lt(c,128),False{},ascii) : {source(glyph(c)) == Utf8.point(_,c,SNil{}) : String}
  spelling2(U32.is_lt(c,2048),c)

def writer(g: Spans.Glyph,acc: Ref.W) -> Ref.W:
  Spans.Glyph{c,w,v} = g
  Ref.w.cp(v,acc)

def writer3(small: Bool,+c: U32,-acc: Ref.W) -> {writer(glyph3(small,c),acc) == Ref.w.cp(c,acc) : Ref.W}:
  match small:
    case True{}: {==}
    case False{}: {==}

def writer2(small: Bool,+c: U32,-acc: Ref.W) -> {writer(glyph2(small,c),acc) == Ref.w.cp(c,acc) : Ref.W}:
  match small:
    case True{}: {==}
    case False{}: writer3(U32.is_lt(c,65536),c,acc)
