import Base
import ./encode-domain.bend as M
import ./delimiter-proof.bend as D
import ./trace-buffer-proof.bend as B
import ./blob-prefix-proof.bend as Blob
import ./decode-wire-line-proof.bend as Line
import ./rebase-search-proof.bend as Rebase
import ../bytes/find-proof.bend as Block
import ../bytes/search-proof.bend as Search
import ../bytes/search-prefix-proof.bend as Range
import ../bytes/search-hit-proof.bend as Hit
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolProof

def eq_and_true(x: Bool) -> {Bool.and(x,True{}) == x : Bool}:
  match x:
    case True{}: {==}
    case False{}: {==}

def first_miss(z: Bool,+c: U32,+s: String,flag: {U32.is_eq(c,13) == z : Bool},
    none: {Search.first(String.length(s),z,"\r",SCon{Chr{c},s},0n) == None{} : Maybe<&2,Nat>}) -> {U32.is_eq(c,13) == False{} : Bool}:
  match z:
    case False{}: flag
    case True{}:
      Empty.absurd({U32.is_eq(c,13) == False{} : Bool},Range.some_not_none(0n,
        Equal.trans(Maybe<&2,Nat>,Some{0n},Search.first(String.length(s),True{},"\r",SCon{Chr{c},s},0n),None{},
          Equal.sym(Maybe<&2,Nat>,Search.first(String.length(s),True{},"\r",SCon{Chr{c},s},0n),Some{0n},Hit.first_true(String.length(s),"\r",SCon{Chr{c},s},0n)),none)))

def shift_missing(r: Maybe<&2,Nat>,none: {Rebase.shift(1n,r) == None{} : Maybe<&2,Nat>}) -> {r == None{} : Maybe<&2,Nat>}:
  match r:
    case None{}: {==}
    case Some{n}: Empty.absurd({Some{n} == None{} : Maybe<&2,Nat>},Range.some_not_none(1n+n,none))

def rest_seek(s: String,+c: U32,none: {Search.first(String.length(s),False{},"\r",SCon{Chr{c},s},0n) == None{} : Maybe<&2,Nat>}) ->
    {Search.seek(s,"\r",0n) == None{} : Maybe<&2,Nat>}:
  match s:
    case SNil{}: {==}
    case SCon{+ch,+t}:
      +n = String.length(t)
      +z = Search.window("\r",s,0n)
      +q = Search.first(n,z,"\r",s,0n)
      +hit = Search.window("\r",SCon{Chr{c},s},1n)
      +start : {Search.seek(s,"\r",0n) == q : Maybe<&2,Nat>} = (
        %N.sub_zero(n) : {Search.seek(s,"\r",0n) == Search.first(_,z,"\r",s,0n) : Maybe<&2,Nat>}
        Range.seek_zero(s,"\r",N.succ_le_succ(0n,n,N.zero_le(n))))
      +skip : {Search.first(n,hit,"\r",SCon{Chr{c},s},1n) == Rebase.shift(1n,q) : Maybe<&2,Nat>} = (
        %Equal.sym(Bool,hit,z,Rebase.window("\r",Chr{c},s,0n)) : {Search.first(n,_,"\r",SCon{Chr{c},s},1n) == Rebase.shift(1n,q) : Maybe<&2,Nat>}
        Rebase.first(n,z,"\r",Chr{c},s,0n))
      Equal.trans(Maybe<&2,Nat>,Search.seek(s,"\r",0n),q,None{},start,
        shift_missing(q,(%skip : {_ == None{} : Maybe<&2,Nat>}; none)))

def clean(s: String,none: {Search.seek(s,"\r",0n) == None{} : Maybe<&2,Nat>}) -> Line.NoCR(s):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c},+tail}:
      +n = String.length(tail)
      +z = U32.is_eq(c,13)
      +w = Search.window("\r",s,0n)
      +start : {Search.seek(s,"\r",0n) == Search.first(n,w,"\r",s,0n) : Maybe<&2,Nat>} = (
        %N.sub_zero(n) : {Search.seek(s,"\r",0n) == Search.first(_,w,"\r",s,0n) : Maybe<&2,Nat>}
        Range.seek_zero(s,"\r",N.succ_le_succ(0n,n,N.zero_le(n))))
      +first : {Search.first(n,z,"\r",s,0n) == None{} : Maybe<&2,Nat>} = (
        %eq_and_true(z) : {Search.first(n,_,"\r",s,0n) == None{} : Maybe<&2,Nat>}
        %start : {_ == None{} : Maybe<&2,Nat>}
        none)
      +miss = first_miss(z,c,tail,{==},first)
      (miss,clean(tail,rest_seek(tail,c,(%miss : {Search.first(n,_,"\r",s,0n) == None{} : Maybe<&2,Nat>}; first))))

def no_cr(r: Bytes.Bytes & Maybe<&2,U32>,ok: {M.no_eol.after(r) == True{} : Bool}) -> {Search.result(r) == None{} : Maybe<&2,Nat>}:
  match r:
    case Tuple{b,None{}}: {==}
    case Tuple{b,Some{n}}: Empty.absurd({Some{U32.to_nat(n)} == None{} : Maybe<&2,Nat>},BoolProof.false_ne_true()(ok))

def field(+n: U32,+a: Tree.Tree<U32>,+limit: Nat,valid: B.Valid<n,a,limit>,+cap: Line.Capacity<limit>,width: N.lt(1n,limit),
    ok: {M.no_eol(D.Buf(n,a)) == True{} : Bool}) -> Line.NoCR(B.Text(n,a)):
  B.Valid{canon,size} = valid
  +s = B.Text(n,a)
  +raw : {Search.result(Bytes.find(D.Buf(n,a),"\r")) == Search.seek(s,"\r",0n) : Maybe<&2,Nat>} =
    (%Block.from_zero(n,a,"\r") : {Search.result(_) == Search.seek(s,"\r",0n) : Maybe<&2,Nat>};
      Search.seek_linked_tree(n,a,"\r",0,Blob.shape(n,a,canon),limit,size,Line.capacity(limit,cap),width))
  clean(s,(%raw : {_ == None{} : Maybe<&2,Nat>}; no_cr(Bytes.find(D.Buf(n,a),"\r"),ok)))
