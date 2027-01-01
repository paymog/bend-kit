import Base
import ./text.bend as T
import ./myers-clip-proof.bend as C
import ./myers-index-probe-proof.bend as I
import ./myers-segment-proof.bend as G
import ./myers-segment-word-proof.bend as Word
import ./myers-snake-proof.bend as S
import ./myers-probe-bridge.bend as B
import ./myers-probe-window-proof.bend as Window
import ./myers-lookup-table-proof.bend as Grid
import ./myers-row-diagonal-proof.bend as Diag
import ../collections/vec-list-model.bend as V
import ../collections/vec-array-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def segment_bound(+base: U32,+count: U32,+cap: Nat,+source: C.Chars(),+part: C.Chars(),+w: U32,
  view: Word.Slice<base,count,cap,source,part>,fit: {U32.is_lt(w,count) == True{} : Bool}) -> N.lt(U32.to_nat(w),I.width(part)):
  Word.Slice{_,_,_,_,len,_} = view
  %B.word_lt(w,count,U32.to_nat(w),I.width(part),{==},len) : {_ == True{} : Bool}
  fit

def modeled_read(+source: C.Chars(),+depth: Nat,+init: Char,+seed: Char,+word: U32,wd: N.lt(depth,32n),
  +fit: N.lt(U32.to_nat(word),I.width(source)),capacity: N.le(I.width(source),L.pow2(depth))) ->
  {Array.get(Char,V.build(Char,depth,init,source),word) == (V.build(Char,depth,init,source),G.get(seed,source,U32.to_nat(word))) : Array<Char> & Char}:
  %G.seed_independent(U32.to_nat(word),source,init,seed,fit) :
    {Array.get(Char,V.build(Char,depth,init,source),word) == (V.build(Char,depth,init,source),_) : Array<Char> & Char}
  A.get(Char,depth,init,source,word,wd,N.lt_of_lt_of_le(U32.to_nat(word),I.width(source),L.pow2(depth),fit,capacity))

def side(+rev: Bool,+base: U32,+count: U32,+cap: Nat,+depth: Nat,+source: C.Chars(),+part: C.Chars(),+init: Char,+seed: Char,+w: U32,
  +view: Word.Slice<base,count,cap,source,part>,pow: {cap == L.pow2(32n) : Nat},wd: N.lt(depth,32n),capacity: N.le(I.width(source),L.pow2(depth)),
  fit: {U32.is_lt(w,count) == True{} : Bool}) ->
  {Array.get(Char,V.build(Char,depth,init,source),Word.packed(rev,base,count,w)) ==
    (V.build(Char,depth,init,source),G.get(seed,source,U32.to_nat(Word.packed(rev,base,count,w)))) : Array<Char> & Char}:
  modeled_read(source,depth,init,seed,Word.packed(rev,base,count,w),wd,
    Word.data_index(rev,base,count,w,U32.to_nat(w),cap,source,part,view,{==},pow,segment_bound(base,count,cap,source,part,w,view,fit)),capacity)

def cell_fit(+j: Nat,+width: U32,+cap: Nat,pow: {cap == L.pow2(32n) : Nat},+small: N.lt(j,U32.to_nat(width)),room: N.le(U32.to_nat(width),cap)) ->
  {U32.is_lt(U32.from_nat(j),width) == True{} : Bool}:
  +e = B.word_lt(U32.from_nat(j),width,j,U32.to_nat(width),Diag.width(j,cap,pow,N.lt_of_lt_of_le(j,U32.to_nat(width),cap,small,room)),{==})
  %Equal.sym(Bool,U32.is_lt(U32.from_nat(j),width),Nat.is_lt(j,U32.to_nat(width)),e) : {_ == True{} : Bool}
  small

def row(n: Nat,+rev: Bool,+base: U32,+width: U32,+cap: Nat,+depth: Nat,+source: C.Chars(),+part: C.Chars(),+init: Char,+seed: Char,
  +view: Word.Slice<base,width,cap,source,part>,+pow: {cap == L.pow2(32n) : Nat},+wd: N.lt(depth,32n),+capacity: N.le(I.width(source),L.pow2(depth)),
  +fit: N.le(n,U32.to_nat(width)),+room: N.le(U32.to_nat(width),cap)) ->
  Grid.Entries((j => S.Read(C.Chars(),Char,V.build(Char,depth,init,source),(xs => w => Window.lookup(xs,seed,w)),source,Word.packed(rev,base,width,U32.from_nat(j)))),n):
  match n:
    case 0n: Unit{}
    case 1n+ +j:
      +lt = N.lt_of_lt_of_le(j,1n+j,U32.to_nat(width),N.lt_succ_self(j),fit)
      (row(j,rev,base,width,cap,depth,source,part,init,seed,view,pow,wd,capacity,N.le_of_lt(j,U32.to_nat(width),lt),room),
        side(rev,base,width,cap,depth,source,part,init,seed,U32.from_nat(j),view,pow,wd,capacity,cell_fit(j,width,cap,pow,lt,room)))

def lookup(+g: T.Geo,+rev: Bool,+left: C.Chars(),+right: C.Chars(),+il: Char,+ir: Char,+seed: Char,+da: Nat,+db: Nat,
  +a: C.Chars(),+b: C.Chars(),+cap: Nat,va: Word.Slice<T.geo.os(g),T.geo.n(g),cap,left,a>,vb: Word.Slice<T.geo.ns(g),T.geo.m(g),cap,right,b>,
  +pow: {cap == L.pow2(32n) : Nat},wa: N.lt(da,32n),wb: N.lt(db,32n),ca: N.le(I.width(left),L.pow2(da)),cb: N.le(I.width(right),L.pow2(db)),
  room_a: N.le(U32.to_nat(T.geo.n(g)),cap),room_b: N.le(U32.to_nat(T.geo.m(g)),cap)) ->
  S.Lookup(Window.Reads,Char,V.build(Char,da,il,left),V.build(Char,db,ir,right),Window.old_at,Window.new_at,Window.Reads{left,right,seed},rev,g):
  +n = T.geo.n(g)
  +m = T.geo.m(g)
  (row(U32.to_nat(n),rev,T.geo.os(g),n,cap,da,left,a,il,seed,va,pow,wa,ca,N.le_refl(U32.to_nat(n)),room_a),
    row(U32.to_nat(m),rev,T.geo.ns(g),m,cap,db,right,b,ir,seed,vb,pow,wb,cb,N.le_refl(U32.to_nat(m)),room_b))
