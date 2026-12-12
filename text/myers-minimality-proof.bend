import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-emission-proof.bend as E
import ./myers-index-probe-proof.bend as W
import ./myers-job-arrays-proof.bend as Arr
import ./myers-move-measure-proof.bend as M
import ./myers-point-progress-proof.bend as Progress
import ./myers-start-proof.bend as Start
import ./myers-start-geometry-proof.bend as Geometry
import ./myers-walk-cost-proof.bend as Walk
import ./myers-window-meeting-proof.bend as Meet
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type InputRoom<-a: C.Chars(),-b: C.Chars(),-cap: Nat> is Data:
  InputRoom{indices: N.lt(Meet.mass(Meet.mass(Geometry.size(a,b))),cap),
    old: Arr.ArrayRoom<Start.depth(Geometry.word(a)),W.width(a),cap>,
    new: Arr.ArrayRoom<Start.depth(Geometry.word(b)),W.width(b),cap>,
    frontier: Arr.ArrayRoom<Start.depth(Start.frontier(a,b)),Meet.mass(U32.to_nat(Geometry.off(a,b))),cap>}

def insert_only(+y: Char,+ys: C.Chars()) -> {I.price(T.diff(~Char,~Char.is_eq,Nil{},y <> ys)) == I.optimal(Nil{},y <> ys) : Nat}:
  +b : C.Chars() = y <> ys
  +n = W.width(b)
  +ms = List.replicate(T.Move,n,T.MIns{})
  Equal.trans(Nat,I.price(T.walk(Char,ms,Nil{},b)),M.count(M.price(),ms),n,
    Walk.walk(ms,Nil{},b,E.zero(M.old(),T.MIns{},n,{==}),E.one(M.new(),T.MIns{},n,{==})),E.one(M.price(),T.MIns{},n,{==}))

def delete_only(+x: Char,+xs: C.Chars()) -> {I.price(T.diff(~Char,~Char.is_eq,x <> xs,Nil{})) == I.optimal(x <> xs,Nil{}) : Nat}:
  +a : C.Chars() = x <> xs
  +n = W.width(a)
  +ms = List.replicate(T.Move,n,T.MDel{})
  Equal.trans(Nat,I.price(T.walk(Char,ms,a,Nil{})),M.count(M.price(),ms),n,
    Walk.walk(ms,a,Nil{},E.one(M.old(),T.MDel{},n,{==}),E.zero(M.new(),T.MDel{},n,{==})),E.one(M.price(),T.MDel{},n,{==}))

def optimal(a: C.Chars(),b: C.Chars(),+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},room: InputRoom<a,b,cap>) ->
  {I.price(T.diff(~Char,~Char.is_eq,a,b)) == I.optimal(a,b) : Nat}:
  match a b:
    case Nil{} Nil{}: {==}
    case Nil{} Con{+y,+ys}: insert_only(y,ys)
    case Con{+x,+xs} Nil{}: delete_only(x,xs)
    case Con{+x,+xs} Con{+y,+ys}:
      InputRoom{fit,ra,rb,rf} = room
      +a0 : C.Chars() = x <> xs
      +b0 : C.Chars() = y <> ys
      Start.allocated(a0,b0,x,y,cap,pow,ra,rb,rf,Progress.nonzero(Nat.add(W.width(xs),W.width(b0))),Geometry.setup(a0,b0,cap,pow,fit))

def minimum(+a: String,+b: String,+cap: Nat,pow: {cap == L.pow2(32n) : Nat},room: InputRoom<String.to_list(a),String.to_list(b),cap>,
  +es: List<&2,T.Edit<Char>>,aligned: I.Aligned(es),old: {T.before(Char,es) == String.to_list(a) : C.Chars()},new: {T.after(Char,es) == String.to_list(b) : C.Chars()}) ->
  N.le(I.price(T.diff_chars(a,b)),I.price(es)):
  +ls = String.to_list(a)
  +rs = String.to_list(b)
  %Equal.sym(Nat,I.price(T.diff_chars(a,b)),I.optimal(ls,rs),optimal(ls,rs,cap,pow,room)) : N.le(_,I.price(es))
  %old : N.le(I.optimal(_,rs),I.price(es))
  %new : N.le(I.optimal(T.before(Char,es),_),I.price(es))
  I.lower_bound(es,aligned)
