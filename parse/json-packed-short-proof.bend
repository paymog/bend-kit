import Base
import ./json.bend as J
import bend-kit-json@0.7.3.3/json.bend as Ref
import ../json/scan-proof.bend as Scan
import ../json/number-scan-proof.bend as Config
import ../json/hub/string-scan-proof.bend as Packed
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Word

# Every short escape emits a single ASCII code point, not a UTF-8 multibyte sequence.
type Short is Data:
  Quote{}
  Slash{}
  ReverseSlash{}
  Backspace{}
  FormFeed{}
  LineFeed{}
  CarriageReturn{}
  Tab{}

def letter(s: Short) -> U32:
  match s:
    case Quote{}: 34
    case Slash{}: 47
    case ReverseSlash{}: 92
    case Backspace{}: 98
    case FormFeed{}: 102
    case LineFeed{}: 110
    case CarriageReturn{}: 114
    case Tab{}: 116

def value(xs: List<&2,Short>,+e: U32) -> U32:
  match xs:
    case Nil{}: 99
    case Con{+s,t}: Bool.pick(U32,U32.is_eq(e,letter(s)),J.esc.simple(letter(s)),value(t,e))

def case_pick(b: Bool,+e: U32,+s: Short,+tail: U32,eq: {U32.is_eq(e,letter(s)) == b : Bool},
    h: {Bool.not(U32.is_eq(Bool.pick(U32,b,J.esc.simple(letter(s)),tail),99)) == True{} : Bool},
    miss: {Bool.not(U32.is_eq(tail,99)) == True{} : Bool} -> Sigma<&2,&2,Short,w => {e == letter(w) : U32}>) ->
    Sigma<&2,&2,Short,w => {e == letter(w) : U32}>:
  match b:
    case True{}: (s,Word.u32_eq_true(e,letter(s),eq))
    case False{}: miss(h)

def witness(xs: List<&2,Short>,+e: U32,h: {Bool.not(U32.is_eq(value(xs,e),99)) == True{} : Bool}) ->
    Sigma<&2,&2,Short,s => {e == letter(s) : U32}>:
  match xs:
    case Nil{}: Empty.absurd(Sigma<&2,&2,Short,s => {e == letter(s) : U32}>,Config.false_true(h))
    case Con{+s,+t}:
      case_pick(U32.is_eq(e,letter(s)),e,s,value(t,e),{==},h,
        next => witness(t,e,next))

def classify(+e: U32,h: {J.is_simple(e) == True{} : Bool}) -> Sigma<&2,&2,Short,s => {e == letter(s) : U32}>:
  witness(Quote{} <> ReverseSlash{} <> Slash{} <> Backspace{} <> FormFeed{} <> LineFeed{} <> CarriageReturn{} <> Tab{} <> Nil{},e,h)

def one(s: Short,+t: Tree.Tree<U32>,+n: U32,+i: U32,-acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>) ->
    {Ref.esc.b.one(False{},n,i,acc,key,stack,(Tree.reify(U32,t),letter(s))) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,2),Ref.w.put(acc,J.esc.simple(letter(s))),key,stack}) : Array<U32> & Ref.Sb}:
  match s:
    case Quote{}: {==}
    case Slash{}: {==}
    case ReverseSlash{}: {==}
    case Backspace{}: {==}
    case FormFeed{}: {==}
    case LineFeed{}: {==}
    case CarriageReturn{}: {==}
    case Tab{}: {==}

def single(s: Short,-acc: Ref.W) -> {Ref.w.cp(J.esc.simple(letter(s)),acc) == Ref.w.put(acc,J.esc.simple(letter(s))) : Ref.W}:
  match s:
    case Quote{}: {==}
    case Slash{}: {==}
    case ReverseSlash{}: {==}
    case Backspace{}: {==}
    case FormFeed{}: {==}
    case LineFeed{}: {==}
    case CarriageReturn{}: {==}
    case Tab{}: {==}

def short(+s: Short,+rest: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,cur: Scan.Cur(92 <> letter(s) <> rest,t,n,i)) ->
    {Ref.esc.b(False{},(Tree.reify(U32,t),92),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,2),Ref.w.cp(J.esc.simple(letter(s)),acc),key,stack}) : Array<U32> & Ref.Sb}:
  +e = letter(s)
  %Equal.sym(Ref.W,Ref.w.cp(J.esc.simple(e),acc),Ref.w.put(acc,J.esc.simple(e)),single(s,acc)) :
    {Ref.esc.b(False{},(Tree.reify(U32,t),92),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,2),_,key,stack}) : Array<U32> & Ref.Sb}
  Packed.esc.short(Config.Loose{},e,J.esc.simple(e),rest,t,n,i,acc,key,stack,cur,one(s,t,n,i,acc,key,stack))

def at(+e: U32,+rest: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,cur: Scan.Cur(92 <> e <> rest,t,n,i),
    found: Sigma<&2,&2,Short,s => {e == letter(s) : U32}>) ->
    {Ref.esc.b(False{},(Tree.reify(U32,t),92),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,2),Ref.w.cp(J.esc.simple(e),acc),key,stack}) : Array<U32> & Ref.Sb}:
  (+s,+eq) = found
  +b = letter(s)
  %Equal.sym(U32,e,b,eq) :
    {Ref.esc.b(False{},(Tree.reify(U32,t),92),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,2),Ref.w.cp(J.esc.simple(_),acc),key,stack}) : Array<U32> & Ref.Sb}
  short(s,rest,t,n,i,acc,key,stack,(%eq : Scan.Cur(92 <> _ <> rest,t,n,i); cur))

def known(+e: U32,+rest: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    -acc: Ref.W,-key: Bool,-stack: List<&1,Ref.Open>,cur: Scan.Cur(92 <> e <> rest,t,n,i),
    yes: {J.is_simple(e) == True{} : Bool}) ->
    {Ref.esc.b(False{},(Tree.reify(U32,t),92),n,i,acc,key,stack) ==
      (Tree.reify(U32,t),Ref.BEsc{U32.add(i,2),Ref.w.cp(J.esc.simple(e),acc),key,stack}) : Array<U32> & Ref.Sb}:
  at(e,rest,t,n,i,acc,key,stack,cur,classify(e,yes))
