import Base
import ./json-byte-dispatch-proof.bend as Word
import ./json-packed-key-dispatch-proof.bend as Key
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref

type NonValue<-c: U32> is Data:
  NonValue{quote: {U32.is_eq(c,34) == False{} : Bool},
    array: {U32.is_eq(c,91) == False{} : Bool},
    no_false: {U32.is_eq(c,102) == False{} : Bool},
    no_null: {U32.is_eq(c,110) == False{} : Bool},
    no_true: {U32.is_eq(c,116) == False{} : Bool},
    object: {U32.is_eq(c,123) == False{} : Bool}}

def numeric(+c: U32,+t: Tree.Tree<U32>,+n: U32,+i: U32,-stack: List<&1,Ref.Open>) -> Type:
  {Ref.value.b((Tree.reify(U32,t),c),n,i,stack) == (Tree.reify(U32,t),Ref.BNum{i,i,0,stack}) : Array<U32> & Ref.Sb}

# A literal default arm does not retain refinements in the strict kernel.
def route_bits(w: Word(9n),+t: Tree.Tree<U32>,+n: U32,+i: U32,-stack: List<&1,Ref.Open>,
    nonspace: {Ref.is_ws(Word.packed(w)) == False{} : Bool},others: NonValue<Word.packed(w)>) -> numeric(Word.packed(w),t,n,i,stack):
  match w:
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},_}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible(numeric(32,t,n,i,stack),nonspace)
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},_}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},_}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}:
      NonValue{_,_,_,_,bad,_} = others
      Key.impossible(numeric(116,t,n,i,stack),bad)
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},_}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}:
      NonValue{bad,_,_,_,_,_} = others
      Key.impossible(numeric(34,t,n,i,stack),bad)
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible(numeric(10,t,n,i,stack),nonspace)
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},_}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}:
      NonValue{_,_,bad,_,_,_} = others
      Key.impossible(numeric(102,t,n,i,stack),bad)
    case WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},_}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},_}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}:
      NonValue{_,_,_,bad,_,_} = others
      Key.impossible(numeric(110,t,n,i,stack),bad)
    case WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{False{},_}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible(numeric(9,t,n,i,stack),nonspace)
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{False{},_}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible(numeric(13,t,n,i,stack),nonspace)
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{True{},WCon{True{},WCon{False{},WCon{False{},_}}}}: {==}
    case WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},_}}}}}: {==}
    case WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},_}}}}}}}: {==}
    case WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}:
      NonValue{_,bad,_,_,_,_} = others
      Key.impossible(numeric(91,t,n,i,stack),bad)
    case WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}}: {==}
    case WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},_}}}}}}}: {==}
    case WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}:
      NonValue{_,_,_,_,_,bad} = others
      Key.impossible(numeric(123,t,n,i,stack),bad)
    case WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},_}}}}}}}}: {==}
    case WCon{True{},WCon{True{},WCon{True{},_}}}: {==}

def route(+c: U32,+t: Tree.Tree<U32>,+n: U32,+i: U32,-stack: List<&1,Ref.Open>,
    nonspace: {Ref.is_ws(c) == False{} : Bool},others: NonValue<c>,shape: Word.ByteWord<c>) -> numeric(c,t,n,i,stack):
  Word.ByteWord{+w,+e} = shape
  %Equal.sym(U32,c,Word.packed(w),e) : numeric(_,t,n,i,stack)
  route_bits(w,t,n,i,stack,(%e : {Ref.is_ws(_) == False{} : Bool}; nonspace),(%e : NonValue<_>; others))
