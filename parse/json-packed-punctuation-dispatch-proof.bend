import Base
import ./json-byte-dispatch-proof.bend as Word
import ./json-packed-key-dispatch-proof.bend as Key
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref

# Split only the bounded prefix needed to rule out literal switch arms.

def first_bits(w: Word(9n),+t: Tree.Tree<U32>,+i: U32,-frame: Ref.Open,-up: List<&1,Ref.Open>,
    nonspace: {Ref.is_ws(Word.packed(w)) == False{} : Bool},not_93: {U32.is_eq(Word.packed(w),93) == False{} : Bool},not_125: {U32.is_eq(Word.packed(w),125) == False{} : Bool}) ->
    {Ref.first.b((Tree.reify(U32,t),Word.packed(w)),i,frame,up) ==
      (Tree.reify(U32,t),Ref.first.b.open(frame,i,up)) : Array<U32> & Ref.Sb}:
  match w:
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},_}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible({Ref.first.b((Tree.reify(U32,t),32),i,frame,up) == (Tree.reify(U32,t),Ref.first.b.open(frame,i,up)) : Array<U32> & Ref.Sb},nonspace)
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},_}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},_}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible({Ref.first.b((Tree.reify(U32,t),10),i,frame,up) == (Tree.reify(U32,t),Ref.first.b.open(frame,i,up)) : Array<U32> & Ref.Sb},nonspace)
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},_}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{False{},_}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible({Ref.first.b((Tree.reify(U32,t),9),i,frame,up) == (Tree.reify(U32,t),Ref.first.b.open(frame,i,up)) : Array<U32> & Ref.Sb},nonspace)
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{False{},_}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible({Ref.first.b((Tree.reify(U32,t),13),i,frame,up) == (Tree.reify(U32,t),Ref.first.b.open(frame,i,up)) : Array<U32> & Ref.Sb},nonspace)
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},_}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible({Ref.first.b((Tree.reify(U32,t),93),i,frame,up) == (Tree.reify(U32,t),Ref.first.b.open(frame,i,up)) : Array<U32> & Ref.Sb},not_93)
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},_}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible({Ref.first.b((Tree.reify(U32,t),125),i,frame,up) == (Tree.reify(U32,t),Ref.first.b.open(frame,i,up)) : Array<U32> & Ref.Sb},not_125)
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},_}}}}}}}}: {==}
    case WCon{True{},WCon{True{},_}}: {==}

def first(+c: U32,+t: Tree.Tree<U32>,+i: U32,-frame: Ref.Open,-up: List<&1,Ref.Open>,
    nonspace: {Ref.is_ws(c) == False{} : Bool},not_93: {U32.is_eq(c,93) == False{} : Bool},not_125: {U32.is_eq(c,125) == False{} : Bool},shape: Word.ByteWord<c>) ->
    {Ref.first.b((Tree.reify(U32,t),c),i,frame,up) ==
      (Tree.reify(U32,t),Ref.first.b.open(frame,i,up)) : Array<U32> & Ref.Sb}:
  Word.ByteWord{+w,+e} = shape
  %Equal.sym(U32,c,Word.packed(w),e) : {Ref.first.b((Tree.reify(U32,t),_),i,frame,up) ==
      (Tree.reify(U32,t),Ref.first.b.open(frame,i,up)) : Array<U32> & Ref.Sb}
  first_bits(w,t,i,frame,up,(%e : {Ref.is_ws(_) == False{} : Bool}; nonspace),(%e : {U32.is_eq(_,93) == False{} : Bool}; not_93),(%e : {U32.is_eq(_,125) == False{} : Bool}; not_125))

def sep_bits(w: Word(9n),+t: Tree.Tree<U32>,+i: U32,-frame: Ref.Open,-up: List<&1,Ref.Open>,
    nonspace: {Ref.is_ws(Word.packed(w)) == False{} : Bool},not_44: {U32.is_eq(Word.packed(w),44) == False{} : Bool}) ->
    {Ref.sep.b((Tree.reify(U32,t),Word.packed(w)),i,frame,up) ==
      (Tree.reify(U32,t),Ref.sep.b.close(frame,Word.packed(w),U32.add(i,1),up)) : Array<U32> & Ref.Sb}:
  match w:
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},_}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible({Ref.sep.b((Tree.reify(U32,t),32),i,frame,up) == (Tree.reify(U32,t),Ref.sep.b.close(frame,32,U32.add(i,1),up)) : Array<U32> & Ref.Sb},nonspace)
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},_}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},_}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible({Ref.sep.b((Tree.reify(U32,t),44),i,frame,up) == (Tree.reify(U32,t),Ref.sep.b.close(frame,44,U32.add(i,1),up)) : Array<U32> & Ref.Sb},not_44)
    case WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},_}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible({Ref.sep.b((Tree.reify(U32,t),10),i,frame,up) == (Tree.reify(U32,t),Ref.sep.b.close(frame,10,U32.add(i,1),up)) : Array<U32> & Ref.Sb},nonspace)
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},_}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{False{},_}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible({Ref.sep.b((Tree.reify(U32,t),9),i,frame,up) == (Tree.reify(U32,t),Ref.sep.b.close(frame,9,U32.add(i,1),up)) : Array<U32> & Ref.Sb},nonspace)
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{False{},_}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: Key.impossible({Ref.sep.b((Tree.reify(U32,t),13),i,frame,up) == (Tree.reify(U32,t),Ref.sep.b.close(frame,13,U32.add(i,1),up)) : Array<U32> & Ref.Sb},nonspace)
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{True{},WCon{True{},_}}: {==}

def sep(+c: U32,+t: Tree.Tree<U32>,+i: U32,-frame: Ref.Open,-up: List<&1,Ref.Open>,
    nonspace: {Ref.is_ws(c) == False{} : Bool},not_44: {U32.is_eq(c,44) == False{} : Bool},shape: Word.ByteWord<c>) ->
    {Ref.sep.b((Tree.reify(U32,t),c),i,frame,up) ==
      (Tree.reify(U32,t),Ref.sep.b.close(frame,c,U32.add(i,1),up)) : Array<U32> & Ref.Sb}:
  Word.ByteWord{+w,+e} = shape
  %Equal.sym(U32,c,Word.packed(w),e) : {Ref.sep.b((Tree.reify(U32,t),_),i,frame,up) ==
      (Tree.reify(U32,t),Ref.sep.b.close(frame,_,U32.add(i,1),up)) : Array<U32> & Ref.Sb}
  sep_bits(w,t,i,frame,up,(%e : {Ref.is_ws(_) == False{} : Bool}; nonspace),(%e : {U32.is_eq(_,44) == False{} : Bool}; not_44))
