import Base
import ./json-byte-dispatch-proof.bend as Word
import ./json-hex-agreement-proof.bend as Hex
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def impossible(-A: Type,h: {True{} == False{} : Bool}) -> A:
  Empty.absurd(A,Hex.false_true(Equal.sym(Bool,True{},False{},h)))

# Split only until the first bit distinguishing the exceptional bytes.
# A literal default arm does not expose that refinement in the Bend kernel.

def key_bits(w: Word(9n),+t: Tree.Tree<U32>,+i: U32,-stack: List<&1,Ref.Open>,
    nonspace: {Ref.is_ws(Word.packed(w)) == False{} : Bool},bad: {U32.is_eq(Word.packed(w),34) == False{} : Bool}) ->
    {Ref.key.b((Tree.reify(U32,t),Word.packed(w)),i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}:
  match w:
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},_}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: impossible({Ref.key.b((Tree.reify(U32,t),32),i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb},nonspace)
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},_}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},_}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: impossible({Ref.key.b((Tree.reify(U32,t),34),i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb},bad)
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: impossible({Ref.key.b((Tree.reify(U32,t),10),i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb},nonspace)
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},_}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{False{},_}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: impossible({Ref.key.b((Tree.reify(U32,t),9),i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb},nonspace)
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{False{},_}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: impossible({Ref.key.b((Tree.reify(U32,t),13),i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb},nonspace)
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{True{},WCon{True{},_}}: {==}

def key_at(+c: U32,+t: Tree.Tree<U32>,+i: U32,-stack: List<&1,Ref.Open>,
    nonspace: {Ref.is_ws(c) == False{} : Bool},bad: {U32.is_eq(c,34) == False{} : Bool},shape: Word.ByteWord<c>) ->
    {Ref.key.b((Tree.reify(U32,t),c),i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}:
  Word.ByteWord{+w,+e} = shape
  +other = Word.packed(w)
  %Equal.sym(U32,c,other,e) : {Ref.key.b((Tree.reify(U32,t),_),i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}
  key_bits(w,t,i,stack,(%e : {Ref.is_ws(_) == False{} : Bool}; nonspace),(%e : {U32.is_eq(_,34) == False{} : Bool}; bad))

def colon_bits(w: Word(9n),+t: Tree.Tree<U32>,+i: U32,-k: Bytes.Bytes,-stack: List<&1,Ref.Open>,
    nonspace: {Ref.is_ws(Word.packed(w)) == False{} : Bool},bad: {U32.is_eq(Word.packed(w),58) == False{} : Bool}) ->
    {Ref.colon.b((Tree.reify(U32,t),Word.packed(w)),k,i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}:
  match w:
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},_}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: impossible({Ref.colon.b((Tree.reify(U32,t),32),k,i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb},nonspace)
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}: {==}
    case WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}: {==}
    case WCon{False{},WCon{False{},WCon{True{},_}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},_}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: impossible({Ref.colon.b((Tree.reify(U32,t),10),k,i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb},nonspace)
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},_}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: impossible({Ref.colon.b((Tree.reify(U32,t),58),k,i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb},bad)
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},_}}}}}}}: {==}
    case WCon{False{},WCon{True{},WCon{True{},_}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{False{},_}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: impossible({Ref.colon.b((Tree.reify(U32,t),9),k,i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb},nonspace)
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{False{},_}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WNil{}}}}}}}}}}: impossible({Ref.colon.b((Tree.reify(U32,t),13),k,i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb},nonspace)
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WNil{}}}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: {==}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},_}}}}}: {==}
    case WCon{True{},WCon{True{},_}}: {==}

def colon_at(+c: U32,+t: Tree.Tree<U32>,+i: U32,-k: Bytes.Bytes,-stack: List<&1,Ref.Open>,
    nonspace: {Ref.is_ws(c) == False{} : Bool},bad: {U32.is_eq(c,58) == False{} : Bool},shape: Word.ByteWord<c>) ->
    {Ref.colon.b((Tree.reify(U32,t),c),k,i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}:
  Word.ByteWord{+w,+e} = shape
  +other = Word.packed(w)
  %Equal.sym(U32,c,other,e) : {Ref.colon.b((Tree.reify(U32,t),_),k,i,stack) == (Tree.reify(U32,t),Ref.BFail{}) : Array<U32> & Ref.Sb}
  colon_bits(w,t,i,k,stack,(%e : {Ref.is_ws(_) == False{} : Bool}; nonspace),(%e : {U32.is_eq(_,58) == False{} : Bool}; bad))
