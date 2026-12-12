import Base
import ./rearrangement.bend as R
import ./sort-unique-proof.bend as U
import ./sort-stability-proof.bend as S
import ./sort-passes-proof.bend as Pass

def select_equiv(~A: Data, ~le: A -> A -> Bool,
    ~flip: @x: A -> @y: A -> {le(x,y) == False{} : Bool} -> {le(y,x) == True{} : Bool},
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    +k: A, +a: List<&2,A>, +b: List<&2,A>, e: {U.Sel(A,le,k,a) == U.Sel(A,le,k,b) : List<&2,A>}) ->
    {U.Sel(A,le,k,List.sort(A,le,a)) == U.Sel(A,le,k,List.sort(A,le,b)) : List<&2,A>}:
  +as = U.Sel(A,le,k,List.sort(A,le,a))
  +bs = U.Sel(A,le,k,List.sort(A,le,b))
  +av = U.Sel(A,le,k,a)
  +bv = U.Sel(A,le,k,b)
  Equal.trans(List<&2,A>,as,av,bs,
    S.select_sort(A,le,U.key(A,le),flip,trans,(x => key => p => U.disc(A,le,x,key,p)),(key => x => y => p => q => U.moves(A,le,trans,key,x,y,p,q)),k,a),
    Equal.trans(List<&2,A>,av,bv,bs,e,
      Equal.sym(List<&2,A>,bs,bv,
        S.select_sort(A,le,U.key(A,le),flip,trans,(x => key => p => U.disc(A,le,x,key,p)),(key => x => y => p => q => U.moves(A,le,trans,key,x,y,p,q)),k,b))))

def evidence(~Wire: Data, ~A: Data, ~le: A -> A -> Bool, ~rename: Wire -> Wire -> Data, ~across: Wire -> Wire -> Data,
    ~parse: List<&2,Wire> -> List<&2,A>,
    ~flip: @x: A -> @y: A -> {le(x,y) == False{} : Bool} -> {le(y,x) == True{} : Bool},
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    ~project_eq: @s: R.Change -> @a: List<&2,Wire> -> @b: List<&2,Wire> -> R.Rearrange(Wire,rename,across,s,a,b) -> @k: A ->
      {U.Sel(A,le,k,parse(a)) == U.Sel(A,le,k,parse(b)) : List<&2,A>},
    keys: List<&2,A>, +s: R.Change, +a: List<&2,Wire>, +b: List<&2,Wire>, +r: R.Rearrange(Wire,rename,across,s,a,b)) ->
    U.Evidence(A,le,List.sort(A,le,parse(a)),List.sort(A,le,parse(b)),keys):
  match keys:
    case Nil{}:
      Unit{}
    case Con{+k,t}:
      (select_equiv(A,le,flip,trans,k,parse(a),parse(b),project_eq(s,a,b,r,k)),evidence(Wire,A,le,rename,across,parse,flip,trans,project_eq,t,s,a,b,r))

def sort_eq(~Wire: Data, ~A: Data, ~le: A -> A -> Bool, ~rename: Wire -> Wire -> Data, ~across: Wire -> Wire -> Data,
    ~parse: List<&2,Wire> -> List<&2,A>, ~refl: @x: A -> {le(x,x) == True{} : Bool},
    ~flip: @x: A -> @y: A -> {le(x,y) == False{} : Bool} -> {le(y,x) == True{} : Bool},
    ~trans: @x: A -> @y: A -> @z: A -> {le(x,y) == True{} : Bool} -> {le(y,z) == True{} : Bool} -> {le(x,z) == True{} : Bool},
    ~project_eq: @s: R.Change -> @a: List<&2,Wire> -> @b: List<&2,Wire> -> R.Rearrange(Wire,rename,across,s,a,b) -> @k: A ->
      {U.Sel(A,le,k,parse(a)) == U.Sel(A,le,k,parse(b)) : List<&2,A>},
    +s: R.Change, +a: List<&2,Wire>, +b: List<&2,Wire>, +r: R.Rearrange(Wire,rename,across,s,a,b)) ->
    {List.sort(A,le,parse(a)) == List.sort(A,le,parse(b)) : List<&2,A>}:
  +sa = List.sort(A,le,parse(a))
  +sb = List.sort(A,le,parse(b))
  U.unique(A,le,refl,trans,sa,sb,Pass.order(A,le,flip,parse(a)),Pass.order(A,le,flip,parse(b)),
    evidence(Wire,A,le,rename,across,parse,flip,trans,project_eq,sa,s,a,b,r),
    evidence(Wire,A,le,rename,across,parse,flip,trans,project_eq,sb,s,a,b,r))
