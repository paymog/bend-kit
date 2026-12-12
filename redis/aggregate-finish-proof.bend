import Base
import ./pure.bend as R
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# The prepend accumulator is reversed once, when the last child arrives.
def reverse_append(xs: List<&1,R.Val>,-a: List<&1,R.Val>,-b: List<&1,R.Val>) ->
    {List.reverse.go(&1,R.Val,xs,List.append(&1,R.Val,a,b)) ==
      List.append(&1,R.Val,List.reverse.go(&1,R.Val,xs,a),b) : List<&1,R.Val>}:
  match xs:
    case Nil{}: {==}
    case Con{h,t}: reverse_append(t,Con{h,a},b)

def finish(+kind: U32,+next: U32,-v: R.Val,xs: List<&1,R.Val>,-stack: List<&1,R.Frame>) ->
    {R.done(Con{R.Frame{kind,1,xs},stack},v,next) ==
      R.SDone{R.kind.val(kind,List.append(&1,R.Val,List.reverse(&1,R.Val,xs),Con{v,Nil{}})),next,stack} : R.St}:
  %reverse_append(xs,Nil{},Con{v,Nil{}}) :
    {R.done(Con{R.Frame{kind,1,xs},stack},v,next) == R.SDone{R.kind.val(kind,_),next,stack} : R.St}
  {==}

def size(stack: List<&1,R.Frame>) -> Nat:
  match stack:
    case Nil{}: 0n
    case Con{f,t}: 1n+size(t)

def closing(stack: List<&1,R.Frame>) -> Type:
  match stack:
    case Nil{}: Unit
    case Con{R.Frame{kind,left,xs},t}: {U32.is_eq(left,1) == True{} : Bool} & closing(t)

def close_value(stack: List<&1,R.Frame>,v: R.Val) -> R.Val:
  match stack:
    case Nil{}: v
    case Con{R.Frame{kind,left,xs},t}:
      close_value(t,R.kind.val(kind,List.reverse(&1,R.Val,Con{v,xs})))

# The last child of each open aggregate unwinds one saved frame per step.
def unwind(stack: List<&1,R.Frame>,-buf: Bytes.Bytes,-v: R.Val,+end: U32,+extra: Nat,all: closing(stack)) ->
    {R.run.state(Nat.add(2n+size(stack),extra),(buf,R.SDone{v,end,stack})) ==
      (buf,R.SOk{close_value(stack,v),end}) : Bytes.Bytes & R.St}:
  match stack:
    case Nil{}: {==}
    case Con{R.Frame{+kind,+left,xs},t}:
      (last,rest) = all
      %Equal.sym(Bool,U32.is_eq(left,1),True{},last) :
        {R.run.state(Nat.add(2n+size(t),extra),(buf,R.done.last(_,kind,left,Con{v,xs},end,t))) ==
          (buf,R.SOk{close_value(t,R.kind.val(kind,List.reverse(&1,R.Val,Con{v,xs}))),end}) : Bytes.Bytes & R.St}
      unwind(t,buf,R.kind.val(kind,List.reverse(&1,R.Val,Con{v,xs})),end,extra,rest)
