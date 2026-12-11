import Base
import ./pure.bend as R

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
