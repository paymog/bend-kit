import Base
import ./pure.bend as R
import ./aggregate-finish-proof.bend as Agg

def Frames() -> Type:
  List<&1,R.Frame>

def Depth(-stack: Frames) -> Type:
  &n: Nat -> &s: Frames -> {s == stack : Frames} & {Agg.size(s) == n : Nat}

def push(-rest: Frames,frame: R.Frame,w: Depth(rest)) -> Depth(Con{frame,rest}):
  (+n,(stack,(eq,sz))) = w
  (1n+n,(Con{frame,stack},
    (Equal.cong(Frames,Frames,s => Con{frame,s},stack,rest,eq),
      Equal.cong(Nat,Nat,k => 1n+k,Agg.size(stack),n,sz))))

def depth(stack: Frames) -> Depth(stack):
  match stack:
    case Nil{}: (0n,(Nil{},({==},{==})))
    case Con{frame,rest}: push(rest,frame,depth(rest))
