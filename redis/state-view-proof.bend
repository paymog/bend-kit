import Base
import ./pure.bend as R
import ./encode-view.bend as V

def Values() -> Data:
  List<&2,V.V>

def Frames() -> Type:
  List<&1,R.Frame>

type Frame is Data:
  Frame{kind: U32,left: U32,items: Values}

def frames(xs: List<&2,Frame>) -> Frames:
  match xs:
    case Nil{}: Nil{}
    case Con{Frame{k,left,items},tail}: Con{R.Frame{k,left,V.unpack(items)},frames(tail)}

def StackView(-xs: Frames) -> Type:
  &s: List<&2,Frame> -> {frames(s) == xs : Frames}

def stack_cons(+k: U32,+left: U32,-items: V.Values,-tail: Frames,head: V.View(items),rest: StackView(tail)) ->
    StackView(Con{R.Frame{k,left,items},tail}):
  (+vs,eq) = head
  (+xs,es) = rest
  (Con{Frame{k,left,vs},xs},
    %eq : {frames(Con{Frame{k,left,vs},xs}) == Con{R.Frame{k,left,_},tail} : Frames}
    %es : {frames(Con{Frame{k,left,vs},xs}) == Con{R.Frame{k,left,V.unpack(vs)},_} : Frames}
    {==})

def stack(xs: Frames) -> StackView(xs):
  match xs:
    case Nil{}: (Nil{},{==})
    case Con{R.Frame{+k,+left,items},tail}: stack_cons(k,left,items,tail,V.view(items),stack(tail))

def first(xs: V.Values) -> R.Val:
  match xs:
    case Nil{}: R.Null{}
    case Con{v,tail}: v

def value(xs: Values) -> R.Val:
  first(V.unpack(xs))

def ValueView(-v: R.Val) -> Type:
  &xs: Values -> {value(xs) == v : R.Val}

def as_value(-v: R.Val,w: V.View(Con{v,Nil{}})) -> ValueView(v):
  (+xs,exact) = w
  (xs,Equal.cong(V.Values,R.Val,first,V.unpack(xs),Con{v,Nil{}},exact))

def val(v: R.Val) -> ValueView(v):
  as_value(v,V.view(Con{v,Nil{}}))

type State is Data:
  Head{i:U32,stack:List<&2,Frame>}
  Line{tag:U32,i:U32,scan:U32,stack:List<&2,Frame>}
  Blob{kind:U32,n:U32,i:U32,stack:List<&2,Frame>}
  DoneState{v:Values,i:U32,stack:List<&2,Frame>}
  WaitState{next:State}
  Ok{v:Values,i:U32}
  MoreState{}
  BadState{}

def state(s: State) -> R.St:
  match s:
    case Head{i,xs}: R.SHead{i,frames(xs)}
    case Line{t,i,scan,xs}: R.SLine{t,i,scan,frames(xs)}
    case Blob{k,n,i,xs}: R.SBlob{k,n,i,frames(xs)}
    case DoneState{v,i,xs}: R.SDone{value(v),i,frames(xs)}
    case WaitState{s1}: R.SWait{state(s1)}
    case Ok{v,i}: R.SOk{value(v),i}
    case MoreState{}: R.SMore{}
    case BadState{}: R.SBad{}

def View(-s: R.St) -> Type:
  &q: State -> {state(q) == s : R.St}

def view_head(+i: U32,-s: Frames,w: StackView(s)) -> View(R.SHead{i,s}):
  (+xs,eq) = w
  (Head{i,xs},Equal.cong(Frames,R.St,p => R.SHead{i,p},frames(xs),s,eq))

def view_line(+t: U32,+i: U32,+scan: U32,-s: Frames,w: StackView(s)) -> View(R.SLine{t,i,scan,s}):
  (+xs,eq) = w
  (Line{t,i,scan,xs},Equal.cong(Frames,R.St,p => R.SLine{t,i,scan,p},frames(xs),s,eq))

def view_blob(+k: U32,+n: U32,+i: U32,-s: Frames,w: StackView(s)) -> View(R.SBlob{k,n,i,s}):
  (+xs,eq) = w
  (Blob{k,n,i,xs},Equal.cong(Frames,R.St,p => R.SBlob{k,n,i,p},frames(xs),s,eq))

def view_done(+i: U32,-s: Frames,-v: R.Val,w: StackView(s),value_view: ValueView(v)) -> View(R.SDone{v,i,s}):
  (+xs,eq) = w
  (+p,ep) = value_view
  (DoneState{p,i,xs},
    %ep : {state(DoneState{p,i,xs}) == R.SDone{_,i,s} : R.St}
    %eq : {state(DoneState{p,i,xs}) == R.SDone{value(p),i,_} : R.St}
    {==})

def view_ok(+i: U32,-v: R.Val,w: ValueView(v)) -> View(R.SOk{v,i}):
  (+p,eq) = w
  (Ok{p,i},Equal.cong(R.Val,R.St,x => R.SOk{x,i},value(p),v,eq))

def view_wait(-s: R.St,w: View(s)) -> View(R.SWait{s}):
  (+p,eq) = w
  (WaitState{p},Equal.cong(R.St,R.St,x => R.SWait{x},state(p),s,eq))

def view(s: R.St) -> View(s):
  match s:
    case R.SHead{+i,xs}: view_head(i,xs,stack(xs))
    case R.SLine{+t,+i,+scan,xs}: view_line(t,i,scan,xs,stack(xs))
    case R.SBlob{+k,+n,+i,xs}: view_blob(k,n,i,xs,stack(xs))
    case R.SDone{v,+i,xs}: view_done(i,xs,v,stack(xs),val(v))
    case R.SWait{s1}: view_wait(s1,view(s1))
    case R.SOk{v,+i}: view_ok(i,v,val(v))
    case R.SMore{}: (MoreState{},{==})
    case R.SBad{}: (BadState{},{==})
