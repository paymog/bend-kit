import Base
import ./parse.bend as P
import ./json.bend as J

def Step() -> Data:
  P.Step<J.Val,J.Fr>

def run(f: Nat,r: P.Res<Step()>,stack: List<&2,J.Fr>) -> P.Res<J.Val>:
  P.rec.go(~J.Val,~J.Fr,~J.open,~J.next,f,r,stack)

def proceed(+f: Nat,+start: U32,+r: P.Res<Step()>,+k: Step(),+s: String,+o: U32,+n: Nat,+stack: List<&2,J.Fr>,
    got: {r == P.Ok{k,P.Cur{s,o,n}} : P.Res<Step()>},ok: {U32.is_lt(start,o) == True{} : Bool}) ->
    {run(f,P.progress(Step(),start,r),stack) == run(f,P.Ok{k,P.Cur{s,o,n}},stack) : P.Res<J.Val>}:
  %Equal.sym(P.Res<Step()>,r,P.Ok{k,P.Cur{s,o,n}},got) :
    {run(f,P.progress(Step(),start,_),stack) == run(f,P.Ok{k,P.Cur{s,o,n}},stack) : P.Res<J.Val>}
  %Equal.sym(Bool,U32.is_lt(start,o),True{},ok) :
    {run(f,P.progress.if(Step(),_,k,P.Cur{s,o,n},o),stack) == run(f,P.Ok{k,P.Cur{s,o,n}},stack) : P.Res<J.Val>}
  {==}

def enter(+f: Nat,+c: P.Cur,+frame: J.Fr,+up: List<&2,J.Fr>,+k: Step(),+s: String,+o: U32,+n: Nat,
    step: {J.open(c) == P.Ok{k,P.Cur{s,o,n}} : P.Res<Step()>},ok: {U32.is_lt(P.off(c),o) == True{} : Bool}) ->
    {run(1n+f,P.Ok{P.Open{frame},c},up) == run(f,P.Ok{k,P.Cur{s,o,n}},frame <> up) : P.Res<J.Val>}:
  proceed(f,P.off(c),J.open(c),k,s,o,n,frame <> up,step,ok)

def resume(+f: Nat,+c: P.Cur,+child: J.Val,+frame: J.Fr,+up: List<&2,J.Fr>,+k: Step(),+s: String,+o: U32,+n: Nat,
    step: {J.next(frame,child,c) == P.Ok{k,P.Cur{s,o,n}} : P.Res<Step()>},ok: {U32.is_lt(P.off(c),o) == True{} : Bool}) ->
    {run(1n+f,P.Ok{P.Leaf{child},c},frame <> up) == run(f,P.Ok{k,P.Cur{s,o,n}},up) : P.Res<J.Val>}:
  proceed(f,P.off(c),J.next(frame,child,c),k,s,o,n,up,step,ok)

def failed(+f: Nat,+start: U32,+r: P.Res<Step()>,+o: U32,+msg: String,+stack: List<&2,J.Fr>,got: {r == P.Err{o,msg} : P.Res<Step()>}) ->
    {run(1n+f,P.progress(Step(),start,r),stack) == P.Err{o,msg} : P.Res<J.Val>}:
  %Equal.sym(P.Res<Step()>,r,P.Err{o,msg},got) : {run(1n+f,P.progress(Step(),start,_),stack) == P.Err{o,msg} : P.Res<J.Val>}
  {==}
