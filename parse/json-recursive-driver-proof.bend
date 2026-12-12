import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-reference.bend as Project
import ./json-string-container-driver-proof.bend as StringDriver
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N

def finish(r: P.Res<J.Val>) -> Maybe<&2,J.Val>:
  J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,P.keep.a(~J.Val,~String,~J.ws,r)))

def value(+f: Nat,+c: P.Cur,stack: List<&2,J.Fr>) -> Maybe<&2,J.Val>:
  finish(StringDriver.run(f,P.progress(StringDriver.Step(),P.off(c),J.open(c)),stack))

def after(+f: Nat,+c: P.Cur,v: J.Val,stack: List<&2,J.Fr>) -> Maybe<&2,J.Val>:
  finish(StringDriver.run(f,P.Ok{P.Leaf{v},c},stack))

def root(+s: String) -> {value(1n+String.length(s),P.start(s),Nil{}) == J.parse(s) : Maybe<&2,J.Val>}:
  {==}

def push(+f: Nat,+c: P.Cur,+frame: J.Fr,+stack: List<&2,J.Fr>) ->
    {finish(StringDriver.run(1n+f,P.Ok{P.Open{frame},c},stack)) == value(f,c,frame <> stack) : Maybe<&2,J.Val>}:
  {==}

def done(+v: J.Val,+c: P.Cur,+f: Nat) -> {after(1n+f,c,v,Nil{}) == finish(P.Ok{v,c}) : Maybe<&2,J.Val>}:
  {==}

def value_leaf(+f: Nat,+c: P.Cur,+v: J.Val,+s: String,+o: U32,+n: Nat,+stack: List<&2,J.Fr>,
    read: {J.open(c) == P.Ok{P.Leaf{v},P.Cur{s,o,n}} : P.Res<StringDriver.Step()>},moves: {U32.is_lt(P.off(c),o) == True{} : Bool}) ->
    {value(f,c,stack) == after(f,P.Cur{s,o,n},v,stack) : Maybe<&2,J.Val>}:
  +a = StringDriver.run(f,P.progress(StringDriver.Step(),P.off(c),J.open(c)),stack)
  +b = StringDriver.run(f,P.Ok{P.Leaf{v},P.Cur{s,o,n}},stack)
  Equal.cong(P.Res<J.Val>,Maybe<&2,J.Val>,finish,a,b,StringDriver.proceed(f,P.off(c),J.open(c),P.Leaf{v},s,o,n,stack,read,moves))

def value_open(+f: Nat,+c: P.Cur,+frame: J.Fr,+s: String,+o: U32,+n: Nat,+stack: List<&2,J.Fr>,
    read: {J.open(c) == P.Ok{P.Open{frame},P.Cur{s,o,n}} : P.Res<StringDriver.Step()>},moves: {U32.is_lt(P.off(c),o) == True{} : Bool}) ->
    {value(1n+f,c,stack) == value(f,P.Cur{s,o,n},frame <> stack) : Maybe<&2,J.Val>}:
  +a = StringDriver.run(1n+f,P.progress(StringDriver.Step(),P.off(c),J.open(c)),stack)
  +b = StringDriver.run(1n+f,P.Ok{P.Open{frame},P.Cur{s,o,n}},stack)
  Equal.trans(Maybe<&2,J.Val>,value(1n+f,c,stack),finish(b),value(f,P.Cur{s,o,n},frame <> stack),
    Equal.cong(P.Res<J.Val>,Maybe<&2,J.Val>,finish,a,b,StringDriver.proceed(1n+f,P.off(c),J.open(c),P.Open{frame},s,o,n,stack,read,moves)),
    push(f,P.Cur{s,o,n},frame,stack))

def after_leaf(+f: Nat,+c: P.Cur,+v: J.Val,+frame: J.Fr,+out: J.Val,+s: String,+o: U32,+n: Nat,+up: List<&2,J.Fr>,
    read: {J.next(frame,v,c) == P.Ok{P.Leaf{out},P.Cur{s,o,n}} : P.Res<StringDriver.Step()>},moves: {U32.is_lt(P.off(c),o) == True{} : Bool}) ->
    {after(1n+f,c,v,frame <> up) == after(f,P.Cur{s,o,n},out,up) : Maybe<&2,J.Val>}:
  +a = StringDriver.run(1n+f,P.Ok{P.Leaf{v},c},frame <> up)
  +b = StringDriver.run(f,P.Ok{P.Leaf{out},P.Cur{s,o,n}},up)
  Equal.cong(P.Res<J.Val>,Maybe<&2,J.Val>,finish,a,b,StringDriver.resume(f,c,v,frame,up,P.Leaf{out},s,o,n,read,moves))

def after_open(+f: Nat,+c: P.Cur,+v: J.Val,+frame: J.Fr,+out: J.Fr,+s: String,+o: U32,+n: Nat,+up: List<&2,J.Fr>,
    read: {J.next(frame,v,c) == P.Ok{P.Open{out},P.Cur{s,o,n}} : P.Res<StringDriver.Step()>},moves: {U32.is_lt(P.off(c),o) == True{} : Bool}) ->
    {after(2n+f,c,v,frame <> up) == value(f,P.Cur{s,o,n},out <> up) : Maybe<&2,J.Val>}:
  +a = StringDriver.run(2n+f,P.Ok{P.Leaf{v},c},frame <> up)
  +b = StringDriver.run(1n+f,P.Ok{P.Open{out},P.Cur{s,o,n}},up)
  Equal.trans(Maybe<&2,J.Val>,after(2n+f,c,v,frame <> up),finish(b),value(f,P.Cur{s,o,n},out <> up),
    Equal.cong(P.Res<J.Val>,Maybe<&2,J.Val>,finish,a,b,StringDriver.resume(1n+f,c,v,frame,up,P.Open{out},s,o,n,read,moves)),
    push(f,P.Cur{s,o,n},out,up))

def value_fail(+f: Nat,+c: P.Cur,+o: U32,+msg: String,+stack: List<&2,J.Fr>,bad: {J.open(c) == P.Err{o,msg} : P.Res<StringDriver.Step()>}) ->
    {value(1n+f,c,stack) == None{} : Maybe<&2,J.Val>}:
  +a = StringDriver.run(1n+f,P.progress(StringDriver.Step(),P.off(c),J.open(c)),stack)
  Equal.cong(P.Res<J.Val>,Maybe<&2,J.Val>,finish,a,P.Err{o,msg},StringDriver.failed(f,P.off(c),J.open(c),o,msg,stack,bad))

def after_fail(+f: Nat,+c: P.Cur,+v: J.Val,+frame: J.Fr,+o: U32,+msg: String,+up: List<&2,J.Fr>,
    bad: {J.next(frame,v,c) == P.Err{o,msg} : P.Res<StringDriver.Step()>}) ->
    {after(2n+f,c,v,frame <> up) == None{} : Maybe<&2,J.Val>}:
  +a = StringDriver.run(1n+f,P.progress(StringDriver.Step(),P.off(c),J.next(frame,v,c)),up)
  Equal.cong(P.Res<J.Val>,Maybe<&2,J.Val>,finish,a,P.Err{o,msg},StringDriver.failed(f,P.off(c),J.next(frame,v,c),o,msg,up,bad))

type Transition<-Cursor: Nat -> Type,
    -packed: @+i: Nat -> Cursor(i) -> Maybe<&1,Ref.Val>,-text: @+i: Nat -> Cursor(i) -> Maybe<&2,J.Val>,-rank: Nat,-at: Cursor(rank)> is Type:
  Rejected{left: {packed(rank,at) == None{} : Maybe<&1,Ref.Val>},right: {text(rank,at) == None{} : Maybe<&2,J.Val>}}
  Finished{same: {Project.result(packed(rank,at)) == text(rank,at) : Maybe<&2,J.Val>}}
  Continue{next_rank: Nat,next: Cursor(next_rank),shorter: N.lt(next_rank,rank),
    left: {packed(rank,at) == packed(next_rank,next) : Maybe<&1,Ref.Val>},right: {text(rank,at) == text(next_rank,next) : Maybe<&2,J.Val>}}

def compare_next(-a: Maybe<&1,Ref.Val>,-b: Maybe<&1,Ref.Val>,-x: Maybe<&2,J.Val>,-y: Maybe<&2,J.Val>,
    left: {a == b : Maybe<&1,Ref.Val>},right: {x == y : Maybe<&2,J.Val>},child: {Project.result(b) == y : Maybe<&2,J.Val>}) ->
    {Project.result(a) == x : Maybe<&2,J.Val>}:
  Equal.trans(Maybe<&2,J.Val>,Project.result(a),Project.result(b),x,Equal.cong(Maybe<&1,Ref.Val>,Maybe<&2,J.Val>,Project.result,a,b,left),
    Equal.trans(Maybe<&2,J.Val>,Project.result(b),y,x,child,Equal.sym(Maybe<&2,J.Val>,x,y,right)))


def transport_rank(+r: Nat,+a: Nat,+b: Nat,eq: {a == b : Nat},less: N.lt(r,a)) -> N.lt(r,b):
  %eq : N.lt(r,_)
  less

def reframe(~Cursor: Nat -> Type,~packed: @+i: Nat -> Cursor(i) -> Maybe<&1,Ref.Val>,~text: @+i: Nat -> Cursor(i) -> Maybe<&2,J.Val>,
    +a: Nat,+b: Nat,-old: Cursor(a),-current: Cursor(b),rank: {a == b : Nat},
    p: {packed(b,current) == packed(a,old) : Maybe<&1,Ref.Val>},s: {text(b,current) == text(a,old) : Maybe<&2,J.Val>},
    step: Transition<Cursor,packed,text,a,old>) -> Transition<Cursor,packed,text,b,current>:
  match step:
    case Rejected{left,right}:
      Rejected{Equal.trans(Maybe<&1,Ref.Val>,packed(b,current),packed(a,old),None{},p,left),
        Equal.trans(Maybe<&2,J.Val>,text(b,current),text(a,old),None{},s,right)}
    case Finished{same}:
      Finished{compare_next(packed(b,current),packed(a,old),text(b,current),text(a,old),p,s,same)}
    case Continue{+r,next,shorter,left,right}:
      Continue{r,next,transport_rank(r,a,b,rank,shorter),
        Equal.trans(Maybe<&1,Ref.Val>,packed(b,current),packed(a,old),packed(r,next),p,left),
        Equal.trans(Maybe<&2,J.Val>,text(b,current),text(a,old),text(r,next),s,right)}

def replay_step(~Cursor: Nat -> Type,~packed: @+i: Nat -> Cursor(i) -> Maybe<&1,Ref.Val>,~text: @+i: Nat -> Cursor(i) -> Maybe<&2,J.Val>,
    +rank: Nat,-at: Cursor(rank),+left: Nat,room: N.lt(rank,1n+left),step: Transition<Cursor,packed,text,rank,at>,
    recur: @+r: Nat -> @s: Cursor(r) -> N.lt(r,left) -> {Project.result(packed(r,s)) == text(r,s) : Maybe<&2,J.Val>}) ->
    {Project.result(packed(rank,at)) == text(rank,at) : Maybe<&2,J.Val>}:
  match step:
    case Rejected{p,t}: compare_next(packed(rank,at),None{},text(rank,at),None{},p,t,{==})
    case Finished{same}: same
    case Continue{+r,s,less,p,t}:
      compare_next(packed(rank,at),packed(r,s),text(rank,at),text(r,s),p,t,recur(r,s,N.lt_of_lt_of_le(r,rank,left,less,N.succ_le_of_lt(rank,1n+left,room))))

# Only the sourced transition decides the next state. The measure bounds proof recursion, not either parser's fuel.
def replay(~Cursor: Nat -> Type,~packed: @+i: Nat -> Cursor(i) -> Maybe<&1,Ref.Val>,~text: @+i: Nat -> Cursor(i) -> Maybe<&2,J.Val>,
    ~next: @+rank: Nat -> @at: Cursor(rank) -> Transition<Cursor,packed,text,rank,at>,fuel: Nat,+rank: Nat,at: Cursor(rank),room: N.lt(rank,fuel)) ->
    {Project.result(packed(rank,at)) == text(rank,at) : Maybe<&2,J.Val>}:
  match fuel:
    case 0n: Empty.absurd({Project.result(packed(rank,at)) == text(rank,at) : Maybe<&2,J.Val>},N.lt_zero(rank)(room))
    case 1n+ +left:
      replay_step(~Cursor,~packed,~text,rank,at,left,room,next(rank,at),
        +r => s => small => replay(~Cursor,~packed,~text,~next,left,r,s,small))
