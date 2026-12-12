import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ./run-append-proof.bend as Append
import ./run-fuel-proof.bend as Fuel
import ./blob-step-append-proof.bend as Move
import ./next-fuel-proof.bend as Next
import ./decoder-entry-proof.bend as Entry
import ./blob-prefix-proof.bend as Blob
import ./depth-bound-proof.bend as Depth
import ./transition-rebase-proof.bend as Step
import ./ready-append-proof.bend as Ready
import ./head-invariant-proof.bend as Head
import ./nonpark-proof.bend as Stop
import ./state-view-proof.bend as View
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def enough(+f: Nat,+cap: Nat,r: Bytes.Bytes & R.St,room: N.le(f,cap),halt: {Fuel.halted(f,r) == True{} : Bool}) ->
    {R.run.state(cap,r) == R.run.state(f,r) : Bytes.Bytes & R.St}:
  +extra = Nat.sub(cap,f)
  +sum : {Nat.add(f,extra) == cap : Nat} = (%N.add_comm(extra,f) : {_ == cap : Nat}; N.sub_add_cancel(cap,f,room))
  %sum : {R.run.state(_,r) == R.run.state(f,r) : Bytes.Bytes & R.St}
  Fuel.halted_extend(f,extra,r,halt)

type Continuation<-before: Bytes.Bytes,-after: Bytes.Bytes,-left: Bytes.Bytes & R.St,-right: Bytes.Bytes & R.St,+cap: Nat> is Type:
  Finished{same: {D.replace_buffer(after,left) == right : Bytes.Bytes & R.St},done: Append.settled(left)}
  Paused{-s: R.St,+f: Nat,phase: {Move.waiting(s) == True{} : Bool},parked: {left == (before,s) : Bytes.Bytes & R.St},
    same: {right == R.run.state(f,(after,s)) : Bytes.Bytes & R.St},
    halted: {Fuel.halted(f,(after,s)) == True{} : Bool},room: N.le(f,cap)}

def continuation(-before: Bytes.Bytes,-after: Bytes.Bytes,-left: Bytes.Bytes & R.St,-right: Bytes.Bytes & R.St,+cap: Nat,-halted: Bool,
    replay: Append.Replay<before,after,left,right,halted,cap>,end: {halted == True{} : Bool}) -> Continuation<before,after,left,right,cap>:
  match replay:
    case Append.Unchanged{same,done}: Finished{same,done}
    case Append.Resumed{s,+f,phase,parked,same,halt,room}:
      -r : Bytes.Bytes & R.St = (after,s)
      h : {Fuel.halted(f,r) == True{} : Bool} = (%halt : {_ == True{} : Bool}; end)
      Paused{s,f,phase,parked,same,h,room}

def fuel_le(+old: U32,+len: U32,h: N.le(U32.to_nat(old),U32.to_nat(len))) -> N.le(Entry.next_fuel(old),Entry.next_fuel(len)):
  +a = U32.to_nat(old)
  +b = U32.to_nat(len)
  N.add_le_add_right(Nat.mul(a,2n),Nat.mul(b,2n),4n,N.mul_le_mul_right(a,b,2n,h))

def at_cap(+f: Nat,+cap: Nat,+extra: Nat,-before: Bytes.Bytes,-after: Bytes.Bytes,-s: R.St,
    +sum: {Nat.add(f,extra) == cap : Nat},end: {Fuel.halted(cap,(after,s)) == True{} : Bool},
    replay: Append.Replay<before,after,R.run.state(f,(before,s)),R.run.state(Nat.add(f,extra),(after,s)),
      Fuel.halted(Nat.add(f,extra),(after,s)),Nat.add(f,extra)>) ->
    Continuation<before,after,R.run.state(f,(before,s)),R.run.state(cap,(after,s)),cap>:
  +budget = Nat.add(f,extra)
  proof : {Fuel.halted(budget,(after,s)) == True{} : Bool} = (
    %Equal.sym(Nat,budget,cap,sum) : {Fuel.halted(_,(after,s)) == True{} : Bool}
    end)
  %sum : Continuation<before,after,R.run.state(f,(before,s)),R.run.state(_,(after,s)),_>
  continuation(before,after,R.run.state(f,(before,s)),R.run.state(budget,(after,s)),budget,Fuel.halted(budget,(after,s)),replay,proof)

def new_shape(+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+tail: String,+limit: Nat,
    env: Blob.Extension<old,a,len,b,tail,limit>,width: N.lt(2n,limit)) -> Head.Env<len,b,limit>:
  Blob.Extension{ca,cb,sa,sb,fits,extends,joined} = env
  Head.Env{Blob.shape(len,b,cb),sb,fits,width}

def run_view(+v: View.State,+old: U32,+a: Tree.Tree<U32>,+len: U32,+b: Tree.Tree<U32>,+cut: U32,+tail: String,+limit: Nat,
    +env: Blob.Extension<old,a,len,b,tail,limit>,+width: N.lt(2n,limit),suffix: D.Suffix<tail>,
    +ready: Step.Ready(View.state(v),old,cut),+bound: Depth.DepthBound(View.state(v),cut),live: Stop.active(View.state(v))) ->
    Continuation<D.Buf(old,a),D.Buf(len,b),R.run.state(Entry.next_fuel(old),(D.Buf(old,a),View.state(v))),
      R.run.state(Entry.next_fuel(len),(D.Buf(len,b),View.state(v))),Entry.next_fuel(len)>:
  +f = Entry.next_fuel(old)
  +g = Entry.next_fuel(len)
  +extra = Nat.sub(g,f)
  +extends = Blob.increasing(old,a,len,b,tail,limit,env)
  +sum : {Nat.add(f,extra) == g : Nat} = (%N.add_comm(extra,f) : {_ == g : Nat}; N.sub_add_cancel(g,f,fuel_le(old,len,extends)))
  +old_env = Append.shape(old,a,len,b,tail,limit,env,width)
  +new_env = new_shape(old,a,len,b,tail,limit,env,width)
  at_cap(f,g,extra,D.Buf(old,a),D.Buf(len,b),View.state(v),sum,
    Next.halted(View.state(v),len,b,cut,limit,new_env,Ready.valid(View.state(v),old,len,cut,extends,ready),bound),
    Append.run(f,View.state(v),extra,old,a,len,b,cut,tail,limit,env,width,suffix,ready,live,
      Next.halted(View.state(v),old,a,cut,limit,old_env,ready,bound)))

def pause_matches(-before: Bytes.Bytes,after: Bytes.Bytes,-left: Bytes.Bytes & R.St,-right: Bytes.Bytes & R.St,+cap: Nat,
    s: R.St,+at: {left == (before,s) : Bytes.Bytes & R.St},waiting: {Move.waiting(s) == True{} : Bool},
    w: Continuation<before,after,left,right,cap>) -> {right == R.run.state(cap,(after,s)) : Bytes.Bytes & R.St}:
  match w:
    case Finished{same,done}:
      +no : {Move.waiting(s) == False{} : Bool} = (%at : Append.settled(_); done)
      Empty.absurd({right == R.run.state(cap,(after,s)) : Bytes.Bytes & R.St},
        Fuel.contradiction(Equal.trans(Bool,False{},Move.waiting(s),True{},Equal.sym(Bool,Move.waiting(s),False{},no),waiting)))
    case Paused{p,+f,phase,parked,same,halt,room}:
      -q : Bytes.Bytes & R.St = (before,s)
      -r : Bytes.Bytes & R.St = (before,p)
      +eq = Equal.trans(Bytes.Bytes & R.St,q,left,r,Equal.sym(Bytes.Bytes & R.St,left,q,at),parked)
      +replace = Equal.cong(Bytes.Bytes & R.St,Bytes.Bytes & R.St,x => D.replace_buffer(after,x),q,r,eq)
      -src : Bytes.Bytes & R.St = (after,s)
      -dst : Bytes.Bytes & R.St = (after,p)
      +back = Equal.sym(Bytes.Bytes & R.St,src,dst,replace)
      stop : {Fuel.halted(f,src) == True{} : Bool} = (%back : {Fuel.halted(f,_) == True{} : Bool}; halt)
      Equal.trans(Bytes.Bytes & R.St,right,R.run.state(f,dst),R.run.state(cap,src),same,
        Equal.trans(Bytes.Bytes & R.St,R.run.state(f,dst),R.run.state(f,src),R.run.state(cap,src),
          Equal.cong(Bytes.Bytes & R.St,Bytes.Bytes & R.St,x => R.run.state(f,x),dst,src,back),
          Equal.sym(Bytes.Bytes & R.St,R.run.state(cap,src),R.run.state(f,src),enough(f,cap,(after,s),room,stop))))

def final_matches(-before: Bytes.Bytes,-after: Bytes.Bytes,-left: Bytes.Bytes & R.St,-right: Bytes.Bytes & R.St,+cap: Nat,
    -s: R.St,+at: {left == (before,s) : Bytes.Bytes & R.St},finished: {Move.waiting(s) == False{} : Bool},
    w: Continuation<before,after,left,right,cap>) -> {right == (after,s) : Bytes.Bytes & R.St}:
  match w:
    case Finished{same,done}:
      -p = D.replace_buffer(after,left)
      Equal.trans(Bytes.Bytes & R.St,right,p,(after,s),Equal.sym(Bytes.Bytes & R.St,p,right,same),
        Equal.cong(Bytes.Bytes & R.St,Bytes.Bytes & R.St,r => D.replace_buffer(after,r),left,(before,s),at))
    case Paused{p,f,phase,parked,same,halt,room}:
      final : Append.settled(left) = (%Equal.sym(Bytes.Bytes & R.St,left,(before,s),at) : Append.settled(_); finished)
      +no : {Move.waiting(p) == False{} : Bool} = (%parked : Append.settled(_); final)
      Empty.absurd({right == (after,s) : Bytes.Bytes & R.St},
        Fuel.contradiction(Equal.trans(Bool,False{},Move.waiting(p),True{},Equal.sym(Bool,Move.waiting(p),False{},no),phase)))
