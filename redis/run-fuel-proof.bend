import Base
import ./pure.bend as R
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def not_bad(r: Bytes.Bytes & R.St) -> Type:
  match r:
    case Tuple{b,R.SBad{}}: Empty
    case _: Unit

# A reply or a request for more bytes cannot have been produced by exhausting fuel.
# Once reached, it is unchanged when the same input is run with more fuel.
def extend(fuel: Nat, +extra: Nat, r: Bytes.Bytes & R.St,
    ok: not_bad(R.run.state(fuel,r))) ->
    {R.run.state(Nat.add(fuel,extra),r) == R.run.state(fuel,r) : Bytes.Bytes & R.St}:
  match fuel r:
    case 0n Tuple{b,s}:
      Empty.absurd({R.run.state(extra,(b,s)) == (b,R.SBad{}) : Bytes.Bytes & R.St},ok)
    case 1n+f Tuple{b,R.SOk{v,i}}: {==}
    case 1n+f Tuple{b,R.SMore{}}: {==}
    case 1n+f Tuple{b,R.SBad{}}: {==}
    case 1n+f Tuple{b,R.SWait{s}}: {==}
    case 1n+f Tuple{b,R.SHead{+i,stack}}:
      extend(f,extra,R.head(i,stack,R.byte(b,i)),ok)
    case 1n+f Tuple{b,R.SLine{+t,+i,scan,stack}}:
      extend(f,extra,R.head.eol(t,i,stack,Bytes.find.from(b,"\r\n",scan)),ok)
    case 1n+f Tuple{b,R.SBlob{kind,n,next,stack}}:
      extend(f,extra,R.blob.room(kind,n,next,stack,Bytes.length(b)),ok)
    case 1n+f Tuple{b,R.SDone{v,i,stack}}:
      extend(f,extra,(b,R.done(stack,v,i)),ok)

# Distinguish a parser rejection from a synthetic failure caused by exhausted fuel.
def halted(fuel: Nat,r: Bytes.Bytes & R.St) -> Bool:
  match fuel r:
    case 0n _: False{}
    case 1n+f Tuple{b,R.SHead{+i,stack}}: halted(f,R.head(i,stack,R.byte(b,i)))
    case 1n+f Tuple{b,R.SLine{+t,+i,scan,stack}}: halted(f,R.head.eol(t,i,stack,Bytes.find.from(b,"\r\n",scan)))
    case 1n+f Tuple{b,R.SBlob{kind,n,i,stack}}: halted(f,R.blob.room(kind,n,i,stack,Bytes.length(b)))
    case 1n+f Tuple{b,R.SDone{v,i,stack}}: halted(f,(b,R.done(stack,v,i)))
    case 1n+_ _: True{}

def contradiction(h: {False{} == True{} : Bool}) -> Empty:
  %Equal.sym(Bool,False{},True{},h) : Bool.pick(Type,_,Unit,Empty)
  Unit{}

def halted_extend(fuel: Nat,+extra: Nat,r: Bytes.Bytes & R.St,end: {halted(fuel,r) == True{} : Bool}) ->
    {R.run.state(Nat.add(fuel,extra),r) == R.run.state(fuel,r) : Bytes.Bytes & R.St}:
  match fuel r:
    case 0n Tuple{b,s}:
      Empty.absurd({R.run.state(extra,(b,s)) == (b,R.SBad{}) : Bytes.Bytes & R.St},contradiction(end))
    case 1n+f Tuple{b,R.SOk{v,i}}: {==}
    case 1n+f Tuple{b,R.SMore{}}: {==}
    case 1n+f Tuple{b,R.SBad{}}: {==}
    case 1n+f Tuple{b,R.SWait{s}}: {==}
    case 1n+f Tuple{b,R.SHead{+i,stack}}: halted_extend(f,extra,R.head(i,stack,R.byte(b,i)),end)
    case 1n+f Tuple{b,R.SLine{+t,+i,scan,stack}}: halted_extend(f,extra,R.head.eol(t,i,stack,Bytes.find.from(b,"\r\n",scan)),end)
    case 1n+f Tuple{b,R.SBlob{kind,n,i,stack}}: halted_extend(f,extra,R.blob.room(kind,n,i,stack,Bytes.length(b)),end)
    case 1n+f Tuple{b,R.SDone{v,i,stack}}: halted_extend(f,extra,(b,R.done(stack,v,i)),end)
