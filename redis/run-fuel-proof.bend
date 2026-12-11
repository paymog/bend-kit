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
