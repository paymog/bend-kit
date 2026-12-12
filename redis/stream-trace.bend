import Base
import ./pure.bend as R
import ./delimiter-proof.bend as D
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

type Trace is Data:
  FeedChunk{n: U32,tree: Tree.Tree<U32>,rest: Trace}
  PollReply{rest: Trace}
  FinalPoll{}

# All input is present in the buffered reader. Dropping its already consumed
# bytes keeps its physical cursor aligned with that of the incremental reader.
def compact_at(zero: Bool,buf: Bytes.Bytes,+cut: U32,s: R.St) -> R.Reader:
  match zero:
    case True{}: R.Reader{buf,cut,s}
    case False{}: R.Reader{Bytes.snd(Bytes.slice(buf,cut,4294967295)),0,R.state.shift(s,cut)}

def compact(r: R.Reader) -> R.Reader:
  R.Reader{buf,+cut,s} = r
  compact_at(U32.is_zero(cut),buf,cut,s)

def result(p: R.Reader & R.Next) -> R.Next:
  (r,y) = p
  y

def accept(go: @a: R.Reader -> @b: R.Reader -> Type,a: R.Reader,-want: R.Next,p: R.Reader & R.Next) -> Type:
  (b,y) = p
  {want == y : R.Next} & go(a,b)

def poll(go: @a: R.Reader -> @b: R.Reader -> Type,p: R.Reader & R.Next,full: R.Reader) -> Type:
  match p:
    case Tuple{a,R.Want{}}: go(a,full)
    case Tuple{a,R.Got{v}}: accept(go,a,R.Got{v},R.next(full))
    case Tuple{a,R.Broken{}}: accept(go,a,R.Broken{},R.next(full))

def agrees(trace: Trace,a: R.Reader,full: R.Reader) -> Type:
  match trace:
    case FeedChunk{n,t,tail}: agrees(tail,R.feed(a,D.Buf(n,t)),compact(full))
    case PollReply{tail}: poll((r => q => agrees(tail,r,q)),R.next(a),full)
    case FinalPoll{}: {result(R.next(a)) == result(R.next(full)) : R.Next}

def unseen(t: Trace) -> String:
  match t:
    case FeedChunk{n,tree,tail}: Bytes.to_string(D.Buf(n,tree)) ++ unseen(tail)
    case PollReply{tail}: unseen(tail)
    case FinalPoll{}: ""
