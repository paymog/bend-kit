import Base
import ./pure.bend as Stream

def Octets() -> Data:
  List<&2, Word(8n)>

type Copy is Data:
  Copied{bytes: Octets(), over: Bool}

def take(+xs: Octets(), n: Nat) -> Octets():
  List.take(&2, Word(8n), xs, n)

def drop(+xs: Octets(), n: Nat) -> Octets():
  List.drop(&2, Word(8n), xs, n)

def size(xs: Octets()) -> Nat:
  List.length(&2, Word(8n), xs)

def cat(xs: Octets(), ys: Octets()) -> Octets():
  List.append(&2, Word(8n), xs, ys)

def flatten(src: List<&2, Octets()>) -> Octets():
  match src:
    case Nil{}: Nil{}
    case Con{bytes, rest}: cat(bytes, flatten(rest))

def prepend(bytes: Octets(), r: Copy) -> Copy:
  match r:
    case Copied{more, over}: Copied{cat(bytes, more), over}

def decide(action: Stream.ReadAction, bytes: Octets(), src: Octets(), request: Nat, next: Octets() -> Copy) -> Copy:
  match action:
    case Stream.End{}: Copied{Nil{}, False{}}
    case Stream.Over{}: Copied{Nil{}, True{}}
    case Stream.Forward{}: prepend(bytes, next(drop(src, request)))

# A successful read returns the available prefix of its requested size.
# Host read/write errors are outside this model; forward appends exactly one successful read.
def run(fuel: Nat, +chunk: U32, +remaining: U32, +src: Octets()) -> Copy:
  match fuel:
    case 0n: Copied{Nil{}, True{}}
    case 1n+rest:
      +request = U32.to_nat(Stream.request(chunk, remaining))
      +bytes = take(src, request)
      +len = U32.from_nat(size(bytes))
      decide(Stream.read.action(len, remaining), bytes, src, request, next => run(rest, chunk, U32.sub(remaining, len), next))

def copy(+chunk: U32, +cap: U32, src: List<&2, Octets()>) -> Copy:
  run(1n+U32.to_nat(cap), chunk, cap, flatten(src))

def expected(+cap: Nat, +src: Octets()) -> Copy:
  Copied{take(src, cap), Nat.is_lt(cap, size(src))}
