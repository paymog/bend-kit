import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../lemmas/array.bend as A
import ./archive.bend as Zip

def array(t: A.Tree<U32>) -> Array<U32>:
  A.reify(U32, t)

def peek(+t: A.Tree<U32>, +p: U32) -> U32:
  Bytes.b8(U32.shrn(A.read(U32, t, U32.shrn(p, 2n)), Bytes.shift(p)))

def peek_exact(+t: A.Tree<U32>, +p: U32) -> {Bytes.peek(array(t), p) == (array(t), peek(t, p)) : Array<U32> & U32}:
  %A.tree_get(U32, t, U32.shrn(p, 2n)) : {Bytes.peek.of(Bytes.shift(p), _) == (array(t), peek(t, p)) : Array<U32> & U32}
  {==}

def take(n: Nat, +t: A.Tree<U32>, +p: U32, +acc: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n: acc
    case 1n+q: take(q, t, U32.sub(p, 1), Con{peek(t, p), acc})

def grab_go(n: Nat, +t: A.Tree<U32>, +p: U32, +acc: List<&2, U32>) ->
    {Zip.grab.go(n, (array(t), peek(t, p)), p, acc) == (array(t), take(n, t, p, acc)) : Array<U32> & List<&2, U32>}:
  match n:
    case 0n: {==}
    case 1n+ +q:
      +j = U32.sub(p, 1)
      +more : List<&2, U32> = Con{peek(t, p), acc}
      %Equal.sym(Array<U32> & U32, Bytes.peek(array(t), j), (array(t), peek(t, j)), peek_exact(t, j)) :
        {Zip.grab.go(q, _, j, more) == (array(t), take(q, t, j, more)) : Array<U32> & List<&2, U32>}
      grab_go(q, t, j, more)

def grab_exact(+t: A.Tree<U32>, +p: U32, +n: U32) ->
    {Zip.grab(array(t), p, n) == (array(t), take(U32.to_nat(n), t, U32.sub(U32.add(p, n), 1), Nil{})) : Array<U32> & List<&2, U32>}:
  +j = U32.sub(U32.add(p, n), 1)
  %Equal.sym(Array<U32> & U32, Bytes.peek(array(t), j), (array(t), peek(t, j)), peek_exact(t, j)) :
    {Zip.grab.go(U32.to_nat(n), _, j, Nil{}) == (array(t), take(U32.to_nat(n), t, j, Nil{})) : Array<U32> & List<&2, U32>}
  grab_go(U32.to_nat(n), t, j, Nil{})

def same(n: Nat, ok: Bool, +t: A.Tree<U32>, +a: U32, +b: U32) -> Bool:
  match n ok:
    case 0n _: ok
    case 1n+p False{}: False{}
    case 1n+p True{}: same(p, U32.is_eq(peek(t, a), peek(t, b)), t, U32.add(a, 1), U32.add(b, 1))

def same_exact(n: Nat, ok: Bool, +t: A.Tree<U32>, +a: U32, +b: U32) ->
    {Zip.same.go(n, (array(t), ok), a, b) == (array(t), same(n, ok, t, a, b)) : Array<U32> & Bool}:
  match n ok:
    case 0n _: {==}
    case 1n+p False{}: {==}
    case 1n+ +p True{}:
      +x = U32.add(a, 1)
      +y = U32.add(b, 1)
      +next = U32.is_eq(peek(t, a), peek(t, b))
      %Equal.sym(Array<U32> & U32, Bytes.peek(array(t), a), (array(t), peek(t, a)), peek_exact(t, a)) :
        {Zip.same.go(p, Zip.same.at2(_, b), x, y) == (array(t), same(p, next, t, x, y)) : Array<U32> & Bool}
      %Equal.sym(Array<U32> & U32, Bytes.peek(array(t), b), (array(t), peek(t, b)), peek_exact(t, b)) :
        {Zip.same.go(p, Zip.same.at3(_, peek(t, a)), x, y) == (array(t), same(p, next, t, x, y)) : Array<U32> & Bool}
      same_exact(p, next, t, x, y)
