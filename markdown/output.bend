import Base

# Pack four byte-sized code points per word; keep wider Char values lossless.
type Out is Data:
  Empty{}
  One{w: U32, tail: Out}
  Two{w: U32, tail: Out}
  Three{w: U32, tail: Out}
  Four{w: U32, tail: Out}
  Wide{c: U32, tail: Out}

def lane(+w: U32, +i: Nat) -> U32:
  U32.and(U32.shrn(w, Nat.mul(i, 8n)), 255)

def write(w: U32, c: U32, i: Nat) -> U32:
  +sh = Nat.mul(i, 8n)
  U32.or(U32.and(w, U32.xor(U32.shln(255, sh), 4294967295)), U32.shln(U32.and(c, 255), sh))

def byte(c: U32, out: Out) -> Out:
  match out:
    case One{w, t}:
      Two{write(w, c, 1n), t}
    case Two{w, t}:
      Three{write(w, c, 2n), t}
    case Three{w, t}:
      Four{write(w, c, 3n), t}
    case _:
      One{write(0, c, 0n), out}

def emit(small: Bool, c: U32, out: Out) -> Out:
  match small:
    case True{}:
      byte(c, out)
    case False{}:
      Wide{c, out}

def push(+c: U32, out: Out) -> Out:
  emit(U32.is_lt(c, 256), c, out)

def put(s: String, out: Out) -> Out:
  match s:
    case SNil{}:
      out
    case SCon{Chr{c}, t}:
      put(t, push(c, out))

def cr.go(done: Bool, out: Out) -> Out:
  match done:
    case True{}:
      out
    case False{}:
      push(10, out)

def cr(out: Out) -> Out:
  match out:
    case Empty{}:
      Empty{}
    case One{+w, t}:
      cr.go(U32.is_eq(lane(w, 0n), 10), One{w, t})
    case Two{+w, t}:
      cr.go(U32.is_eq(lane(w, 1n), 10), Two{w, t})
    case Three{+w, t}:
      cr.go(U32.is_eq(lane(w, 2n), 10), Three{w, t})
    case Four{+w, t}:
      cr.go(U32.is_eq(lane(w, 3n), 10), Four{w, t})
    case Wide{+c, t}:
      cr.go(U32.is_eq(c, 10), Wide{c, t})

def drain(out: Out, k: String) -> String:
  match out:
    case Empty{}:
      k
    case One{w, t}:
      drain(t, SCon{Chr{lane(w, 0n)}, k})
    case Two{+w, t}:
      drain(t, SCon{Chr{lane(w, 0n)}, SCon{Chr{lane(w, 1n)}, k}})
    case Three{+w, t}:
      drain(t, SCon{Chr{lane(w, 0n)}, SCon{Chr{lane(w, 1n)}, SCon{Chr{lane(w, 2n)}, k}}})
    case Four{+w, t}:
      drain(t, SCon{Chr{lane(w, 0n)}, SCon{Chr{lane(w, 1n)}, SCon{Chr{lane(w, 2n)}, SCon{Chr{lane(w, 3n)}, k}}}})
    case Wide{c, t}:
      drain(t, SCon{Chr{c}, k})

def finish(out: Out) -> String:
  drain(out, SNil{})
