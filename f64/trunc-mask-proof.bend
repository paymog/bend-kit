import Base

# Words list their least-significant bit first.
def clear(+n: Nat, k: Nat, w: Word(n)) -> Word(n):
  match n k w:
    case 0n _ WNil{}:
      WNil{}
    case 1n+p 0n WCon{b,t}:
      WCon{b,t}
    case 1n+p 1n+g WCon{b,t}:
      WCon{False{},clear(p,g,t)}

def high_mask(n: Nat, +k: Nat) -> Word(n):
  match n k:
    case 0n _:
      WNil{}
    case 1n+p 0n:
      WCon{True{},high_mask(p,0n)}
    case 1n+p 1n+g:
      WCon{False{},high_mask(p,g)}

def cons(+n: Nat, +bit: Bool, +a: Word(n), +b: Word(n), h: {a == b : Word(n)}) -> {WCon{bit,a} == WCon{bit,b} : Word(1n+n)}:
  Equal.cong(Word(n),Word(1n+n),v => WCon{bit,v},a,b,h)

def put_ones(n: Nat) -> {Word.shl.put(n,True{},high_mask(n,0n)) == high_mask(n,0n) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      cons(p,True{},Word.shl.put(p,True{},high_mask(p,0n)),high_mask(p,0n),put_ones(p))

def put_zero(n: Nat, +k: Nat) -> {Word.shl.put(n,False{},high_mask(n,k)) == high_mask(n,1n+k) : Word(n)}:
  match n k:
    case 0n _:
      {==}
    case 1n+ +p 0n:
      cons(p,False{},Word.shl.put(p,True{},high_mask(p,0n)),high_mask(p,0n),put_ones(p))
    case 1n+ +p 1n+ +g:
      cons(p,False{},Word.shl.put(p,False{},high_mask(p,g)),high_mask(p,1n+g),put_zero(p,g))

def shl_word(n: Nat, w: Word(n)) -> {Word.shl(n,w) == Word.shl.put(n,False{},w) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{b,t}:
      {==}

def shl_mask(+n: Nat, +k: Nat) -> {Word.shl(n,high_mask(n,k)) == high_mask(n,1n+k) : Word(n)}:
  Equal.trans(Word(n),Word.shl(n,high_mask(n,k)),Word.shl.put(n,False{},high_mask(n,k)),high_mask(n,1n+k),shl_word(n,high_mask(n,k)),put_zero(n,k))

def shifted_ones(k: Nat) -> {U32.shln(4294967295,k) == U32{high_mask(32n,k)} : U32}:
  match k:
    case 0n:
      {==}
    case 1n+ +g:
      Equal.trans(U32,U32.shln(4294967295,1n+g),U32{Word.shl(32n,high_mask(32n,g))},U32{high_mask(32n,1n+g)},
        Equal.cong(U32,U32,U32.shl,U32.shln(4294967295,g),U32{high_mask(32n,g)},shifted_ones(g)),
        Equal.cong(Word(32n),U32,w => U32{w},Word.shl(32n,high_mask(32n,g)),high_mask(32n,1n+g),shl_mask(32n,g)))

def and_ones(+n: Nat, w: Word(n)) -> {Word.and(n,w,high_mask(n,0n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{False{},+t}:
      cons(p,False{},Word.and(p,t,high_mask(p,0n)),t,and_ones(p,t))
    case 1n+ +p WCon{True{},+t}:
      cons(p,True{},Word.and(p,t,high_mask(p,0n)),t,and_ones(p,t))

def and_mask(+n: Nat, +k: Nat, w: Word(n)) -> {Word.and(n,w,high_mask(n,k)) == clear(n,k,w) : Word(n)}:
  match n k w:
    case 0n _ WNil{}:
      {==}
    case 1n+ +p 0n WCon{+b,+t}:
      and_ones(1n+p,WCon{b,t})
    case 1n+ +p 1n+ +g WCon{False{},+t}:
      cons(p,False{},Word.and(p,t,high_mask(p,g)),clear(p,g,t),and_mask(p,g,t))
    case 1n+ +p 1n+ +g WCon{True{},+t}:
      cons(p,False{},Word.and(p,t,high_mask(p,g)),clear(p,g,t),and_mask(p,g,t))


def raw(w: U32) -> Word(32n):
  match w:
    case U32{bits}:
      bits

def trunc_word(+k: Nat, w: U32) -> {U32.and(w,U32.shln(4294967295,k)) == U32{clear(32n,k,raw(w))} : U32}:
  match w:
    case U32{+bits}:
      Equal.trans(U32,U32.and(U32{bits},U32.shln(4294967295,k)),U32{Word.and(32n,bits,high_mask(32n,k))},U32{clear(32n,k,bits)},
        Equal.cong(U32,U32,v => U32.and(U32{bits},v),U32.shln(4294967295,k),U32{high_mask(32n,k)},shifted_ones(k)),
        Equal.cong(Word(32n),U32,v => U32{v},Word.and(32n,bits,high_mask(32n,k)),clear(32n,k,bits),and_mask(32n,k,bits)))
