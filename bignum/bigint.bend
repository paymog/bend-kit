# Arbitrary-precision signed integers: add, sub, mul, divmod, pow, modpow, gcd and decimal text.
import Base

# A magnitude is a list of base-10^4 limbs in U32, least significant first,
# with no zero limb on top. Base 10^4 keeps every limb product and its carries
# below 2^32, and makes decimal show and read linear. Zero is never negative.
type BigInt is Data:
  BigInt{neg: Bool, mag: List<&2, U32>}

# A match cannot scrutinize a computed Bool, so each branch is a closure.
def Mag.if(-A: Type, c: Bool, t: Unit -> A, e: Unit -> A) -> A:
  match c:
    case True{}:
      t(Unit{})
    case False{}:
      e(Unit{})

def Mag.lone(z: Bool, x: U32) -> List<&2, U32>:
  match z:
    case True{}:
      Nil{}
    case False{}:
      Con{x, Nil{}}

# x + r * 10^4, dropping a zero limb on top.
def Mag.cons(+x: U32, r: List<&2, U32>) -> List<&2, U32>:
  match r:
    case Nil{}:
      Mag.lone(U32.is_zero(x), x)
    case s:
      Con{x, s}

def Mag.norm(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      Mag.cons(x, Mag.norm(t))

def Mag.len(xs: List<&2, U32>) -> Nat:
  List.length(&2, U32, xs)

def Mag.at(xs: List<&2, U32>, i: Nat) -> U32:
  Maybe.default(&2, U32, List.get(&2, U32, xs, i), 0)

def Mag.top(xs: List<&2, U32>) -> U32:
  Maybe.default(&2, U32, List.last(&2, U32, xs), 0)

def Mag.odd(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, t}:
      U32.is_eq(U32.and(x, 1), 1)

# The limbs are 0 or 1 in z: z says the carry c is 0, so a stays as is.
def Mag.inc(a: List<&2, U32>, z: Bool, +c: U32) -> List<&2, U32>:
  match a z:
    case s True{}:
      s
    case Nil{} False{}:
      Con{c, Nil{}}
    case Con{x, xs} False{}:
      +t = (x + c : U32)
      +k = (t / 10000 : U32)
      Con{(t % 10000 : U32), Mag.inc(xs, U32.is_zero(k), k)}

def Mag.add(a: List<&2, U32>, b: List<&2, U32>, +c: U32) -> List<&2, U32>:
  match a b:
    case Con{x, xs} Con{y, ys}:
      +t = (x + y + c : U32)
      Con{(t % 10000 : U32), Mag.add(xs, ys, (t / 10000 : U32))}
    case Nil{} s:
      Mag.inc(s, U32.is_zero(c), c)
    case s Nil{}:
      Mag.inc(s, U32.is_zero(c), c)

# a - w for the borrow w; z says w is 0. Leaves zero limbs on top.
def Mag.dec(a: List<&2, U32>, z: Bool, +w: U32) -> List<&2, U32>:
  match a z:
    case s True{}:
      s
    case Nil{} False{}:
      Nil{}
    case Con{x, xs} False{}:
      +t = (x + 10000 - w : U32)
      +k = (1 - t / 10000 : U32)
      Con{(t % 10000 : U32), Mag.dec(xs, U32.is_zero(k), k)}

# a - b - w for a >= b + w. Leaves zero limbs on top: callers norm.
def Mag.sub(a: List<&2, U32>, b: List<&2, U32>, +w: U32) -> List<&2, U32>:
  match a b:
    case Con{x, xs} Con{y, ys}:
      +t = (x + 10000 - y - w : U32)
      Con{(t % 10000 : U32), Mag.sub(xs, ys, (1 - t / 10000 : U32))}
    case s Nil{}:
      Mag.dec(s, U32.is_zero(w), w)
    case Nil{} s:
      Nil{}

def Mag.then(hi: Cmp, lo: Cmp) -> Cmp:
  match hi:
    case EQ{}:
      lo
    case LT{}:
      LT{}
    case GT{}:
      GT{}

# Both canonical, so the longer one is larger.
def Mag.cmp(a: List<&2, U32>, b: List<&2, U32>) -> Cmp:
  match a b:
    case Con{x, xs} Con{y, ys}:
      Mag.then(Mag.cmp(xs, ys), U32.cmp(x, y))
    case Nil{} Nil{}:
      EQ{}
    case Nil{} Con{y, ys}:
      LT{}
    case Con{x, xs} Nil{}:
      GT{}

# a * m + c for m, c below 10^4.
def Mag.mul1(a: List<&2, U32>, +m: U32, +c: U32) -> List<&2, U32>:
  match a:
    case Nil{}:
      Mag.lone(U32.is_zero(c), c)
    case Con{x, xs}:
      +t = (x * m + c : U32)
      Con{(t % 10000 : U32), Mag.mul1(xs, m, (t / 10000 : U32))}

def Mag.scale.go(z: Bool, a: List<&2, U32>, m: U32) -> List<&2, U32>:
  match z:
    case True{}: Nil{}
    case False{}: Mag.mul1(a, m, 0)

def Mag.scale(a: List<&2, U32>, +m: U32) -> List<&2, U32>:
  Mag.scale.go(U32.is_zero(m), a, m)

def Mag.school.put(p: List<&2, U32>, r: List<&2, U32>) -> List<&2, U32>:
  match p:
    case Nil{}:
      Mag.cons(0, r)
    case Con{h, t}:
      Mag.cons(h, Mag.add(t, r, 0))

# Fuse add(mul1(a,m,c), b, w) without materializing the scaled row.
# Separate carries keep both steps identical to their standalone versions.
def Mag.row(a: List<&2, U32>, b: List<&2, U32>, +m: U32, +c: U32, +w: U32) -> List<&2, U32>:
  match a b:
    case Nil{} s:
      Mag.add(Mag.lone(U32.is_zero(c), c), s, w)
    case Con{x, xs} Nil{}:
      Mag.add(Mag.mul1(Con{x, xs}, m, c), Nil{}, w)
    case Con{x, xs} Con{y, ys}:
      +p = (x * m + c : U32)
      +s = (p % 10000 + y + w : U32)
      Con{(s % 10000 : U32), Mag.row(xs, ys, m, (p / 10000 : U32), (s / 10000 : U32))}

def Mag.row.put(z: Bool, b: List<&2, U32>, +m: U32, r: List<&2, U32>) -> List<&2, U32>:
  match z b:
    case True{} s: Mag.cons(0, r)
    case False{} Nil{}: Mag.school.put(Mag.mul1(Nil{}, m, 0), r)
    case False{} Con{x, xs}:
      +p = (x * m + 0 : U32)
      Mag.cons((p % 10000 : U32), Mag.row(xs, r, m, (p / 10000 : U32), 0))

def Mag.school(a: List<&2, U32>, +b: List<&2, U32>) -> List<&2, U32>:
  match a:
    case Nil{}:
      Nil{}
    case Con{+x, t}:
      Mag.row.put(U32.is_zero(x), b, x, Mag.school(t, b))

def Mag.load(xs: List<&2,U32>, a: Array<U32>, +i: U32) -> Array<U32>:
  match xs:
    case Nil{}: a
    case x <> t:
      a[i] <- x
      Mag.load(t,a,U32.inc(i))

def Mag.emit(n: Nat, +i: U32, ax: Array<U32> & U32) -> List<&2,U32>:
  match n:
    case 0n: Nil{}
    case 1n+p:
      (a,x) = ax
      +j = U32.inc(i)
      Mag.cons(x,Mag.emit(p,j,a[j]))

def Mag.mac(n: Nat, bx: Array<U32> & U32, ry: Array<U32> & U32, +m: U32, +i: U32, +j: U32, +c: U32) -> Array<U32> & Array<U32>:
  match n:
    case 0n:
      (b,_) = bx
      (r,_) = ry
      r[j] <- c
      (b,r)
    case 1n+p:
      (b,x) = bx
      (r,y) = ry
      +t = (x * m + y + c : U32)
      r[j] <- (t % 10000 : U32)
      +u = U32.inc(i)
      +v = U32.inc(j)
      Mag.mac(p,b[u],r[v],m,u,v,(t / 10000 : U32))

def Mag.rows(n: Nat, +k: Nat, ax: Array<U32> & U32, br: Array<U32> & Array<U32>, +i: U32) -> Array<U32>:
  match n:
    case 0n:
      (_,r) = br
      r
    case 1n+p:
      (a,x) = ax
      (b,r) = br
      +j = U32.inc(i)
      Mag.rows(p,k,a[j],Mag.mac(k,b[0],r[i],x,0,i,0),j)

def Mag.product(+d: Nat, +n: Nat, +k: Nat, a: List<&2,U32>, b: List<&2,U32>) -> List<&2,U32>:
  aa = Mag.load(a,[0 : U32^d],0)
  bb = Mag.load(b,[0 : U32^d],0)
  r = Mag.rows(n,k,aa[0],(bb,[0 : U32^d]),0)
  Mag.emit(Nat.add(n,k),0,r[0])

def Mag.leaf.go(fit: Bool, n: Nat, k: Nat, a: List<&2,U32>, b: List<&2,U32>) -> List<&2,U32>:
  match fit:
    case True{}: Mag.product(8n,n,k,a,b)
    case False{}: Mag.school(a,b)

def Mag.leaf(+a: List<&2,U32>, +b: List<&2,U32>) -> List<&2,U32>:
  +n = Mag.len(a)
  +k = Mag.len(b)
  Mag.leaf.go(Bool.and(Nat.is_lt(4n,Nat.add(n,k)),Nat.is_lt(Nat.add(n,k),256n)),n,k,a,b)

def Mag.zeros(n: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      xs
    case 1n+p:
      Con{0, Mag.zeros(p, xs)}

# xs * 10^(4 n).
def Mag.shift(xs: List<&2, U32>, n: Nat) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case s:
      Mag.zeros(n, s)

def Mag.lo(xs: List<&2, U32>, k: Nat) -> List<&2, U32>:
  Mag.norm(List.take(&2, U32, xs, k))

# z0 + (s - z0 - z2) B^k + z2 B^2k, with B = 10^(4 k).
def Mag.kara(+k: Nat, +z0: List<&2, U32>, +z2: List<&2, U32>,
  s: List<&2, U32>) -> List<&2, U32>:
  +mid = Mag.norm(Mag.sub(Mag.norm(Mag.sub(s, z0, 0)), z2, 0))
  Mag.add(z0, Mag.shift(Mag.add(mid, Mag.shift(z2, k), 0), k), 0)

def Mag.kmul.cut(a: List<&2, U32>, b: List<&2, U32>) -> Nat:
  Nat.div(Nat.min(Mag.len(a), Mag.len(b)), 2n)

# Use Karatsuba from 112 limbs per side; smaller leaves use one array per operand.
def Mag.kmul.go(+f: Nat, +k: Nat, +a: List<&2, U32>, +b: List<&2, U32>) -> List<&2, U32>:
  match f:
    case 0n:
      Mag.leaf(a, b)
    case 1n+p:
      Mag.if(List<&2, U32>, Nat.is_lt(k, 56n), u => Mag.leaf(a, b), u =>
        +a0 = Mag.lo(a, k)
        +a1 = List.drop(&2, U32, a, k)
        +b0 = Mag.lo(b, k)
        +b1 = List.drop(&2, U32, b, k)
        +aa = Mag.add(a0, a1, 0)
        +bb = Mag.add(b0, b1, 0)
        Mag.kara(k, Mag.kmul.go(p, Mag.kmul.cut(a0, b0), a0, b0),
          Mag.kmul.go(p, Mag.kmul.cut(a1, b1), a1, b1),
          Mag.kmul.go(p, Mag.kmul.cut(aa, bb), aa, bb)))

def Mag.kmul(+f: Nat, +a: List<&2, U32>, +b: List<&2, U32>) -> List<&2, U32>:
  Mag.kmul.go(f, Mag.kmul.cut(a, b), a, b)

def Mag.mul(+a: List<&2, U32>, +b: List<&2, U32>) -> List<&2, U32>:
  +k = Mag.kmul.cut(a, b)
  Mag.kmul.go(1n+Nat.min(k, 31n), k, a, b)

# Short division of a big-endian list by d below 10^4 with remainder rem:
# the quotient comes out little-endian, with zero limbs on top.
def Mag.dsmall(xs: List<&2, U32>, +d: U32, +rem: U32, acc: List<&2, U32>) ->
  List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{x, t}:
      +v = (rem * 10000 + x : U32)
      Mag.dsmall(t, d, (v % d : U32), Con{(v / d : U32), acc})

def Mag.half(+xs: List<&2, U32>) -> List<&2, U32>:
  Mag.norm(Mag.dsmall(List.reverse(&2, U32, xs), 2, 0, Nil{}))

# Subtract and strip leading zeroes as the recursion returns.
def Mag.diff(a: List<&2, U32>, b: List<&2, U32>, +w: U32) -> List<&2, U32>:
  match a b:
    case Con{x, xs} Con{y, ys}:
      +t = (x + 10000 - y - w : U32)
      Mag.cons((t % 10000 : U32), Mag.diff(xs, ys, (1 - t / 10000 : U32)))
    case s Nil{}: Mag.norm(Mag.dec(s, U32.is_zero(w), w))
    case Nil{} s: Nil{}

# Knuth's Algorithm D step D6: the estimate d is at most 2 over the true
# quotient digit, so f = 3 steps of p - bn always settle it.
def Mag.fix.go(f: Nat, over: Bool, d: U32, p: List<&2, U32>, +r: List<&2, U32>,
  +bn: List<&2, U32>, q: List<&2, U32>) -> List<&2, U32> & List<&2, U32>:
  match f over:
    case 0n _:
      (Con{d, q}, Mag.diff(r, p, 0))
    case 1n+g False{}:
      (Con{d, q}, Mag.diff(r, p, 0))
    case 1n+g True{}:
      +next = Mag.norm(Mag.sub(p, bn, 0))
      Mag.fix.go(g, Cmp.is_gt(Mag.cmp(next, r)), (d - 1 : U32), next, r, bn, q)

def Mag.fix(f: Nat, d: U32, +p: List<&2, U32>, +r: List<&2, U32>,
  bn: List<&2, U32>, q: List<&2, U32>) -> List<&2, U32> & List<&2, U32>:
  Mag.fix.go(f, Cmp.is_gt(Mag.cmp(p, r)), d, p, r, bn, q)

# Walk the common prefix once for the two limbs of the numerator.
def Mag.window(xs: List<&2, U32>, hi: Nat, lo: Nat) -> U32:
  match xs hi lo:
    case Nil{} _ _: (0 * 10000 + 0 : U32)
    case Con{+x, t} 0n k: (x * 10000 + Mag.at(Con{x, t}, k) : U32)
    case Con{x, t} 1n+i 0n: (Mag.at(t, i) * 10000 + x : U32)
    case Con{x, t} 1n+i 1n+j: Mag.window(t, i, j)

# One quotient digit: bring limb x down into r, estimate from r's top two
# limbs over bn's top limb vt, and correct.
def Mag.step(x: U32, +bn: List<&2, U32>, +n: Nat, +n1: Nat, +vt: U32,
  qr: List<&2, U32> & List<&2, U32>) -> List<&2, U32> & List<&2, U32>:
  (q, r) = qr
  +r2 = Mag.cons(x, r)
  +d = U32.min((Mag.window(r2, n, n1) / vt : U32), 9999)
  Mag.fix(3n, d, Mag.scale(bn, d), r2, bn, q)

# Long division over the dividend's limbs, most significant first. Quotient
# digits are consed, so the quotient comes out little-endian.
def Mag.long(xs: List<&2, U32>, +bn: List<&2, U32>, +n: Nat, +n1: Nat,
  +vt: U32, qr: List<&2, U32> & List<&2, U32>) ->
  List<&2, U32> & List<&2, U32>:
  match xs:
    case Nil{}:
      qr
    case Con{x, t}:
      Mag.long(t, bn, n, n1, vt, Mag.step(x, bn, n, n1, vt, qr))

def Mag.divmod.fin(+f: U32, qr: List<&2, U32> & List<&2, U32>) ->
  List<&2, U32> & List<&2, U32>:
  (q, r) = qr
  (Mag.norm(q), Mag.norm(Mag.dsmall(List.reverse(&2, U32, r), f, 0, Nil{})))

# Bias by one radix squared to keep each partial difference unsigned.
def Mag.submul(n: Nat, ax: Array<U32> & U32, by: Array<U32> & U32, +i: U32, +j: U32, +m: U32, c: U32) -> Array<U32> & Array<U32> & U32:
  match n:
    case 0n:
      (a,x) = ax
      (b,_) = by
      (a,b,(x - c : U32))
    case 1n+p:
      (a,x) = ax
      (b,y) = by
      +t = (x + 100000000 - y * m - c : U32)
      a[i] <- (t % 10000 : U32)
      +u = (i + 1 : U32)
      +v = (j + 1 : U32)
      Mag.submul(p,a[u],b[v],u,v,m,(10000 - t / 10000 : U32))

def Mag.addback(n: Nat,ax: Array<U32> & U32,by: Array<U32> & U32,+i: U32,+j: U32,c: U32) -> Array<U32> & Array<U32> & U32:
  match n:
    case 0n:
      (a,_) = ax
      (b,_) = by
      (a,b,c)
    case 1n+p:
      (a,x) = ax
      (b,y) = by
      +t = (x + y + c : U32)
      a[i] <- (t % 10000 : U32)
      +u = (i + 1 : U32)
      +v = (j + 1 : U32)
      Mag.addback(p,a[u],b[v],u,v,(t / 10000 : U32))

def Mag.checked(c: U32,ab: Array<U32> & Array<U32> & U32) -> Array<U32> & Array<U32> & U32 & Bool:
  (a,b,h) = ab
  +t = (h + c : U32)
  (a,b,t,U32.is_zero(t))

# Add the divisor back while the high word is negative.
def Mag.adjust(f: Nat,+n: Nat,+i: U32,m: U32,ab: Array<U32> & Array<U32> & U32 & Bool) -> Array<U32> & Array<U32> & U32:
  match f:
    case 0n:
      (a,b,_,_) = ab
      (a,b,m)
    case 1n+p:
      (a,b,t,ok) = ab
      match ok:
        case True{}: (a,b,m)
        case False{}: Mag.adjust(p,n,i,(m - 1 : U32),Mag.checked(t,Mag.addback(n,a[i],b[0],i,0,0)))

def Mag.trial2(+n: Nat,+v: U32,+i: U32,b: Array<U32>,x: U32,ay: Array<U32> & U32) -> Array<U32> & Array<U32> & U32:
  (a,y) = ay
  +m = U32.min(((x * 10000 + y) / v : U32),9999)
  Mag.adjust(3n,n,i,m,Mag.checked(0,Mag.submul(n,a[i],b[0],i,0,m,0)))

def Mag.trial(+n: Nat,+v: U32,+i: U32,j: U32,b: Array<U32>,ax: Array<U32> & U32) -> Array<U32> & Array<U32> & U32:
  (a,x) = ax
  Mag.trial2(n,v,i,b,x,a[(j - 1 : U32)])

def Mag.quot(f: Nat,+n: Nat,+v: U32,+i: U32,+j: U32,q: List<&2,U32>,ab: Array<U32> & Array<U32> & U32) -> List<&2,U32> & List<&2,U32>:
  match f:
    case 0n:
      (a,_,m) = ab
      (Mag.norm(m <> q),Mag.emit(n,0,a[0]))
    case 1n+p:
      (a,b,m) = ab
      +k = (i - 1 : U32)
      +l = (j - 1 : U32)
      Mag.quot(p,n,v,k,l,m <> q,Mag.trial(n,v,k,l,b,a[l]))

def Mag.candidate(+a: List<&2,U32>, +b: List<&2,U32>, +n: Nat, v: U32) -> List<&2,U32> & List<&2,U32>:
  +l : Nat = 1n+Mag.len(a)
  +f = Nat.sub(l,n)
  Mag.quot(f,n,v,U32.from_nat(f),U32.from_nat(l),Nil{},(Mag.load(a,[0 : U32^8n],0),Mag.load(b,[0 : U32^8n],0),0))

def Mag.in_base(xs: List<&2,U32>) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> t: Bool.and(U32.is_lt(x,10000),Mag.in_base(t))

def Mag.same(xs: List<&2,U32>, ys: List<&2,U32>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case x <> t y <> u: Bool.and(U32.is_eq(x,y),Mag.same(t,u))
    case Nil{} y <> u: False{}
    case x <> t Nil{}: False{}

def Mag.accept(a: List<&2,U32>, +b: List<&2,U32>, +q: List<&2,U32>, +r: List<&2,U32>) -> Bool:
  Bool.and(Bool.and(Mag.in_base(q),Mag.in_base(r)),
    Bool.and(Cmp.is_lt(Mag.cmp(r,b)),Mag.same(Mag.add(r,Mag.mul(q,b),0),a)))

def Mag.choose(ok: Bool, a: List<&2,U32>, b: List<&2,U32>, n: Nat, k: Nat, v: U32,
  q: List<&2,U32>, r: List<&2,U32>) -> List<&2,U32> & List<&2,U32>:
  match ok:
    case True{}: (q,r)
    case False{}: Mag.long(List.reverse(&2,U32,a),b,n,k,v,(Nil{},Nil{}))

def Mag.verify(+a: List<&2,U32>, +b: List<&2,U32>, n: Nat, k: Nat, v: U32,
  pair: List<&2,U32> & List<&2,U32>) -> List<&2,U32> & List<&2,U32>:
  (+q,+s) = pair
  +r = Mag.norm(s)
  Mag.choose(Mag.accept(a,b,q,r),a,b,n,k,v,q,r)

def Mag.solve.go(fit: Bool, +a: List<&2,U32>, +b: List<&2,U32>, +n: Nat, k: Nat, +v: U32) -> List<&2,U32> & List<&2,U32>:
  match fit:
    case False{}: Mag.choose(False{},a,b,n,k,v,Nil{},Nil{})
    case True{}: Mag.verify(a,b,n,k,v,Mag.candidate(a,b,n,v))

def Mag.fits(+l: Nat, +n: Nat) -> Bool:
  Bool.and(Bool.and(Nat.is_lt(0n,n),Nat.is_lt(n,256n)),Bool.and(Nat.is_lt(5n,l),Nat.is_lt(l,256n)))

def Mag.solve(+a: List<&2,U32>, b: List<&2,U32>, +n: Nat, k: Nat, v: U32) -> List<&2,U32> & List<&2,U32>:
  Mag.solve.go(Mag.fits(Mag.len(a),n),a,b,n,k,v)

# a / b and a % b for b above 0. Both scale by f so that b's top limb is at
# least 10^4 / 2 (Knuth D1), and the remainder scales back.
def Mag.divmod(a: List<&2, U32>, +b: List<&2, U32>) ->
  List<&2, U32> & List<&2, U32>:
  +f = (10000 / (Mag.top(b) + 1) : U32)
  +bn = Mag.mul1(b, f, 0)
  +n = Mag.len(bn)
  Mag.divmod.fin(f,Mag.solve(Mag.mul1(a,f,0),bn,n,Nat.sub(n,1n),Mag.top(bn)))

def Mag.snd(qr: List<&2, U32> & List<&2, U32>) -> List<&2, U32>:
  (q, r) = qr
  r

def Mag.rem(a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  Mag.snd(Mag.divmod(a, b))

# b^e * acc by squaring; e <= f, and e halves as f counts down.
def Mag.pow(+f: Nat, +b: List<&2, U32>, +e: Nat, +acc: List<&2, U32>) ->
  List<&2, U32>:
  match f:
    case 0n:
      acc
    case 1n+g:
      +h = Nat.div(e, 2n)
      +acc2 = Mag.if(List<&2, U32>, Nat.is_eq(Nat.mod(e, 2n), 1n),
        u => Mag.mul(acc, b), u => acc)
      Mag.if(List<&2, U32>, Nat.is_eq(h, 0n), u => acc2,
        u => Mag.pow(g, Mag.mul(b, b), h, acc2))

# b^e * acc mod m, with b and acc below m. f counts e's bits: 14 per limb,
# since 10^4 < 2^14.
def Mag.modpow(+f: Nat, +b: List<&2, U32>, +e: List<&2, U32>,
  +acc: List<&2, U32>, +m: List<&2, U32>) -> List<&2, U32>:
  match f:
    case 0n:
      acc
    case 1n+g:
      +h = Mag.half(e)
      +acc2 = Mag.if(List<&2, U32>, Mag.odd(e),
        u => Mag.rem(Mag.mul(acc, b), m), u => acc)
      Mag.if(List<&2, U32>, List.is_empty(&2, U32, h), u => acc2,
        u => Mag.modpow(g, Mag.rem(Mag.mul(b, b), m), h, acc2, m))

# Euclid. Lame: under 5 steps per decimal digit of the smaller, so f from
# 20 per limb of both never runs out.
def Mag.gcd(+f: Nat, +a: List<&2, U32>, +b: List<&2, U32>) -> List<&2, U32>:
  match f:
    case 0n:
      a
    case 1n+g:
      Mag.if(List<&2, U32>, List.is_empty(&2, U32, b), u => a,
        u => Mag.gcd(g, b, Mag.rem(a, b)))

def Mag.dig(d: U32) -> Char:
  Chr{(48 + d : U32)}

def Mag.d4(+x: U32, acc: String) -> String:
  SCon{Mag.dig((x / 1000 : U32)), SCon{Mag.dig(((x / 100) % 10 : U32)),
    SCon{Mag.dig(((x / 10) % 10 : U32)), SCon{Mag.dig((x % 10 : U32)), acc}}}}

def Mag.top.show(z: Bool, x: U32, acc: String) -> String:
  match z:
    case True{}: SCon{'0',acc}
    case False{}: U32.show.go(10n,x,acc)

# The top limb unpadded, every lower limb as four digits.
def Mag.show(xs: List<&2, U32>, acc: String) -> String:
  match xs:
    case Nil{}:
      acc
    case Con{+x, Nil{}}:
      Mag.top.show(U32.is_zero(x),x,acc)
    case Con{x, t}:
      Mag.show(t, Mag.d4(x, acc))

# The digit values of s, last first, and whether every char was a digit.
def Mag.digits(s: String, ok: Bool, acc: List<&2, U32>) ->
  Bool & List<&2, U32>:
  match s:
    case SNil{}:
      (ok, acc)
    case SCon{Chr{c}, t}:
      +d = (c - 48 : U32)
      Mag.digits(t, Bool.and(ok, U32.is_lt(d, 10)), Con{d, acc})

# Digits, least significant first, four to a limb.
def Mag.group(ds: List<&2, U32>) -> List<&2, U32>:
  match ds:
    case Con{a, Con{b, Con{c, Con{d, t}}}}:
      Con{(a + 10 * b + 100 * c + 1000 * d : U32), Mag.group(t)}
    case Con{a, Con{b, Con{c, Nil{}}}}:
      Con{(a + 10 * b + 100 * c : U32), Nil{}}
    case Con{a, Con{b, Nil{}}}:
      Con{(a + 10 * b : U32), Nil{}}
    case Con{a, Nil{}}:
      Con{a, Nil{}}
    case Nil{}:
      Nil{}

# Complete groups are held backwards until the final one gives the alignment.
type Mag.Quads is Data:
  End{}
  Quad{a: U32, b: U32, c: U32, d: U32, tail: Mag.Quads}

def Mag.four(a: U32, b: U32, c: U32, d: U32) -> U32:
  (a + 10 * b + 100 * c + 1000 * d : U32)

def Mag.unpack0(q: Mag.Quads) -> List<&2, U32>:
  match q:
    case End{}: Mag.group(Nil{})
    case Quad{a,b,c,d,t}: Mag.four(a,b,c,d) <> Mag.unpack0(t)

def Mag.unpack1(q: Mag.Quads, x: U32) -> List<&2, U32>:
  match q:
    case End{}: Mag.group(x <> Nil{})
    case Quad{a,b,c,d,t}: Mag.four(x,a,b,c) <> Mag.unpack1(t,d)

def Mag.unpack2(q: Mag.Quads, x: U32, y: U32) -> List<&2, U32>:
  match q:
    case End{}: Mag.group(x <> y <> Nil{})
    case Quad{a,b,c,d,t}: Mag.four(x,y,a,b) <> Mag.unpack2(t,c,d)

def Mag.unpack3(q: Mag.Quads, x: U32, y: U32, z: U32) -> List<&2, U32>:
  match q:
    case End{}: Mag.group(x <> y <> z <> Nil{})
    case Quad{a,b,c,d,t}: Mag.four(x,y,z,a) <> Mag.unpack3(t,b,c,d)

def Mag.scan(s: String, ok: Bool, acc: Mag.Quads) -> Bool & List<&2,U32>:
  match s:
    case SCon{Chr{a},SCon{Chr{b},SCon{Chr{c},SCon{Chr{d},t}}}}:
      +w = (a - 48 : U32)
      +x = (b - 48 : U32)
      +y = (c - 48 : U32)
      +z = (d - 48 : U32)
      v = Bool.and(Bool.and(Bool.and(Bool.and(ok,U32.is_lt(w,10)),U32.is_lt(x,10)),U32.is_lt(y,10)),U32.is_lt(z,10))
      Mag.scan(t,v,Quad{z,y,x,w,acc})
    case SCon{Chr{a},SCon{Chr{b},SCon{Chr{c},SNil{}}}}:
      +w = (a - 48 : U32)
      +x = (b - 48 : U32)
      +y = (c - 48 : U32)
      (Bool.and(Bool.and(Bool.and(ok,U32.is_lt(w,10)),U32.is_lt(x,10)),U32.is_lt(y,10)),Mag.unpack3(acc,y,x,w))
    case SCon{Chr{a},SCon{Chr{b},SNil{}}}:
      +w = (a - 48 : U32)
      +x = (b - 48 : U32)
      (Bool.and(Bool.and(ok,U32.is_lt(w,10)),U32.is_lt(x,10)),Mag.unpack2(acc,x,w))
    case SCon{Chr{a},SNil{}}:
      +w = (a - 48 : U32)
      (Bool.and(ok,U32.is_lt(w,10)),Mag.unpack1(acc,w))
    case SNil{}: (ok,Mag.unpack0(acc))

def BigInt.mk(neg: Bool, m: List<&2, U32>) -> BigInt:
  match m:
    case Nil{}:
      BigInt{False{}, Nil{}}
    case s:
      BigInt{neg, s}

def BigInt.zero() -> BigInt:
  BigInt{False{}, Nil{}}

def BigInt.one() -> BigInt:
  BigInt{False{}, Con{1, Nil{}}}

def BigInt.from_u32(+x: U32) -> BigInt:
  BigInt{False{}, Mag.norm(Con{(x % 10000 : U32),
    Con{((x / 10000) % 10000 : U32), Con{(x / 100000000 : U32), Nil{}}}})}

def BigInt.neg(x: BigInt) -> BigInt:
  match x:
    case BigInt{s, m}:
      BigInt.mk(Bool.not(s), m)

def BigInt.abs(x: BigInt) -> BigInt:
  match x:
    case BigInt{s, m}:
      BigInt{False{}, m}

def BigInt.is_zero(x: BigInt) -> Bool:
  match x:
    case BigInt{s, m}:
      List.is_empty(&2, U32, m)

def BigInt.cmp(a: BigInt, b: BigInt) -> Cmp:
  match a b:
    case BigInt{False{}, x} BigInt{False{}, y}:
      Mag.cmp(x, y)
    case BigInt{True{}, x} BigInt{True{}, y}:
      Mag.cmp(y, x)
    case BigInt{False{}, x} BigInt{True{}, y}:
      GT{}
    case BigInt{True{}, x} BigInt{False{}, y}:
      LT{}

# Signs differ: the larger magnitude keeps its sign.
def BigInt.add.mixed(c: Cmp, +sa: Bool, x: List<&2, U32>, y: List<&2, U32>) ->
  BigInt:
  match c:
    case LT{}:
      BigInt.mk(Bool.not(sa), Mag.norm(Mag.sub(y, x, 0)))
    case EQ{}:
      BigInt.zero()
    case GT{}:
      BigInt.mk(sa, Mag.norm(Mag.sub(x, y, 0)))

def BigInt.add.go(diff: Bool, sa: Bool, +x: List<&2, U32>,
  +y: List<&2, U32>) -> BigInt:
  match diff:
    case True{}:
      BigInt.add.mixed(Mag.cmp(x, y), sa, x, y)
    case False{}:
      BigInt{sa, Mag.add(x, y, 0)}

def BigInt.add(a: BigInt, b: BigInt) -> BigInt:
  match a b:
    case BigInt{+sa, x} BigInt{sb, y}:
      BigInt.add.go(Bool.xor(sa, sb), sa, x, y)

def BigInt.sub(a: BigInt, b: BigInt) -> BigInt:
  BigInt.add(a, BigInt.neg(b))

def BigInt.mul(a: BigInt, b: BigInt) -> BigInt:
  match a b:
    case BigInt{sa, x} BigInt{sb, y}:
      BigInt.mk(Bool.xor(sa, sb), Mag.mul(x, y))

def BigInt.divmod.fin(+sa: Bool, sb: Bool,
  qr: List<&2, U32> & List<&2, U32>) -> BigInt & BigInt:
  (q, r) = qr
  (BigInt.mk(Bool.xor(sa, sb), q), BigInt.mk(sa, r))

# Truncates toward zero: the remainder takes the dividend's sign.
def BigInt.divmod(a: BigInt, b: BigInt) -> Maybe<&1, BigInt & BigInt>:
  match a b:
    case BigInt{sa, x} BigInt{sb, Nil{}}:
      None{}
    case BigInt{sa, x} BigInt{sb, y}:
      Some{BigInt.divmod.fin(sa, sb, Mag.divmod(x, y))}

def BigInt.pow(b: BigInt, +e: Nat) -> BigInt:
  match b:
    case BigInt{s, x}:
      BigInt.mk(Bool.and(s, Nat.is_eq(Nat.mod(e, 2n), 1n)),
        Mag.pow(e, x, e, Con{1, Nil{}}))

# The base's residue in [0, m).
def Mag.base(neg: Bool, +r: List<&2, U32>, +m: List<&2, U32>) ->
  List<&2, U32>:
  match neg:
    case True{}:
      Mag.if(List<&2, U32>, List.is_empty(&2, U32, r), u => r,
        u => Mag.norm(Mag.sub(m, r, 0)))
    case False{}:
      r

def BigInt.modpow.go(neg_e: Bool, sb: Bool, x: List<&2, U32>,
  +y: List<&2, U32>, +m: List<&2, U32>) -> Maybe<&2, BigInt>:
  match neg_e:
    case True{}:
      None{}
    case False{}:
      Some{BigInt{False{}, Mag.modpow(Nat.mul(Mag.len(y), 14n),
        Mag.base(sb, Mag.rem(x, m), m), y, Mag.rem(Con{1, Nil{}}, m), m)}}

# b^e mod |m| in [0, |m|). None for m = 0 or e < 0.
def BigInt.modpow(b: BigInt, e: BigInt, m: BigInt) -> Maybe<&2, BigInt>:
  match b e m:
    case BigInt{sb, x} BigInt{se, y} BigInt{sm, Nil{}}:
      None{}
    case BigInt{sb, x} BigInt{se, y} BigInt{sm, z}:
      BigInt.modpow.go(se, sb, x, y, z)

# Never negative; gcd(0, 0) is 0.
def BigInt.gcd(a: BigInt, b: BigInt) -> BigInt:
  match a b:
    case BigInt{sa, +x} BigInt{sb, +y}:
      BigInt{False{}, Mag.gcd(
        Nat.add(Nat.mul(Nat.add(Mag.len(x), Mag.len(y)), 20n), 2n), x, y)}

def BigInt.show(x: BigInt) -> String:
  match x:
    case BigInt{s, Nil{}}:
      "0"
    case BigInt{True{}, m}:
      SCon{'-', Mag.show(m, SNil{})}
    case BigInt{False{}, m}:
      Mag.show(m, SNil{})

def BigInt.read.limbs(neg: Bool, r: Bool & List<&2, U32>) -> Maybe<&2, BigInt>:
  (ok, ds) = r
  match ok ds:
    case True{} Nil{}:
      None{}
    case True{} s:
      Some{BigInt.mk(neg, Mag.norm(s))}
    case False{} s:
      None{}

def BigInt.read.raw(neg: Bool, s: String) -> Maybe<&2, BigInt>:
  BigInt.read.limbs(neg, Mag.scan(s, True{}, End{}))

# An optional '-' and at least one ASCII digit; leading zeros are fine.
def BigInt.read(s: String) -> Maybe<&2, BigInt>:
  match s:
    case SCon{'-', t}:
      BigInt.read.raw(True{}, t)
    case t:
      BigInt.read.raw(False{}, t)
