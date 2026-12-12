import Base
import ./tar.bend as Tar
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../bits/field-proof.bend as Field
import ../bytes/decimal-proof.bend as Decimal
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# Read the same words that the checksum loop sees, without mutating the tree.
def sum(f: Nat, +t: Tree.Tree<U32>, +k: U32, +a: U32) -> U32:
  match f:
    case 0n:
      a
    case 1n+p:
      sum(p, t, U32.add(k, 1), U32.add(a, Tar.wsum(Tree.read(U32, t, k))))

def sum.go(f: Nat, +t: Tree.Tree<U32>, +k: U32, +a: U32) ->
  {Tar.bsum.go(f, Array.get(U32, Tree.reify(U32, t), k), k, a) == (Tree.reify(U32, t), sum(f, t, k, a)) : Array<U32> & U32}:
  match f:
    case 0n:
      %Tree.tree_get(U32, t, k) : {Tar.bsum.go(0n, _, k, a) == (Tree.reify(U32, t), a) : Array<U32> & U32}
      {==}
    case 1n+p:
      %Tree.tree_get(U32, t, k) : {Tar.bsum.go(1n+p, _, k, a) == (Tree.reify(U32, t), sum(1n+p, t, k, a)) : Array<U32> & U32}
      sum.go(p, t, U32.add(k, 1), U32.add(a, Tar.wsum(Tree.read(U32, t, k))))

def text(s: String, +t: Tree.Tree<U32>, +j: U32) -> Tree.Tree<U32>:
  match s:
    case SNil{}:
      t
    case SCon{Chr{c}, rest}:
      text(rest, Packed.poke(t, j, c), U32.add(j, 1))

def write.text(+s: String, +t: Tree.Tree<U32>, +j: U32) ->
  {Tar.put.str(s, Tree.reify(U32, t), j) == Tree.reify(U32, text(s, t, j)) : Array<U32>}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, rest}:
      %Hub.poke(t, j, c) : {Tar.put.str(rest, _, U32.add(j, 1)) == Tree.reify(U32, text(SCon{Chr{c}, rest}, t, j)) : Array<U32>}
      write.text(rest, Packed.poke(t, j, c), U32.add(j, 1))

def oct(f: Nat, +t: Tree.Tree<U32>, +j: U32, +v: U32) -> Tree.Tree<U32>:
  match f:
    case 0n:
      t
    case 1n+p:
      oct(p, Packed.poke(t, j, U32.add(48, U32.and(v, 7))), U32.sub(j, 1), U32.shrn(v, 3n))

def write.oct(+f: Nat, +t: Tree.Tree<U32>, +j: U32, +v: U32) ->
  {Tar.oct.put(f, Tree.reify(U32, t), j, v) == Tree.reify(U32, oct(f, t, j, v)) : Array<U32>}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      +digit = U32.add(48, U32.and(v, 7))
      +next = U32.shrn(v, 3n)
      %Hub.poke(t, j, digit) : {Tar.oct.put(p, _, U32.sub(j, 1), next) == Tree.reify(U32, oct(1n+p, t, j, v)) : Array<U32>}
      write.oct(p, Packed.poke(t, j, digit), U32.sub(j, 1), next)

type Oct is Data:
  Oct{phase: U32, value: U32, ok: Bool}

def oct.step(s: Oct, +c: U32) -> Oct:
  Oct{+ph, +a, ok} = s
  +live = U32.is_ne(ph, 2)
  +dig = live && Bytes.in(48, c, 55)
  +bad = live && Bool.not(Bytes.in(48, c, 55) || (U32.is_eq(c, 32) || U32.is_eq(c, 0)))
  +over = dig && U32.is_lt(536870911, a)
  Oct{Bool.pick(U32, live, Bool.pick(U32, dig, 1, Bool.pick(U32, U32.is_eq(ph, 0) && U32.is_eq(c, 32), 0, 2)), 2),
    Bool.pick(U32, dig, ((a << 3n) .|. (c - 48) : U32), a), ok && Bool.not(bad || over)}

def oct.read(f: Nat, +t: Tree.Tree<U32>, +j: U32, s: Oct) -> Oct:
  match f:
    case 0n:
      s
    case 1n+p:
      oct.read(p, t, U32.add(j, 1), oct.step(s, Packed.peek(t, j)))

def oct.last(+t: Tree.Tree<U32>, s: Oct) -> Array<U32> & U32 & Bool:
  Oct{p, a, ok} = s
  (Tree.reify(U32, t), a, ok)

def oct.actual(+f: Nat, +t: Tree.Tree<U32>, +j: U32, s: Oct) -> Array<U32> & U32 & Bool:
  Oct{ph, a, ok} = s
  Tar.oct.go(f, Bytes.peek(Tree.reify(U32, t), j), j, ph, a, ok)

def oct.bridge(f: Nat, +t: Tree.Tree<U32>, +j: U32, +s: Oct) ->
  {oct.actual(f, t, j, s) == oct.last(t, oct.read(f, t, j, s)) : Array<U32> & U32 & Bool}:
  match f s:
    case 0n Oct{+ph, +a, +ok}:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), Hub.peek(t, j)) :
        {Tar.oct.go(0n, _, j, ph, a, ok) == (Tree.reify(U32, t), a, ok) : Array<U32> & U32 & Bool}
      {==}
    case 1n+p Oct{+ph, +a, +ok}:
      +s1 = {Oct{ph, a, ok} : Oct}
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), j), (Tree.reify(U32, t), Packed.peek(t, j)), Hub.peek(t, j)) :
        {Tar.oct.go(1n+p, _, j, ph, a, ok) == oct.last(t, oct.read(1n+p, t, j, s1)) : Array<U32> & U32 & Bool}
      oct.bridge(p, t, U32.add(j, 1), oct.step(s1, Packed.peek(t, j)))

def oct.split(+v: U32) -> {U32.or(U32.shln(U32.shrn(v, 3n), 3n), U32.and(v, 7)) == v : U32}:
  match v:
    case U32{+w}:
      +hi = Field.wshr(3n, 32n, w)
      %Field.high_field(3, U32{w}, {==}) : {U32.or(U32.shln(U32.shrn(U32{w}, 3n), 3n), _) == U32{w} : U32}
      %Equal.sym(U32, U32.shrn(U32{w}, 3n), U32{hi}, Field.shrn_word(3n, U32{w})) :
        {U32.or(U32.shln(_, 3n), U32.shrn(U32.shln(U32{w}, 29n), 29n)) == U32{w} : U32}
      %Equal.sym(U32, U32.shln(U32{hi}, 3n), U32{Field.wshl(3n, 32n, hi)}, Field.shln_word(3n, U32{hi})) :
        {U32.or(_, U32.shrn(U32.shln(U32{w}, 29n), 29n)) == U32{w} : U32}
      +lo = Field.wshl(29n, 32n, w)
      %Equal.sym(U32, U32.shln(U32{w}, 29n), U32{lo}, Field.shln_word(29n, U32{w})) :
        {U32.or(U32{Field.wshl(3n, 32n, hi)}, U32.shrn(_, 29n)) == U32{w} : U32}
      %Equal.sym(U32, U32.shrn(U32{lo}, 29n), U32{Field.wshr(29n, 32n, lo)}, Field.shrn_word(29n, U32{lo})) :
        {U32.or(U32{Field.wshl(3n, 32n, hi)}, _) == U32{w} : U32}
      Equal.cong(Word(32n), U32, x => U32{x}, Word.or(32n, Field.wshl(3n, 32n, hi), Field.wshr(29n, 32n, lo)), w,
        Field.recombine_right(32n, 3n, 29n, w, {==}))

def Digit(+d: U32) -> Type:
  {Bytes.in(48, U32.add(48, d), 55) == True{} : Bool} &
  {U32.sub(U32.add(48, d), 48) == d : U32} &
  {Bytes.b8(U32.add(48, d)) == U32.add(48, d) : U32}

def digit.of(+d: U32, +k: U32, e: {U32.to_nat(d) == U32.to_nat(k) : Nat}, h: Digit(k)) -> Digit(d):
  %Equal.sym(U32, d, k, Lemmas.u32_to_nat_inj(d, k, e)) : Digit(_)
  h

def digit.at(k: Nat, +d: U32, e: {U32.to_nat(d) == k : Nat}, bound: MNat.lt(k, 8n)) -> Digit(d):
  match k:
    case 0n:
      digit.of(d, 0, e, ({==}, {==}, {==}))
    case 1n:
      digit.of(d, 1, e, ({==}, {==}, {==}))
    case 2n:
      digit.of(d, 2, e, ({==}, {==}, {==}))
    case 3n:
      digit.of(d, 3, e, ({==}, {==}, {==}))
    case 4n:
      digit.of(d, 4, e, ({==}, {==}, {==}))
    case 5n:
      digit.of(d, 5, e, ({==}, {==}, {==}))
    case 6n:
      digit.of(d, 6, e, ({==}, {==}, {==}))
    case 7n:
      digit.of(d, 7, e, ({==}, {==}, {==}))
    case 8n+p:
      Empty.absurd(Digit(d), MNat.lt_zero(p)(bound))

def low.digit(+v: U32) -> Digit(U32.and(v, 7)):
  +d = U32.and(v, 7)
  +k = U32.to_nat(d)
  digit.at(k, d, {==}, (%Equal.sym(Nat, k, Nat.mod(U32.to_nat(v), 8n), Field.mask_mod(v, 3, {==})) : MNat.lt(_, 8n); MNat.mod_lt(U32.to_nat(v), 7n)))

def cmp.pad(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {Word.cmp(1n+n, Word.shr.pad(n, a), Word.shr.pad(n, b)) == Word.cmp(n, a, b) : Cmp}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+ +p:
      match a b:
        case WCon{+x, +xs} WCon{+y, +ys}:
          Equal.cong(Cmp, Cmp, c => Word.cmp.fin(x, y, c),
            Word.cmp(1n+p, Word.shr.pad(p, xs), Word.shr.pad(p, ys)),
            Word.cmp(p, xs, ys), cmp.pad(p, xs, ys))

def cmp.ones.fin(c: Cmp, b: Bool, h: {Cmp.is_lt(c) == False{} : Bool}) ->
  {Cmp.is_lt(Word.cmp.fin(True{}, b, c)) == False{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({Cmp.is_lt(Word.cmp.fin(True{}, b, LT{})) == False{} : Bool},
        Decimal.false_true(Equal.sym(Bool, True{}, False{}, h)))
    case EQ{}:
      match b:
        case False{}:
          {==}
        case True{}:
          {==}
    case GT{}:
      {==}

def cmp.ones(+n: Nat, b: Word(n)) -> {Cmp.is_lt(Word.cmp(n, Decimal.ones(n), b)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      match b:
        case WCon{+x, +xs}:
          cmp.ones.fin(Word.cmp(p, Decimal.ones(p), xs), x, cmp.ones(p, xs))

def high.bound(+v: U32) -> {U32.is_lt(536870911, U32.shrn(v, 3n)) == False{} : Bool}:
  match v:
    case U32{WCon{+x, WCon{+y, WCon{+z, +w}}}}:
      +a = Decimal.ones(29n)
      +b = Word.shr.pad(29n, a)
      +c = Word.shr.pad(30n, b)
      +p = Word.shr.pad(29n, w)
      +q = Word.shr.pad(30n, p)
      +v1 = {U32{WCon{x, WCon{y, WCon{z, w}}}} : U32}
      %Equal.sym(U32, U32.shrn(v1, 3n), U32{Field.wshr(3n, 32n, Field.word(v1))}, Field.shrn_word(3n, v1)) : {U32.is_lt(536870911, _) == False{} : Bool}
      %Equal.sym(Word(32n), Field.wshr(3n, 32n, Field.word(v1)), Word.shr.pad(31n, Field.wshr(2n, 31n, WCon{y, WCon{z, w}})), Field.wshr_con(2n, 31n, x, WCon{y, WCon{z, w}})) :
        {U32.is_lt(536870911, U32{_}) == False{} : Bool}
      %Equal.sym(Word(31n), Field.wshr(2n, 31n, WCon{y, WCon{z, w}}), q, Field.wshr_con(1n, 30n, y, WCon{z, w})) :
        {U32.is_lt(536870911, U32{Word.shr.pad(31n, _)}) == False{} : Bool}
      %Equal.sym(Cmp, Word.cmp(32n, Word.shr.pad(31n, c), Word.shr.pad(31n, q)), Word.cmp(31n, c, q), cmp.pad(31n, c, q)) :
        {Cmp.is_lt(_) == False{} : Bool}
      %Equal.sym(Cmp, Word.cmp(31n, c, q), Word.cmp(30n, b, p), cmp.pad(30n, b, p)) : {Cmp.is_lt(_) == False{} : Bool}
      %Equal.sym(Cmp, Word.cmp(30n, b, p), Word.cmp(29n, a, w), cmp.pad(29n, a, w)) : {Cmp.is_lt(_) == False{} : Bool}
      cmp.ones(29n, w)

def digit.step(+v: U32, +ph: U32, live: {U32.is_ne(ph, 2) == True{} : Bool},
  over: {U32.is_lt(536870911, U32.shrn(v, 3n)) == False{} : Bool},
  d: Digit(U32.and(v, 7))) ->
  {oct.step(Oct{ph, U32.shrn(v, 3n), True{}}, U32.add(48, U32.and(v, 7))) == Oct{1, v, True{}} : Oct}:
  (valid, num, byte) = d
  +c = U32.add(48, U32.and(v, 7))
  +a = U32.shrn(v, 3n)
  +b = Bool.or(U32.is_eq(c, 32), U32.is_eq(c, 0))
  %Equal.sym(Bool, U32.is_ne(ph, 2), True{}, live) :
    {Oct{Bool.pick(U32, _, Bool.pick(U32, Bool.and(_, Bytes.in(48, c, 55)), 1, Bool.pick(U32, Bool.and(U32.is_eq(ph, 0), U32.is_eq(c, 32)), 0, 2)), 2),
      Bool.pick(U32, Bool.and(_, Bytes.in(48, c, 55)), U32.or(U32.shln(a, 3n), U32.sub(c, 48)), a),
      Bool.and(True{}, Bool.not(Bool.or(Bool.and(_, Bool.not(Bool.or(Bytes.in(48, c, 55), b))), Bool.and(Bool.and(_, Bytes.in(48, c, 55)), U32.is_lt(536870911, a)))))} == Oct{1, v, True{}} : Oct}
  %Equal.sym(Bool, Bytes.in(48, c, 55), True{}, valid) :
    {Oct{Bool.pick(U32, _, 1, Bool.pick(U32, Bool.and(U32.is_eq(ph, 0), U32.is_eq(c, 32)), 0, 2)),
      Bool.pick(U32, _, U32.or(U32.shln(a, 3n), U32.sub(c, 48)), a),
      Bool.not(Bool.or(Bool.not(Bool.or(_, b)), Bool.and(_, U32.is_lt(536870911, a))))} == Oct{1, v, True{}} : Oct}
  %Equal.sym(Bool, U32.is_lt(536870911, a), False{}, over) :
    {Oct{1, U32.or(U32.shln(a, 3n), U32.sub(c, 48)), Bool.not(_)} == Oct{1, v, True{}} : Oct}
  %Equal.sym(U32, U32.sub(c, 48), U32.and(v, 7), num) :
    {Oct{1, U32.or(U32.shln(a, 3n), _), True{}} == Oct{1, v, True{}} : Oct}
  %oct.split(v) : {Oct{1, U32.or(U32.shln(a, 3n), U32.and(v, 7)), True{}} == Oct{1, _, True{}} : Oct}
  {==}

def digits(f: Nat, +v: U32, tail: List<&2, U32>) -> List<&2, U32>:
  match f:
    case 0n:
      tail
    case 1n+p:
      digits(p, U32.shrn(v, 3n), U32.add(48, U32.and(v, 7)) <> tail)

def scan(xs: List<&2, U32>, s: Oct) -> Oct:
  match xs:
    case Nil{}:
      s
    case c <> more:
      scan(more, oct.step(s, c))

def phase(f: Nat) -> U32:
  match f:
    case 0n:
      0
    case 1n+p:
      1

def open.phase(f: Nat) -> {U32.is_ne(phase(f), 2) == True{} : Bool}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

def drop.digits(f: Nat, +v: U32) -> U32:
  match f:
    case 0n:
      v
    case 1n+p:
      drop.digits(p, U32.shrn(v, 3n))

def digits.scan(f: Nat, +v: U32, +tail: List<&2, U32>, high: {drop.digits(f, v) == 0 : U32}) ->
  {scan(digits(f, v, tail), Oct{0, 0, True{}}) == scan(tail, Oct{phase(f), v, True{}}) : Oct}:
  match f:
    case 0n:
      %Equal.sym(U32, v, 0, high) : {scan(tail, Oct{0, 0, True{}}) == scan(tail, Oct{0, _, True{}}) : Oct}
      {==}
    case 1n+ +p:
      +c = U32.add(48, U32.and(v, 7))
      +a = U32.shrn(v, 3n)
      +s = {Oct{phase(p), a, True{}} : Oct}
      Equal.trans(Oct, scan(digits(p, a, c <> tail), Oct{0, 0, True{}}), scan(c <> tail, s), scan(tail, Oct{1, v, True{}}),
        digits.scan(p, a, c <> tail, high),
        Equal.cong(Oct, Oct, o => scan(tail, o), oct.step(s, c), Oct{1, v, True{}},
          digit.step(v, phase(p), open.phase(p), high.bound(v), low.digit(v))))

def drop.shift(f: Nat, +v: U32) -> {drop.digits(f, v) == U32{Field.wshr(Nat.mul(f, 3n), 32n, Field.word(v))} : U32}:
  match f:
    case 0n:
      match v:
        case U32{w}:
          {==}
    case 1n+ +p:
      +k = Nat.mul(p, 3n)
      +w = Field.word(v)
      %Equal.sym(U32, drop.digits(p, U32.shrn(v, 3n)), U32{Field.wshr(k, 32n, Field.word(U32.shrn(v, 3n)))}, drop.shift(p, U32.shrn(v, 3n))) :
        {_ == U32{Field.wshr(Nat.mul(1n+p, 3n), 32n, w)} : U32}
      %Equal.sym(Word(32n), Field.word(U32.shrn(v, 3n)), Field.wshr(3n, 32n, w), Field.word_shrn(3n, v)) :
        {U32{Field.wshr(k, 32n, _)} == U32{Field.wshr(Nat.mul(1n+p, 3n), 32n, w)} : U32}
      %Equal.sym(Word(32n), Field.wshr(k, 32n, Field.wshr(3n, 32n, w)), Field.wshr(Nat.add(k, 3n), 32n, w), Field.wshr_add(k, 3n, 32n, w)) :
        {U32{_} == U32{Field.wshr(Nat.mul(1n+p, 3n), 32n, w)} : U32}
      Equal.cong(Nat, U32, n => U32{Field.wshr(n, 32n, w)}, Nat.add(k, 3n), Nat.add(3n, k), MNat.add_comm(k, 3n))

def drop.full(+v: U32) -> {drop.digits(11n, v) == 0 : U32}:
  Equal.trans(U32, drop.digits(11n, v), U32{Field.wshr(33n, 32n, Field.word(v))}, 0,
    drop.shift(11n, v),
    Equal.cong(Word(32n), U32, w => U32{w}, Field.wshr(33n, 32n, Field.word(v)), Word.zero(32n),
      Field.wshr_large(32n, 33n, Field.word(v), {==})))

def ReadSpan(xs: List<&2, U32>, +t: Tree.Tree<U32>, +j: U32) -> Type:
  match xs:
    case Nil{}:
      Unit
    case c <> cs:
      {Packed.peek(t, j) == c : U32} & ReadSpan(cs, t, U32.add(j, 1))

def span.len(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case c <> cs:
      1n+span.len(cs)

def read.scan(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +j: U32, +s: Oct, reads: ReadSpan(xs, t, j)) ->
  {oct.read(span.len(xs), t, j, s) == scan(xs, s) : Oct}:
  match xs:
    case Nil{}:
      {==}
    case +c <> +cs:
      (head, rest) = reads
      %Equal.sym(U32, Packed.peek(t, j), c, head) :
        {oct.read(span.len(cs), t, U32.add(j, 1), oct.step(s, _)) == scan(c <> cs, s) : Oct}
      read.scan(cs, t, U32.add(j, 1), oct.step(s, c), rest)

def size.read(+t: Tree.Tree<U32>, +j: U32, +v: U32, reads: ReadSpan(digits(11n, v, 0 <> Nil{}), t, j)) ->
  {Tar.oct(Tree.reify(U32, t), j, 12) == (Tree.reify(U32, t), v, True{}) : Array<U32> & U32 & Bool}:
  +s = {Oct{0, 0, True{}} : Oct}
  +xs = digits(11n, v, 0 <> Nil{})
  +r = oct.read(12n, t, j, s)
  %Equal.sym(Array<U32> & U32 & Bool, oct.actual(12n, t, j, s), oct.last(t, r), oct.bridge(12n, t, j, s)) :
    {_ == (Tree.reify(U32, t), v, True{}) : Array<U32> & U32 & Bool}
  %Equal.sym(Oct, r, scan(xs, s), read.scan(xs, t, j, s, reads)) :
    {oct.last(t, _) == (Tree.reify(U32, t), v, True{}) : Array<U32> & U32 & Bool}
  %Equal.sym(Oct, scan(xs, s), scan(0 <> Nil{}, Oct{1, v, True{}}), digits.scan(11n, v, 0 <> Nil{}, drop.full(v))) :
    {oct.last(t, _) == (Tree.reify(U32, t), v, True{}) : Array<U32> & U32 & Bool}
  {==}

def digit.byte(+v: U32, d: Digit(U32.and(v, 7))) ->
  {Bytes.b8(U32.add(48, U32.and(v, 7))) == U32.add(48, U32.and(v, 7)) : U32}:
  (valid, num, byte) = d
  byte
