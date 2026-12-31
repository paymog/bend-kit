import Base
import bend-kit-encoding@0.6.4.0/encoding.bend as Enc
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N


def gather(n: Nat, r: Array<U32> & U32, -s: String, h: {String.is_empty(s) == False{} : Bool}) ->
  {String.is_empty(Enc.gather(n, r, s)) == False{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+ +p:
      (a, +c) = r
      gather(p, Array.get(U32, a, Enc.last_index(p)), SCon{Chr{c}, s}, {==})

def chunks(xs: List<&1, Array<U32>>, -s: String, h: {String.is_empty(s) == False{} : Bool}) ->
  {String.is_empty(Enc.finish.go(xs, s)) == False{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{a, t}:
      chunks(t, Enc.gather(256n, Array.get(U32, a, 255), s), gather(256n, Array.get(U32, a, 255), s, h))

def written(+n: Nat, r: Array<U32> & U32, xs: List<&1, Array<U32>>) ->
  {String.is_empty(Enc.finish.go(xs, Enc.gather(1n+n, r, SNil{}))) == False{} : Bool}:
  (a, +c) = r
  chunks(xs, Enc.gather(n, Array.get(U32, a, Enc.last_index(n)), SCon{Chr{c}, SNil{}}),
    gather(n, Array.get(U32, a, Enc.last_index(n)), SCon{Chr{c}, SNil{}}, {==}))

def add.if(full: Bool, a: Array<U32>, +n: Nat, xs: List<&1, Array<U32>>, +c: U32) ->
  {String.is_empty(Enc.finish(Enc.add.if(full, a, n, xs, c))) == False{} : Bool}:
  match full:
    case True{}:
      written(0n, Array.get(U32, Array.set(U32, Array.new(U32, 8n, 0), 0, c), 0), a <> xs)
    case False{}:
      written(n, Array.get(U32, Array.set(U32, a, U32.from_nat(n), c), U32.from_nat(n)), xs)

def add(out: Enc.Points, c: U32) -> {String.is_empty(Enc.finish(Enc.add(out, c))) == False{} : Bool}:
  Enc.Points{a, +n, xs} = out
  add.if(Nat.is_eq(n, 256n), a, n, xs, c)

def lead.multi(small: Bool, mid: Bool, out: Enc.Points) ->
  {String.is_empty(Enc.utf8.finish.if(U32.is_eq(Bool.pick(U32, small, 1, Bool.pick(U32, mid, 2, 3)), 0), out)) == False{} : Bool}:
  match small mid:
    case True{} _:
      add(out, 65533)
    case False{} True{}:
      add(out, 65533)
    case False{} False{}:
      add(out, 65533)

def high(bad: Bool, +b: U32, out: Enc.Points) ->
  {String.is_empty(Enc.utf8.finish(Enc.utf8.lead.high(b, out, bad))) == False{} : Bool}:
  match bad:
    case True{}:
      add(out, 65533)
    case False{}:
      lead.multi(U32.is_lt(b, 224), U32.is_lt(b, 240), out)

def lead(ascii: Bool, +b: U32, out: Enc.Points) ->
  {String.is_empty(Enc.utf8.finish(Enc.utf8.lead(b, out, ascii))) == False{} : Bool}:
  match ascii:
    case True{}:
      add(out, b)
    case False{}:
      high(Bool.or(U32.is_lt(b, 194), U32.is_lt(244, b)), b, out)

def pred(+n: U32, +p: Nat, +h: {U32.to_nat(n) == 1n+p : Nat}) -> {U32.to_nat(U32.sub(n, 1)) == p : Nat}:
  +le : N.le(1n, U32.to_nat(n)) = (%Equal.sym(Nat, U32.to_nat(n), 1n+p, h) : N.le(1n, _); N.zero_le(p))
  %Equal.sym(Nat, U32.to_nat(U32.sub(n, 1)), Nat.sub(U32.to_nat(n), 1n), L.u32_sub_nat(n, 1, le)) : {_ == p : Nat}
  %Equal.sym(Nat, U32.to_nat(n), 1n+p, h) : {Nat.sub(_, 1n) == p : Nat}
  Equal.trans(Nat, Nat.sub(1n+p, 1n), Nat.sub(p, 0n), p, N.succ_sub_succ(p, 0n), N.sub_zero(p))

def done(+n: U32, +p: Nat, +h: {U32.to_nat(n) == p : Nat}) -> {U32.is_eq(U32.sub(n, 1), 0) == U32.is_eq(n, 1) : Bool}:
  match p:
    case 0n:
      %Equal.sym(U32, n, 0, L.u32_to_nat_inj(n, 0, h)) : {U32.is_eq(U32.sub(_, 1), 0) == U32.is_eq(_, 1) : Bool}
      {==}
    case 1n+ +q:
      %Equal.sym(Bool, U32.is_eq(U32.sub(n, 1), 0), Nat.is_eq(U32.to_nat(U32.sub(n, 1)), 0n), L.u32_is_eq_nat(U32.sub(n, 1), 0)) : {_ == U32.is_eq(n, 1) : Bool}
      %Equal.sym(Nat, U32.to_nat(U32.sub(n, 1)), q, pred(n, q, h)) : {Nat.is_eq(_, 0n) == U32.is_eq(n, 1) : Bool}
      %Equal.sym(Bool, U32.is_eq(n, 1), Nat.is_eq(U32.to_nat(n), 1n), L.u32_is_eq_nat(n, 1)) : {Nat.is_eq(q, 0n) == _ : Bool}
      %Equal.sym(Nat, U32.to_nat(n), 1n+q, h) : {Nat.is_eq(q, 0n) == Nat.is_eq(_, 1n) : Bool}
      {==}

def more(last: Bool, +n: U32, cp: U32, out: Enc.Points, eq: {U32.is_eq(U32.sub(n, 1), 0) == last : Bool}) ->
  {String.is_empty(Enc.utf8.finish(Enc.utf8.more(U32.sub(n, 1), cp, out, last))) == False{} : Bool}:
  match last:
    case True{}:
      add(out, cp)
    case False{}:
      %Equal.sym(Bool, U32.is_eq(U32.sub(n, 1), 0), False{}, eq) : {String.is_empty(Enc.utf8.finish.if(_, out)) == False{} : Bool}
      add(out, 65533)

def continuation(ok: Bool, +b: U32, +n: U32, cp: U32, out: Enc.Points) ->
  {String.is_empty(Enc.utf8.finish(Enc.utf8.cont.in(n, cp, b, out, ok))) == False{} : Bool}:
  match ok:
    case True{}:
      more(U32.is_eq(n, 1), n, (cp * 64 + U32.and(b, 63) : U32), out, done(n, U32.to_nat(n), {==}))
    case False{}:
      lead(U32.is_lt(b, 128), b, Enc.utf8.bad(out))

def step(idle: Bool, +b: U32, n: U32, lo: U32, hi: U32, cp: U32, out: Enc.Points) ->
  {String.is_empty(Enc.utf8.finish(Enc.utf8.step.if(n, lo, hi, cp, b, out, idle))) == False{} : Bool}:
  match idle:
    case True{}:
      lead(U32.is_lt(b, 128), b, out)
    case False{}:
      continuation(Bool.and(U32.is_le(lo, b), U32.is_le(b, hi)), b, n, cp, out)

def finish(r: Array<U32> & U32, +i: U32, st: Enc.Utf8, +b: U32) ->
  {String.is_empty(Enc.utf8.decode.go(0n, r, i, Enc.utf8.step.st(st, b))) == False{} : Bool}:
  (a, v) = r
  Enc.Utf8{+need, lo, hi, cp, out} = st
  step(U32.is_eq(need, 0), b, need, lo, hi, cp, out)

# The last byte emits a point, or leaves an incomplete sequence that finishes as U+FFFD.
def positive(n: Nat, r: Array<U32> & U32, +i: U32, st: Enc.Utf8) ->
  {String.is_empty(Enc.utf8.decode.go(1n+n, r, i, st)) == False{} : Bool}:
  match n:
    case 0n:
      (a, +b) = r
      finish(Bytes.peek(a, (i + 1 : U32)), (i + 1 : U32), st, b)
    case 1n+p:
      (a, b) = r
      positive(p, Bytes.peek(a, (i + 1 : U32)), (i + 1 : U32), Enc.utf8.step.st(st, b))

def go(n: Nat, r: Array<U32> & U32) ->
  {String.is_empty(Enc.utf8.decode.go(n, r, 0, Enc.Utf8{0, 128, 191, 0, Enc.Points{Array.new(U32, 8n, 0), 0n, Nil{}}})) == Nat.is_eq(n, 0n) : Bool}:
  match n:
    case 0n:
      (a, b) = r
      {==}
    case 1n+p:
      positive(p, r, 0, Enc.Utf8{0, 128, 191, 0, Enc.Points{Array.new(U32, 8n, 0), 0n, Nil{}}})

def empty(+n: U32, a: Array<U32>) -> {String.is_empty(Enc.utf8.decode(Bytes.Bytes{n, a})) == U32.is_eq(n, 0) : Bool}:
  %Equal.sym(Bool, U32.is_eq(n, 0), Nat.is_eq(U32.to_nat(n), 0n), L.u32_is_eq_nat(n, 0)) : {String.is_empty(Enc.utf8.decode(Bytes.Bytes{n, a})) == _ : Bool}
  go(U32.to_nat(n), Bytes.peek(a, 0))
