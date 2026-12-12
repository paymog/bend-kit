import Base
import ./archive-copy-proof.bend as A
import ./archive-entries-proof.bend as Entry
import ./archive-entry-canonical-proof.bend as Canon
import ./archive-frame-prefix-proof.bend as Prefix
import ./archive-grow-proof.bend as G
import ./archive-replay-proof.bend as Replay
import ./archive-replay-steps-proof.bend as Steps
import ./archive-writer-proof.bend as Writer
import ./tar.bend as Tar
import ../bytes/decimal-proof.bend as D
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def len(b: Writer.Buffer) -> U32:
  match b:
    case Writer.Buf{+n, _}: n

def tree(b: Writer.Buffer) -> Tree.Tree<U32>:
  match b:
    case Writer.Buf{_, t}: t

def content(+b: Writer.Buffer) -> String:
  A.content(len(b), tree(b))

def blocks(+b: Writer.Buffer) -> Nat:
  U32.to_nat(U32.shrn(len(b), 9n))

def result(+es: List<&2, Entry.Entry>, +acc: List<&2, Entry.Entry>) -> List<&1, Tar.Entry>:
  List.reverse.go(&1, Tar.Entry, Entry.entries(acc), Entry.entries(es))

def Good(+o: Writer.Buffer, +cap: U32) -> Type:
  {G.Canon(len(o), tree(o)) == True{} : Bool} &
  (&q: Nat -> {U32.to_nat(len(o)) == Nat.mul(q, 512n) : Nat} &
    N.le(Nat.add(U32.to_nat(len(o)), 1024n), U32.to_nat(cap)))

def Room(+fin: Writer.Buffer, +limit: Nat) -> Data:
  N.lt(Nat.add(U32.to_nat(len(fin)), 3n), limit)

def View(+es: List<&2, Entry.Entry>, +acc: List<&2, Entry.Entry>, +start: Writer.Buffer, +fin: Writer.Buffer) -> Type:
  {G.Canon(len(fin), tree(fin)) == True{} : Bool} & Room(fin, L.pow2(32n)) & Prefix.Prefix(content(start), content(fin)) &
  (&f: Nat -> N.le(Nat.add(blocks(start), f), blocks(fin)) &
     Replay.Replay(f, len(fin), tree(fin), len(start), Steps.blank(), Entry.entries(acc), result(es, acc)))

def Next(+e: Entry.Entry, +from: Writer.Buffer, +to: Writer.Buffer) -> Type:
  Good(to, 4294967295) &
  (@+tail: List<&2, Entry.Entry> -> @+acc: List<&2, Entry.Entry> -> @+fin: Writer.Buffer -> View(tail, Con{e, acc}, to, fin) ->
    View(Con{e, tail}, acc, from, fin))

def no_result(+fin: Writer.Buffer, h: {None{} == Some{fin} : Maybe<&2, Writer.Buffer>}) -> Empty:
  D.false_true(Equal.cong(Maybe<&2, Writer.Buffer>, Bool, m => Bool.not(Maybe.is_none(&2, Writer.Buffer, m)), None{}, Some{fin}, h))

def unbox(m: Maybe<&2, Writer.Buffer>, +default: Writer.Buffer) -> Writer.Buffer:
  match m:
    case None{}: default
    case Some{v}: v

def some_value(+x: Writer.Buffer, +y: Writer.Buffer, eq: {Some{x} == Some{y} : Maybe<&2, Writer.Buffer>}) -> {x == y : Writer.Buffer}:
  Equal.cong(Maybe<&2, Writer.Buffer>, Writer.Buffer, m => unbox(m, x), Some{x}, Some{y}, eq)

def continue(+tail: List<&2, Entry.Entry>, +e: Entry.Entry, +acc: List<&2, Entry.Entry>, +from: Writer.Buffer, +to: Writer.Buffer, +fin: Writer.Buffer,
    nx: Next(e, from, to), recurse: Good(to, 4294967295) -> View(tail, Con{e, acc}, to, fin)) -> View(Con{e, tail}, acc, from, fin):
  (ready, back) = nx
  back(tail, acc, fin, recurse(ready))

def run_none(es: List<&2, Entry.Entry>) -> {Writer.run(es, None{}) == None{} : Maybe<&2, Writer.Buffer>}:
  match es:
    case Nil{}: {==}
    case Con{_, _}: {==}

def advance(m: Maybe<&2, Writer.Buffer>, +tail: List<&2, Entry.Entry>, +e: Entry.Entry, +acc: List<&2, Entry.Entry>, +from: Writer.Buffer, +fin: Writer.Buffer,
    before: Good(from, 4294967295), +was: {Writer.write(len(from), tree(from), e) == m : Maybe<&2, Writer.Buffer>}, after: {Writer.run(tail, m) == Some{fin} : Maybe<&2, Writer.Buffer>},
    hop: (@+b: Writer.Buffer -> Good(from, 4294967295) -> {Writer.write(len(from), tree(from), e) == Some{b} : Maybe<&2, Writer.Buffer>} -> Next(e, from, b)),
    rec: (@+b: Writer.Buffer -> Good(b, 4294967295) -> {Writer.run(tail, Some{b}) == Some{fin} : Maybe<&2, Writer.Buffer>} -> View(tail, Con{e, acc}, b, fin))) ->
    View(Con{e, tail}, acc, from, fin):
  match m:
    case None{}:
      Empty.absurd(View(Con{e, tail}, acc, from, fin), no_result(fin,
        Equal.trans(Maybe<&2, Writer.Buffer>, None{}, Writer.run(tail, None{}), Some{fin},
          Equal.sym(Maybe<&2, Writer.Buffer>, Writer.run(tail, None{}), None{}, run_none(tail)), after)))
    case Some{+b}:
      continue(tail, e, acc, from, b, fin, hop(b, before, was), proof => rec(b, proof, after))

def end_run(b: Writer.Buffer) ->
    {Writer.run(Nil{}, Some{b}) == Some{Writer.end(len(b), tree(b))} : Maybe<&2, Writer.Buffer>}:
  match b:
    case Writer.Buf{_, _}: {==}

def entry_run(b: Writer.Buffer, +e: Entry.Entry, +tail: List<&2, Entry.Entry>) ->
    {Writer.run(Con{e, tail}, Some{b}) == Writer.run(tail, Writer.write(len(b), tree(b), e)) : Maybe<&2, Writer.Buffer>}:
  match b:
    case Writer.Buf{_, _}: {==}

def Hop() -> Type:
  @+e: Entry.Entry -> @+src: Writer.Buffer -> @+dst: Writer.Buffer -> Canon.entry(Entry.entry(e)) -> Good(src, 4294967295) ->
    {Writer.write(len(src), tree(src), e) == Some{dst} : Maybe<&2, Writer.Buffer>} -> Next(e, src, dst)

def go(~done: (@+fin: Writer.Buffer -> @+b: Writer.Buffer -> @+acc2: List<&2, Entry.Entry> -> Good(b, 4294967295) -> {Writer.end(len(b), tree(b)) == fin : Writer.Buffer} -> View(Nil{}, acc2, b, fin)),
    ~hop: Hop(),
    es: List<&2, Entry.Entry>, +acc: List<&2, Entry.Entry>, +from: Writer.Buffer, +fin: Writer.Buffer,
    cs: Canon.snapshot(es), good: Good(from, 4294967295), eq: {Writer.run(es, Some{from}) == Some{fin} : Maybe<&2, Writer.Buffer>}) -> View(es, acc, from, fin):
  match es:
    case Nil{}:
      end_eq : {Some{Writer.end(len(from), tree(from))} == Some{fin} : Maybe<&2, Writer.Buffer>} =
        (%end_run(from) : {_ == Some{fin} : Maybe<&2, Writer.Buffer>}; eq)
      done(fin, from, acc, good, some_value(Writer.end(len(from), tree(from)), fin, end_eq))
    case Con{+e, +tail}:
      (one, rest) = cs
      +next = Writer.write(len(from), tree(from), e)
      next_eq : {Writer.run(tail, next) == Some{fin} : Maybe<&2, Writer.Buffer>} =
        (%entry_run(from, e, tail) : {_ == Some{fin} : Maybe<&2, Writer.Buffer>}; eq)
      advance(next, tail, e, acc, from, fin, good, {==}, next_eq,
        b => h => v => hop(e, from, b, one, h, v), b => h => v => go(~done, ~hop, tail, Con{e, acc}, b, fin, rest, h, v))
