import Base
import ./tar.bend as Tar
import ./cursor-source-proof.bend as C
import ./terminator-proof.bend as End
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def Replay(+count: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, -pax: Tar.Pax, -acc: List<&1, Tar.Entry>, -out: List<&1, Tar.Entry>) -> Type:
  match count:
    case 0n:
      {pax == Tar.Pax{None{}, None{}} : Tar.Pax} &
      {Tar.step(C.cursor(n, t, p, 0, n), Tar.Pax{None{}, None{}}, acc) ==
        (C.cursor(n, t, U32.add(U32.add(p, 512), 512), 0, n), Tar.SOk{List.reverse(&1, Tar.Entry, acc)}) : Bytes.Cursor & Tar.St} &
      {List.reverse(&1, Tar.Entry, acc) == out : List<&1, Tar.Entry>}
    case 1n+k:
      &next: U32 -> &next_pax: Tar.Pax -> &next_acc: List<&1, Tar.Entry> ->
      {Tar.step(C.cursor(n, t, p, 0, n), pax, acc) ==
        (C.cursor(n, t, next, 0, n), Tar.SHead{next_pax, next_acc}) : Bytes.Cursor & Tar.St} &
      Replay(k, n, t, next, next_pax, next_acc, out)

def run(+n: U32, +t: Tree.Tree<U32>, +excess: Nat, +count: Nat, +p: U32, -pax: Tar.Pax, -acc: List<&1, Tar.Entry>, -out: List<&1, Tar.Entry>,
    trace: Replay(count, n, t, p, pax, acc, out)) ->
    {Tar.run(Nat.add(count, 2n+excess), (C.cursor(n, t, p, 0, n), Tar.SHead{pax, acc})) == Some{out} : Maybe<&1, List<&1, Tar.Entry>>}:
  match count:
    case 0n:
      (blank, finish, ordered) = trace
      %Equal.sym(Tar.Pax, pax, Tar.Pax{None{}, None{}}, blank) :
        {Tar.run(2n+excess, (C.cursor(n, t, p, 0, n), Tar.SHead{_, acc})) == Some{out} : Maybe<&1, List<&1, Tar.Entry>>}
      %ordered : {Tar.run(2n+excess, (C.cursor(n, t, p, 0, n), Tar.SHead{Tar.Pax{None{}, None{}}, acc})) == Some{_} : Maybe<&1, List<&1, Tar.Entry>>}
      End.finish(excess, n, t, p, 0, acc, finish)
    case 1n+ +rest_count:
      (+next, next_pax, next_acc, read, rest) = trace
      %Equal.sym(Bytes.Cursor & Tar.St, Tar.step(C.cursor(n, t, p, 0, n), pax, acc),
        (C.cursor(n, t, next, 0, n), Tar.SHead{next_pax, next_acc}), read) :
        {Tar.run(Nat.add(rest_count, 2n+excess), _) == Some{out} : Maybe<&1, List<&1, Tar.Entry>>}
      run(n, t, excess, rest_count, next, next_pax, next_acc, out, rest)

def decode(+n: U32, +t: Tree.Tree<U32>, +excess: Nat, +count: Nat, -out: List<&1, Tar.Entry>,
    fuel: {U32.to_nat(U32.add(U32.shrn(n, 9n), 2)) == Nat.add(count, 2n+excess) : Nat},
    trace: Replay(count, n, t, 0, Tar.Pax{None{}, None{}}, Nil{}, out)) ->
    {Tar.decode(Bytes.Bytes{n, Tree.reify(U32, t)}) == Some{out} : Maybe<&1, List<&1, Tar.Entry>>}:
  %Equal.sym(Nat, U32.to_nat(U32.add(U32.shrn(n, 9n), 2)), Nat.add(count, 2n+excess), fuel) :
    {Tar.run(_, (C.cursor(n, t, 0, 0, n), Tar.SHead{Tar.Pax{None{}, None{}}, Nil{}})) == Some{out} : Maybe<&1, List<&1, Tar.Entry>>}
  run(n, t, excess, count, 0, Tar.Pax{None{}, None{}}, Nil{}, out, trace)
