import Base
import ./tar.bend as Tar
import ./checksum-accept-proof.bend as Check
import ./header-proof.bend as H
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def chars(s: String) -> List<&2, U32>:
  match s:
    case SNil{}: Nil{}
    case SCon{Chr{b}, tail}: b <> chars(tail)

def matches(s: String, +t: Tree.Tree<U32>, +p: U32, h: H.ReadSpan(chars(s), t, p)) -> {Hub.find_match(s, t, p) == True{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+b}, +tail}:
      (head, rest) = h
      %Equal.sym(U32, Packed.peek(t, p), b, head) : {Bool.and(U32.is_eq(_, b), Hub.find_match(tail, t, U32.add(p, 1))) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(b, b), True{}, Check.reflex(b)) : {Bool.and(_, Hub.find_match(tail, t, U32.add(p, 1))) == True{} : Bool}
      matches(tail, t, U32.add(p, 1), rest)

def path(+len: U32, +t: Tree.Tree<U32>, +p: U32, bytes: H.ReadSpan(chars("path="), t, p)) ->
    {Tar.pr.key(Bytes.Bytes{len, Tree.reify(U32, t)}, p) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{Tar.PPath{}}) : Bytes.Bytes & Maybe<&2, Tar.PKey>}:
  %Equal.sym(Array<U32> & Bool, Bytes.at(Tree.reify(U32, t), "path=", p), (Tree.reify(U32, t), Hub.find_match("path=", t, p)), Hub.find_match_bridge("path=", t, p)) :
    {Tar.pr.key.path(p, len, _) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{Tar.PPath{}}) : Bytes.Bytes & Maybe<&2, Tar.PKey>}
  %Equal.sym(Bool, Hub.find_match("path=", t, p), True{}, matches("path=", t, p, bytes)) :
    {Tar.pr.key.path(p, len, (Tree.reify(U32, t), _)) == (Bytes.Bytes{len, Tree.reify(U32, t)}, Some{Tar.PPath{}}) : Bytes.Bytes & Maybe<&2, Tar.PKey>}
  {==}
