import Base
import ./tar.bend as Tar
import ./frame-write-proof.bend as Frame
import ../bytes/canonical-model.bend as M
import ../bytes/decimal-proof.bend as D
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def none_gives_none(xs: List<&1, Tar.Entry>) -> {Tar.enc.go(xs, None{}) == None{} : Maybe<&1, Bytes.Bytes>}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

def no_archive(-out: Bytes.Bytes, h: {None{} == Some{out} : Maybe<&1, Bytes.Bytes>}) -> Empty:
  D.false_true(Equal.cong(Maybe<&1, Bytes.Bytes>, Bool, m => Bool.not(Maybe.is_none(&1, Bytes.Bytes, m)), None{}, Some{out}, h))

def succeeds(m: Maybe<&1, Bytes.Bytes>, xs: List<&1, Tar.Entry>, -out: Bytes.Bytes,
    h: {Tar.enc.go(xs, m) == Some{out} : Maybe<&1, Bytes.Bytes>}) -> {Maybe.is_none(&1, Bytes.Bytes, m) == False{} : Bool}:
  match m:
    case None{}:
      Empty.absurd({True{} == False{} : Bool}, no_archive(out, Equal.trans(Maybe<&1, Bytes.Bytes>, None{}, Tar.enc.go(xs, None{}), Some{out},
        Equal.sym(Maybe<&1, Bytes.Bytes>, Tar.enc.go(xs, None{}), None{}, none_gives_none(xs)), h)))
    case Some{_}: {==}

def guard(ok: Bool, -nb: Array<U32>, +nl: U32, -out: Bytes.Bytes, +tag: U32, +mode: U32, +dl: U32, -db: Array<U32>,
    h: {Maybe.is_none(&1, Bytes.Bytes, Tar.enc.ok(ok, nb, nl, out, tag, mode, dl, db)) == False{} : Bool}) -> {ok == True{} : Bool}:
  match ok:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool}, D.false_true(Equal.sym(Bool, True{}, False{}, h)))

def accepted(+nl: U32, +nb: Tree.Tree<U32>, +ol: U32, +ob: Tree.Tree<U32>, +tag: U32, +mode: U32, +dl: U32, +db: Tree.Tree<U32>, +m: Maybe<&2, U32>,
    h: {Maybe.is_none(&1, Bytes.Bytes, Tar.enc.check(tag, mode, dl, Tree.reify(U32, db), Frame.packed(ol, ob), (Frame.packed(nl, nb), m))) == False{} : Bool}) ->
    {U32.is_ne(nl, 0) == True{} : Bool} & {Maybe.is_none(&2, U32, m) == True{} : Bool} & {Tar.enc.room(ol, dl, nl, U32.is_lt(100, nl)) == True{} : Bool}:
  +a = U32.is_ne(nl, 0)
  +b = Maybe.is_none(&2, U32, m)
  +c = Tar.enc.room(ol, dl, nl, U32.is_lt(100, nl))
  +ok = guard(Bool.and(a, Bool.and(b, c)), Tree.reify(U32, nb), nl, Frame.packed(ol, ob), tag, mode, dl, Tree.reify(U32, db), h)
  +tail = M.and_right(a, Bool.and(b, c), ok)
  (M.and_left(a, Bool.and(b, c), ok), M.and_left(b, c, tail), M.and_right(b, c, tail))

def no_hit(m: Maybe<&2, U32>, h: {Maybe.is_none(&2, U32, m) == True{} : Bool}) -> {m == None{} : Maybe<&2, U32>}:
  match m:
    case None{}: {==}
    case Some{i}: Empty.absurd({Some{i} == None{} : Maybe<&2, U32>}, D.false_true(h))
