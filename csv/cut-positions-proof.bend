import Base
import ./roundtrip-model.bend as M
import ./quote-chunks-proof.bend as Q
import ./split-scan-proof.bend as S
import ../bytes/append-proof.bend as P

import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
def next(+i: U32) -> U32:
  U32.add(i, 1)


def positions(+m: U32, xs: List<&2, String>, +i: U32, +acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}: acc
    case Con{h, Nil{}}: acc
    case Con{h, Con{x, t}}:
      +cut = P.advance(String.length(h), i)
      positions(m, x <> t, U32.add(cut, m), cut <> acc)
def outside.one(+s: String, +tail: String, +i: U32, +acc: List<&2, U32>, h: Q.NoQuote(s)) ->
  {S.cuts(S.flags.one(s ++ tail), 1, i, 0, acc) == S.cuts(S.flags.one(tail), 1, P.advance(String.length(s), i), 0, acc) : List<&2, U32>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +rest}:
      (no, ok) = h
      %Equal.sym(Bool, U32.is_eq(c, 34), False{}, no) :
        {S.cuts(_ <> S.flags.one(rest ++ tail), 1, i, 0, acc) == S.cuts(S.flags.one(tail), 1, P.advance(String.length(rest), next(i)), 0, acc) : List<&2, U32>}
      outside.one(rest, tail, next(i), acc, ok)

def no.hit(+c: U32, +tail: String, +i: U32, +acc: List<&2, U32>, e: {U32.is_eq(c, 34) == False{} : Bool}) ->
  {S.cuts(S.flags.two(SCon{Chr{c}, tail}), 2, i, 0, acc) == S.cuts(S.flags.two(tail), 2, next(i), 0, acc) : List<&2, U32>}:
  match tail:
    case SNil{}: {==}
    case SCon{Chr{d}, u}:
      %Equal.sym(Bool, U32.is_eq(c, 34), False{}, e) :
        {S.cuts(Bool.and(_, U32.is_eq(d, 34)) <> S.flags.two(SCon{Chr{d}, u}), 2, i, 0, acc) == S.cuts(S.flags.two(SCon{Chr{d}, u}), 2, next(i), 0, acc) : List<&2, U32>}
      {==}

def outside.two(+s: String, +tail: String, +i: U32, +acc: List<&2, U32>, h: Q.NoQuote(s)) ->
  {S.cuts(S.flags.two(s ++ tail), 2, i, 0, acc) == S.cuts(S.flags.two(tail), 2, P.advance(String.length(s), i), 0, acc) : List<&2, U32>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +rest}:
      (no, ok) = h
      Equal.trans(List<&2, U32>, S.cuts(S.flags.two(s ++ tail), 2, i, 0, acc), S.cuts(S.flags.two(rest ++ tail), 2, next(i), 0, acc),
        S.cuts(S.flags.two(tail), 2, P.advance(String.length(rest), next(i)), 0, acc), no.hit(c, rest ++ tail, i, acc, no), outside.two(rest, tail, next(i), acc, ok))

def skip.one(h: Bool, +tail: List<&2, Bool>, +i: U32, +acc: List<&2, U32>) ->
  {S.cuts(h <> tail, 2, i, 1, acc) == S.cuts(tail, 2, next(i), 0, acc) : List<&2, U32>}:
  match h:
    case False{}: {==}
    case True{}: {==}

def pair(+tail: String, +i: U32, +acc: List<&2, U32>) ->
  {S.cuts(S.flags.two(SCon{Chr{34}, SCon{Chr{34}, tail}}), 2, i, 0, acc) == S.cuts(S.flags.two(tail), 2, next(next(i)), 0, i <> acc) : List<&2, U32>}:
  match tail:
    case SNil{}: {==}
    case SCon{Chr{d}, u}: skip.one(U32.is_eq(d, 34), S.flags.two(SCon{Chr{d}, u}), next(i), i <> acc)

def marker(wide: Bool) -> String:
  match wide:
    case False{}: "\""
    case True{}: "\"\""

def width(wide: Bool) -> U32:
  match wide:
    case False{}: 1
    case True{}: 2

def flags(wide: Bool, s: String) -> List<&2, Bool>:
  match wide:
    case False{}: S.flags.one(s)
    case True{}: S.flags.two(s)

def run(+wide: Bool, +s: String, +i: U32, +acc: List<&2, U32>) -> List<&2, U32>:
  S.cuts(flags(wide, s), width(wide), i, 0, acc)

def outside(wide: Bool, +s: String, +tail: String, +i: U32, +acc: List<&2, U32>, h: Q.NoQuote(s)) ->
  {run(wide, s ++ tail, i, acc) == run(wide, tail, P.advance(String.length(s), i), acc) : List<&2, U32>}:
  match wide:
    case False{}: outside.one(s, tail, i, acc, h)
    case True{}: outside.two(s, tail, i, acc, h)

def twice.inc(w: U32) -> {U32.inc(U32.inc(w)) == U32.add(w, 2) : U32}:
  match w:
    case U32{WCon{False{}, +t}}:
      %Equal.sym(Word(31n), Word.add(31n, t, L.one(31n)), Word.inc(31n, t), L.add_one_word(31n, t)) :
        {U32.inc(U32.inc(U32{WCon{False{}, t}})) == U32{WCon{False{}, _}} : U32}
      {==}
    case U32{WCon{True{}, +t}}:
      %Equal.sym(Word(31n), Word.add(31n, t, L.one(31n)), Word.inc(31n, t), L.add_one_word(31n, t)) :
        {U32.inc(U32.inc(U32{WCon{True{}, t}})) == U32{WCon{True{}, _}} : U32}
      {==}

def twice(+i: U32) -> {next(next(i)) == U32.add(i, 2) : U32}:
  %Equal.sym(U32, U32.add(next(i), 1), U32.inc(next(i)), L.u32_add_one(next(i))) :
    {_ == U32.add(i, 2) : U32}
  %Equal.sym(U32, next(i), U32.inc(i), L.u32_add_one(i)) : {U32.inc(_) == U32.add(i, 2) : U32}
  twice.inc(i)

def boundary(wide: Bool, +tail: String, +i: U32, +acc: List<&2, U32>) ->
  {run(wide, marker(wide) ++ tail, i, acc) == run(wide, tail, U32.add(i, width(wide)), i <> acc) : List<&2, U32>}:
  match wide:
    case False{}: {==}
    case True{}:
      %twice(i) : {run(True{}, SCon{Chr{34}, SCon{Chr{34}, tail}}, i, acc) == run(True{}, tail, _, i <> acc) : List<&2, U32>}
      pair(tail, i, acc)

def empty(wide: Bool, +i: U32, +acc: List<&2, U32>) -> {run(wide, SNil{}, i, acc) == acc : List<&2, U32>}:
  match wide:
    case False{}: {==}
    case True{}: {==}

def stop(+wide: Bool, +h: String, +i: U32, +acc: List<&2, U32>, ok: Q.NoQuote(h)) ->
  {run(wide, h ++ SNil{}, i, acc) == acc : List<&2, U32>}:
  +j = P.advance(String.length(h), i)
  Equal.trans(List<&2, U32>, run(wide, h ++ SNil{}, i, acc), run(wide, SNil{}, j, acc), acc, outside(wide, h, SNil{}, i, acc, ok), empty(wide, j, acc))

def compose(+wide: Bool, +h: String, +x: String, +t: List<&2, String>, +i: U32, +acc: List<&2, U32>, ok: Q.NoQuote(h),
  more: {run(wide, M.join(marker(wide), x <> t, SNil{}), U32.add(P.advance(String.length(h), i), width(wide)), P.advance(String.length(h), i) <> acc) ==
    positions(width(wide), x <> t, U32.add(P.advance(String.length(h), i), width(wide)), P.advance(String.length(h), i) <> acc) : List<&2, U32>}) ->
  {run(wide, M.join(marker(wide), h <> x <> t, SNil{}), i, acc) == positions(width(wide), h <> x <> t, i, acc) : List<&2, U32>}:
  +tail = M.join(marker(wide), x <> t, SNil{})
  +j = P.advance(String.length(h), i)
  +m = width(wide)
  +out = positions(m, x <> t, U32.add(j, m), j <> acc)
  Equal.trans(List<&2, U32>, run(wide, h ++ (marker(wide) ++ tail), i, acc), run(wide, marker(wide) ++ tail, j, acc), out,
    outside(wide, h, marker(wide) ++ tail, i, acc, ok),
    Equal.trans(List<&2, U32>, run(wide, marker(wide) ++ tail, j, acc), run(wide, tail, U32.add(j, m), j <> acc), out,
      boundary(wide, tail, j, acc), more))

def proof(+wide: Bool, +xs: List<&2, String>, +i: U32, +acc: List<&2, U32>, h: Q.AllPlain(xs)) ->
  {run(wide, M.join(marker(wide), xs, SNil{}), i, acc) == positions(width(wide), xs, i, acc) : List<&2, U32>}:
  match xs:
    case Nil{}: empty(wide, i, acc)
    case Con{+x, Nil{}}:
      (ok, end) = h
      stop(wide, x, i, acc, ok)
    case Con{+x, Con{+y, +rest}}:
      (ok, others) = h
      +j = P.advance(String.length(x), i)
      compose(wide, x, y, rest, i, acc, ok, proof(wide, y <> rest, U32.add(j, width(wide)), j <> acc, others))
