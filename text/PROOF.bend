import Base
import ./text.bend as T
import ./LAWS.bend as Laws
import ./distance-public-proof.bend as D
import ./patch-roundtrip-proof.bend as Patch
import ./patch-aligned-proof.bend as Aligned
import ./patch-apply-proof.bend as Apply
import ./patch-shape-proof.bend as Shape
import ./patch-frontier-proof.bend as Fit
import ./myers-minimality-proof.bend as Myers

def ins_before(-A: Data, b: List<&2, A>) -> {T.before(A, T.walk.ins(A, b)) == [] : List<&2, A>}:
  match b:
    case Nil{}:
      {==}
    case Con{y, t}:
      ins_before(A, t)

def ins_after(-A: Data, b: List<&2, A>) -> {T.after(A, T.walk.ins(A, b)) == b : List<&2, A>}:
  match b:
    case Nil{}:
      {==}
    case Con{+y, t}:
      Equal.cong(List<&2, A>, List<&2, A>, l => y <> l, T.after(A, T.walk.ins(A, t)), t, ins_after(A, t))

def rest_before(-A: Data, a: List<&2, A>, b: List<&2, A>) -> {T.before(A, T.walk.rest(A, a, b)) == a : List<&2, A>}:
  match a:
    case Nil{}:
      ins_before(A, b)
    case Con{+x, t}:
      Equal.cong(List<&2, A>, List<&2, A>, l => x <> l, T.before(A, T.walk.rest(A, t, b)), t, rest_before(A, t, b))

def rest_after(-A: Data, a: List<&2, A>, b: List<&2, A>) -> {T.after(A, T.walk.rest(A, a, b)) == b : List<&2, A>}:
  match a:
    case Nil{}:
      ins_after(A, b)
    case Con{x, t}:
      rest_after(A, t, b)

def Laws.walk_before(A, ms, a, b):
  match ms a b:
    case Nil{} _ _:
      rest_before(A, a, b)
    case Con{T.MSame{}, t} Con{+x, xs} Con{y, ys}:
      Equal.cong(List<&2, A>, List<&2, A>, l => x <> l, T.before(A, T.walk(A, t, xs, ys)), xs, Laws.walk_before(~A, t, xs, ys))
    case Con{T.MDel{}, t} Con{+x, xs} _:
      Equal.cong(List<&2, A>, List<&2, A>, l => x <> l, T.before(A, T.walk(A, t, xs, b)), xs, Laws.walk_before(~A, t, xs, b))
    case Con{T.MIns{}, t} _ Con{y, ys}:
      Laws.walk_before(~A, t, a, ys)
    case Con{T.MSame{}, t} Nil{} _:
      Laws.walk_before(~A, t, Nil{}, b)
    case Con{T.MSame{}, t} Con{x, xs} Nil{}:
      Laws.walk_before(~A, t, Con{x, xs}, Nil{})
    case Con{T.MDel{}, t} Nil{} _:
      Laws.walk_before(~A, t, Nil{}, b)
    case Con{T.MIns{}, t} _ Nil{}:
      Laws.walk_before(~A, t, a, Nil{})

def Laws.walk_after(A, ms, a, b):
  match ms a b:
    case Nil{} _ _:
      rest_after(A, a, b)
    case Con{T.MSame{}, t} Con{x, xs} Con{+y, ys}:
      Equal.cong(List<&2, A>, List<&2, A>, l => y <> l, T.after(A, T.walk(A, t, xs, ys)), ys, Laws.walk_after(~A, t, xs, ys))
    case Con{T.MDel{}, t} Con{x, xs} _:
      Laws.walk_after(~A, t, xs, b)
    case Con{T.MIns{}, t} _ Con{+y, ys}:
      Equal.cong(List<&2, A>, List<&2, A>, l => y <> l, T.after(A, T.walk(A, t, a, ys)), ys, Laws.walk_after(~A, t, a, ys))
    case Con{T.MSame{}, t} Nil{} _:
      Laws.walk_after(~A, t, Nil{}, b)
    case Con{T.MSame{}, t} Con{x, xs} Nil{}:
      Laws.walk_after(~A, t, Con{x, xs}, Nil{})
    case Con{T.MDel{}, t} Nil{} _:
      Laws.walk_after(~A, t, Nil{}, b)
    case Con{T.MIns{}, t} _ Nil{}:
      Laws.walk_after(~A, t, a, Nil{})

def Laws.diff_before(A, eq, a, b):
  Laws.walk_before(~A, T.moves(~A, ~eq, a, b), a, b)

def Laws.diff_after(A, eq, a, b):
  Laws.walk_after(~A, T.moves(~A, ~eq, a, b), a, b)

def push_join(c: Char, ls: List<&2, String>) -> {String.concat(T.lines.push(c, ls)) == SCon{c, String.concat(ls)} : String}:
  match ls:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

def lines_join_push(+c: Char, +t: String, step: {T.lines(SCon{c, t}) == T.lines.push(c, T.lines(t)) : List<&2, String>}, ih: {String.concat(T.lines(t)) == t : String}) -> {String.concat(T.lines(SCon{c, t})) == SCon{c, t} : String}:
  Equal.trans(String, String.concat(T.lines(SCon{c, t})), String.concat(T.lines.push(c, T.lines(t))), SCon{c, t},
    Equal.cong(List<&2, String>, String, ls => String.concat(ls), T.lines(SCon{c, t}), T.lines.push(c, T.lines(t)), step),
    Equal.trans(String, String.concat(T.lines.push(c, T.lines(t))), SCon{c, String.concat(T.lines(t))}, SCon{c, t},
      push_join(c, T.lines(t)),
      Equal.cong(String, String, u => SCon{c, u}, String.concat(T.lines(t)), t, ih)))

# Split at the first bit that differs from LF so each branch reduces.
def Laws.lines_join(s):
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{10}, +t}:
      Equal.cong(String, String, u => SCon{Chr{10}, u}, String.concat(T.lines(t)), t, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{True{}, +w}}}, +t}:
      lines_join_push(Chr{U32{WCon{True{}, w}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{False{}, +w}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{False{}, w}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{True{}, +w}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{True{}, w}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, +w}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, w}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, +w}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, w}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, +w}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, w}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))
    case SCon{Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, +w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, +t}:
      lines_join_push(Chr{U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, w}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, t, {==}, Laws.lines_join(t))

def Laws.diff_lines_after(a, b):
  +la = T.lines(a)
  +lb = T.lines(b)
  +ms = T.moves_by(~String, ~String.eq, ~T.fnv, la, lb)
  Equal.trans(String, String.concat(T.after(String, T.walk(String, ms, la, lb))), String.concat(lb), b,
    Equal.cong(List<&2, String>, String, ls => String.concat(ls), T.after(String, T.walk(String, ms, la, lb)), lb, Laws.walk_after(~String, ms, la, lb)),
    Laws.lines_join(b))

def Laws.unified_roundtrip(old_name,new_name,old,new,ctx,limit,word_limit,old_header,new_header,fit):
  +src = T.lines(old)
  +dest = T.lines(new)
  +ms = T.moves_by(~String,~String.eq,~T.fnv,src,dest)
  +es = T.diff_lines(old,new)
  +patch = T.unified(old_name,new_name,es,ctx)
  +old_edits = T.before(String,es)
  +new_edits = T.after(String,es)
  +eb = Laws.walk_before(~String,ms,src,dest)
  +ea = Laws.walk_after(~String,ms,src,dest)
  old_shape : Shape.LinesShape(old_edits) =
    (%Equal.sym(List<&2,String>,old_edits,src,eb) : Shape.LinesShape(_); Shape.lines_shape(old))
  new_shape : Shape.LinesShape(new_edits) =
    (%Equal.sym(List<&2,String>,new_edits,dest,ea) : Shape.LinesShape(_); Shape.lines_shape(new))
  room : Fit.Fit(limit,0n,old_edits) =
    (%Equal.sym(List<&2,String>,old_edits,src,eb) : Fit.Fit(limit,0n,_); fit)
  %eb : {Apply.apply(String.length(patch),patch,_) == Some{dest} : Maybe<&2,List<&2,String>>}
  %ea : {Apply.apply(String.length(patch),patch,old_edits) == Some{_} : Maybe<&2,List<&2,String>>}
  Patch.apply_edits(limit,word_limit,old_name,new_name,es,ctx,old_header,new_header,
    Shape.edit_shape(es,old_shape,new_shape),Aligned.diff_lines_aligned(old,new),room)

def Laws.myers_paper():
  {==}

def Laws.diff_same():
  {==}

def Laws.diff_final_newline():
  {==}

def Laws.lines_final_newline():
  {==}

def Laws.lines_no_final_newline():
  {==}

def Laws.distance_reflexive(s,limit,word_limit,h):
  D.reflexive(s,limit,word_limit,h)

def Laws.distance_separates(a,b,limit,word_limit,h,z):
  D.separates(a,b,limit,word_limit,h,z)

def Laws.distance_symmetric(a,b,limit,word_limit,h):
  D.symmetry(a,b,limit,word_limit,h)

def Laws.distance_triangle(a,b,c,limit,word_limit,ab,bc,ac):
  D.triangle(a,b,c,limit,word_limit,ab,bc,ac)

def Laws.distance_kitten():
  {==}

def Laws.distance_flaw():
  {==}

def Laws.distance_gumbo():
  {==}

def Laws.distance_from_empty():
  {==}

def Laws.distance_to_empty():
  {==}

def Laws.distance_code_points():
  {==}

def Laws.wrap_words():
  {==}

def Laws.wrap_long_word():
  {==}

def Laws.wrap_wide():
  {==}

def Laws.wrap_empty():
  {==}

def Laws.wrap_fits_words():
  {==}

def Laws.wrap_fits_long_word():
  {==}

def Laws.wrap_fits_wide():
  {==}

def Laws.wrap_fits_combining():
  {==}

def Laws.wrap_fits_vs16():
  {==}

def Laws.diff_chars_cost(a,b,limit,word_limit,fit):
  Myers.optimal(String.to_list(a),String.to_list(b),limit,word_limit,fit)

def Laws.diff_chars_minimal(a,b,limit,word_limit,fit,script,aligned,before,after):
  Myers.minimum(a,b,limit,word_limit,fit,script,aligned,before,after)
