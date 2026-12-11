import Base
import ../encoding/utf8-spec.bend as Utf8
import bend-kit-json@0.7.3.3/json.bend as Json

def feed(s: String, w: Json.W) -> Json.W:
  match s:
    case SNil{}: w
    case SCon{Chr{c},t}: feed(t,Json.w.put(w,c))

def feed_three(small: Bool, +c: U32, -tail: String, -w: Json.W) ->
    {feed(Utf8.point.three(small,c,tail),w) == feed(tail,Json.w.cp.of(Bool.pick(U32,small,3,4),c,w)) : Json.W}:
  match small:
    case True{}: {==}
    case False{}: {==}

def feed_two(small: Bool, +c: U32, -tail: String, -w: Json.W) ->
    {feed(Utf8.point.two(small,c,tail),w) ==
      feed(tail,Json.w.cp.of(Bool.pick(U32,small,2,Bool.pick(U32,U32.is_lt(c,65536),3,4)),c,w)) : Json.W}:
  match small:
    case True{}: {==}
    case False{}: feed_three(U32.is_lt(c,65536),c,tail,w)

def feed_point(ascii: Bool, +c: U32, -tail: String, -w: Json.W) ->
    {feed(Utf8.point(ascii,c,tail),w) ==
      feed(tail,Json.w.cp.of(Bool.pick(U32,ascii,1,Bool.pick(U32,U32.is_lt(c,2048),2,Bool.pick(U32,U32.is_lt(c,65536),3,4))),c,w)) : Json.W}:
  match ascii:
    case True{}: {==}
    case False{}: feed_two(U32.is_lt(c,2048),c,tail,w)

def feed_text(s: String, -w: Json.W) -> {feed(Utf8.encode(s),w) == Json.w.text(s,w) : Json.W}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}:
      %Equal.sym(Json.W,feed(Utf8.encode(SCon{Chr{c},t}),w),feed(Utf8.encode(t),Json.w.cp(c,w)),
        feed_point(U32.is_lt(c,128),c,Utf8.encode(t),w)) :
        {_ == Json.w.text(t,Json.w.cp(c,w)) : Json.W}
      feed_text(t,Json.w.cp(c,w))
