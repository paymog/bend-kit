import Base
import ./netip.bend as Netip
import ./show-hex-proof.bend as H
import ./show-string-proof.bend as S

def Kids(+sep: Char, gs: List<&2, U32>) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{+h, t}:
      +Sigma<S.Clean(sep, Netip.hex.group(h)), _ => Kids(sep, t)>

def Ready(gs: List<&2, U32>) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{+h, t}:
      +Sigma<H.Text(h, Netip.hex.group(h)), _ => Ready(t)>

def fields(gs: List<&2, U32>) -> List<&2, String>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Netip.hex.group(h) <> fields(t)

def dot() -> Char:
  Chr{46}

def colon() -> Char:
  Chr{58}

def slash() -> Char:
  Chr{47}

def rest(gs: List<&2, U32>) -> String:
  match gs:
    case Nil{}:
      SNil{}
    case Con{h, t}:
      SCon{colon(), Netip.hex.group(h) ++ rest(t)}

def plain(gs: List<&2, U32>) -> String:
  match gs:
    case Nil{}:
      SNil{}
    case Con{h, t}:
      Netip.hex.group(h) ++ rest(t)

def before(gs: List<&2, U32>, last: String) -> String:
  match gs:
    case Nil{}:
      last
    case Con{h, t}:
      Netip.hex.group(h) ++ SCon{colon(), before(t, last)}

def gap(pre: List<&2, U32>, post: List<&2, U32>) -> String:
  match pre:
    case Nil{}:
      SCon{colon(), SCon{colon(), plain(post)}}
    case Con{h, t}:
      before(h <> t, SCon{colon(), plain(post)})

def clean.slash(+gs: List<&2, U32>, h: Ready(gs)) -> Kids(slash(), gs):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (tx, rest) = h
      (rd, dot, slash, colon) = tx
      (slash, clean.slash(t, rest))

def clean.colon(+gs: List<&2, U32>, h: Ready(gs)) -> Kids(colon(), gs):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (tx, rest) = h
      (rd, dot, slash, colon) = tx
      (colon, clean.colon(t, rest))

def clean.rest(+gs: List<&2, U32>, h: Kids(slash(), gs)) -> S.Clean(slash(), rest(gs)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (head, tail) = h
      ({==}, S.append.clean(slash(), Netip.hex.group(x), rest(t), head, clean.rest(t, tail)))

def clean.plain(+gs: List<&2, U32>, h: Kids(slash(), gs)) -> S.Clean(slash(), plain(gs)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (head, tail) = h
      S.append.clean(slash(), Netip.hex.group(x), rest(t), head, clean.rest(t, tail))

def clean.before(+gs: List<&2, U32>, +s: String, h: Kids(slash(), gs), c: S.Clean(slash(), s)) -> S.Clean(slash(), before(gs, s)):
  match gs:
    case Nil{}:
      c
    case Con{+x, +t}:
      (head, tail) = h
      S.append.clean(slash(), Netip.hex.group(x), SCon{colon(), before(t, s)}, head, ({==}, clean.before(t, s, tail, c)))

def clean.gap(+pre: List<&2, U32>, +post: List<&2, U32>, h: Ready(pre), p: Ready(post)) -> S.Clean(slash(), gap(pre, post)):
  match pre:
    case Nil{}:
      ({==}, {==}, clean.plain(post, clean.slash(post, p)))
    case Con{+x, +t}:
      clean.before(x <> t, SCon{colon(), plain(post)}, clean.slash(x <> t, h), ({==}, clean.plain(post, clean.slash(post, p))))

def split.plain.go(+tail: List<&2, U32>, +h: U32, c: S.Clean(colon(), Netip.hex.group(h)), r: Kids(colon(), tail)) ->
  {String.split(plain(h <> tail), colon()) == fields(h <> tail) : List<&2, String>}:
  match tail:
    case Nil{}:
      +x = Netip.hex.group(h)
      %Equal.sym(String, x ++ SNil{}, x, S.append.nil(x)) : {String.split(_, colon()) == [x] : List<&2, String>}
      S.split.one(colon(), x, c)
    case Con{+x, +t}:
      (head, other) = r
      S.split.field(colon(), Netip.hex.group(h), plain(x <> t), fields(x <> t), c, {==}, split.plain.go(t, x, head, other))

def parts(gs: List<&2, U32>) -> List<&2, String>:
  match gs:
    case Nil{}:
      [SNil{}]
    case Con{h, t}:
      fields(h <> t)

def split.plain(+gs: List<&2, U32>, c: Kids(colon(), gs)) ->
  {String.split(plain(gs), colon()) == parts(gs) : List<&2, String>}:
  match gs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      (head, other) = c
      split.plain.go(t, x, head, other)

def split.before(+gs: List<&2, U32>, +s: String, +xs: List<&2, String>, h: Kids(colon(), gs), e: {String.split(s, colon()) == xs : List<&2, String>}) ->
  {String.split(before(gs, s), colon()) == List.append(&2, String, fields(gs), xs) : List<&2, String>}:
  match gs:
    case Nil{}:
      e
    case Con{+x, +t}:
      (head, tail) = h
      S.split.field(colon(), Netip.hex.group(x), before(t, s), List.append(&2, String, fields(t), xs), head, {==}, split.before(t, s, xs, tail, e))

def gap.parts(pre: List<&2, U32>, +post: List<&2, U32>) -> List<&2, String>:
  match pre:
    case Nil{}:
      SNil{} <> SNil{} <> parts(post)
    case Con{h, t}:
      List.append(&2, String, fields(h <> t), SNil{} <> parts(post))

def split.gap(+pre: List<&2, U32>, +post: List<&2, U32>, h: Kids(colon(), pre), p: Kids(colon(), post)) ->
  {String.split(gap(pre, post), colon()) == gap.parts(pre, post) : List<&2, String>}:
  match pre:
    case Nil{}:
      Equal.cong(List<&2, String>, List<&2, String>, t => SNil{} <> SNil{} <> t, String.split(plain(post), colon()), parts(post), split.plain(post, p))
    case Con{+x, +t}:
      +end = Equal.cong(List<&2, String>, List<&2, String>, t => SNil{} <> t, String.split(plain(post), colon()), parts(post), split.plain(post, p))
      split.before(x <> t, SCon{colon(), plain(post)}, SNil{} <> parts(post), h, end)

def colon.gap(+pre: List<&2, U32>, +post: List<&2, U32>, h: Kids(colon(), pre)) -> {String.contains(gap(pre, post), ":") == True{} : Bool}:
  match pre:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      (head, tail) = h
      S.contains.delimited(colon(), Netip.hex.group(x), before(t, SCon{colon(), plain(post)}), head, {==})

def colon.plain(+x: U32, +y: U32, +t: List<&2, U32>, h: S.Clean(colon(), Netip.hex.group(x))) ->
  {String.contains(plain(x <> y <> t), ":") == True{} : Bool}:
  S.contains.delimited(colon(), Netip.hex.group(x), plain(y <> t), h, {==})