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

