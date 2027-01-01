# Lexical POSIX path operations.
import Base

def path.is_absolute(p: String) -> Bool:
  String.starts_with(p, "/")

def path.join.rel(bare: Bool, a: String, b: String) -> String:
  match bare:
    case True{}:
      a ++ b
    case False{}:
      a ++ "/" ++ b

def path.join.if(abs: Bool, +a: String, b: String) -> String:
  match abs:
    case True{}:
      b
    case False{}:
      path.join.rel(String.is_empty(a) || String.ends_with(a, "/"), a, b)

# b when b is absolute; otherwise b under a.
def path.join(a: String, +b: String) -> String:
  path.join.if(path.is_absolute(b), a, b)

def path.norm.pop.if(up: Bool, h: String, t: List<&2, String>) ->
  List<&2, String>:
  match up:
    case True{}:
      ".." <> (h <> t)
    case False{}:
      t

# A ".." above the root is dropped; above a relative start it is kept.
def path.norm.pop(stack: List<&2, String>, abs: Bool) -> List<&2, String>:
  match stack:
    case Nil{}:
      Bool.pick(List<&2, String>, abs, Nil{}, [".."])
    case Con{+h, t}:
      path.norm.pop.if(String.eq(h, ".."), h, t)

def path.norm.step(
  skip: Bool, up: Bool, s: String, stack: List<&2, String>, abs: Bool
) -> List<&2, String>:
  match skip:
    case True{}:
      stack
    case False{}:
      match up:
        case True{}:
          path.norm.pop(stack, abs)
        case False{}:
          s <> stack

# The kept segments, last first.
def path.norm.go(segs: List<&2, String>, stack: List<&2, String>, +abs: Bool) ->
  List<&2, String>:
  match segs:
    case Nil{}:
      stack
    case Con{+s, t}:
      path.norm.go(t,
        path.norm.step(String.eq(s, "") || String.eq(s, "."), String.eq(s, ".."),
          s, stack, abs),
        abs)

def path.norm.fin(abs: Bool, body: String) -> String:
  match abs:
    case True{}:
      "/" ++ body
    case False{}:
      match body:
        case SNil{}:
          "."
        case SCon{h, t}:
          SCon{h, t}

# Drops empty and "." segments and resolves "..", as POSIX normpath does
# (RFC 3986 §5.2.4 for paths), but always to one leading "/".
def path.normalize(+p: String) -> String:
  +abs = path.is_absolute(p)
  path.norm.fin(abs,
    String.join(List.reverse(&2, String,
      path.norm.go(String.split(p, '/'), Nil{}, abs)), "/"))

def path.parent.parts(abs: Bool, parts: List<&2, String>) -> List<&2, String>:
  match abs:
    case True{}: List.tail(&2, String, parts)
    case False{}: parts

def path.parent(p: String) -> String:
  +n = path.normalize(p)
  +abs = path.is_absolute(n)
  parts = path.parent.parts(abs, String.split(n, '/'))
  path.norm.fin(abs,
    String.join(List.reverse(&2, String,
      List.tail(&2, String, List.reverse(&2, String, parts))), "/"))

def path.file_name.fin(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      ""
    case Some{+s}:
      Bool.pick(String, String.eq(s, "."), "", s)

# The last segment of the normalized path; "" for "/" and ".".
def path.file_name(p: String) -> String:
  path.file_name.fin(List.last(&2, String, String.split(path.normalize(p), '/')))

def path.extension.fin(bare: Bool, ext: String) -> String:
  match bare:
    case True{}:
      ""
    case False{}:
      ext

def path.extension.go(rev: List<&2, String>) -> String:
  match rev:
    case Nil{}:
      ""
    case Con{ext, Nil{}}:
      ""
    case Con{ext, Con{prev, rest}}:
      path.extension.fin(String.is_empty(prev) && List.is_empty(&2, String, rest),
        ext)

# The text after the file name's last ".", without the dot. A leading dot
# does not start one: ".bashrc" has none.
def path.extension(p: String) -> String:
  path.extension.go(List.reverse(&2, String, String.split(path.file_name(p), '.')))
