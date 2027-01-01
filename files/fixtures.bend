# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./pure.bend as Fs

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # Lexical POSIX paths; RFC 3986 section 5.2.4 dot-segment cases adapted
    # to filesystem normalization (no trailing slash, relative paths stay relative).
    fx("normalize_empty", Fs.path.normalize(""), ".")
    fx("normalize_root", Fs.path.normalize("/a/../../b"), "/b")
    fx("normalize_dot", Fs.path.normalize("/a/b/./c/."), "/a/b/c")
    fx("normalize_parent", Fs.path.normalize("/a/b/../c"), "/a/c")
    fx("normalize_duplicate_separators", Fs.path.normalize("//a///b//"), "/a/b")
    fx("normalize_relative", Fs.path.normalize("a/../../b"), "../b")
    fx("normalize_relative_parents", Fs.path.normalize("../../a/../b"), "../../b")
    fx("join_absolute", Fs.path.join("a/b", "/c"), "/c")
    fx("parent_file", Fs.path.parent("a/b"), "a")

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 9 fixtures")
