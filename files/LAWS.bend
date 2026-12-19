import Base
import ./pure.bend as Fs
import ./path-segments-proof.bend as Segments
import ./path-stack-proof.bend as Stack
import ./path-render-proof.bend as Render
import ./path-join-proof.bend as Join

# The reverse list contains exactly the output components. Root and "." are
# rendered sentinels, and only a relative path can retain leading "..".
def NormalForm(+p: String) -> Type:
  &xs: Segments.Parts() ->
    Stack.Canonical(Fs.path.is_absolute(p), xs) &
    {Fs.path.is_absolute(Fs.path.normalize(p)) == Fs.path.is_absolute(p) : Bool} &
    {Segments.split(Fs.path.normalize(p)) ==
      Render.segments_flag(Fs.path.is_absolute(p), List.reverse(&2, String, xs)) : Segments.Parts()}

law normalize_idem:
  for +p: String
  {Fs.path.normalize(Fs.path.normalize(p)) == Fs.path.normalize(p) : String} &
  NormalForm(p)

law join_resolves:
  for +a: String
  for +b: String
  {Fs.path.normalize(Fs.path.join(a, b)) == Join.resolve(a, b) : String}

law parent_name_reconstructs:
  for +p: String
  {Fs.path.normalize(Fs.path.join(Fs.path.parent(p), Fs.path.file_name(p))) == Fs.path.normalize(p) : String}
