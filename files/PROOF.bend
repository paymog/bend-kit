import Base
import ./files.bend as Fs
import ./LAWS.bend as Laws
import ./path-segments-proof.bend as Segments
import ./path-stack-proof.bend as Stack
import ./path-render-proof.bend as Render
import ./path-join-proof.bend as Join
import ./path-parent-proof.bend as Parent

def Laws.normalize_idem(p):
  +abs = Fs.path.is_absolute(p)
  +xs = Stack.run(Segments.split(p), Nil{}, abs)
  +canonical = Render.normalized(p)
  (Render.idem(p), (xs, canonical, Render.view(abs, List.reverse(&2, String, xs),
    Render.reverse_ok(xs, Nil{}, abs, canonical, Unit{}))))

def Laws.join_resolves(a, b):
  Join.joined(a, b)

def Laws.parent_name_reconstructs(p):
  Parent.reconstruct(p)

def Laws.normalize_empty():
  {==}

def Laws.normalize_root():
  {==}

def Laws.normalize_dot():
  {==}

def Laws.normalize_parent():
  {==}

def Laws.normalize_duplicate_separators():
  {==}

def Laws.normalize_relative():
  {==}

def Laws.normalize_relative_parents():
  {==}

def Laws.join_absolute():
  {==}

def Laws.parent_file():
  {==}
