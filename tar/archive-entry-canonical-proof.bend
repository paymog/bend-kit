import Base
import ./archive-entries-proof.bend as Model
import ./tar.bend as Tar
import ../bytes/bytes.bend as Local
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def bytes(b: Bytes.Bytes) -> Bool:
  match b:
    case Bytes.Bytes{+n, a}: Local.canonical(Local.Bytes{n, a})

def entry(e: Tar.Entry) -> Type:
  match e:
    case Tar.File{name, data}: {bytes(name) == True{} : Bool} & {bytes(data) == True{} : Bool}
    case Tar.Dir{name}: {bytes(name) == True{} : Bool}

def list(es: List<&1, Tar.Entry>) -> Type:
  match es:
    case Nil{}: Unit
    case Con{h, t}: entry(h) & list(t)

def snapshot(es: List<&2, Model.Entry>) -> Type:
  match es:
    case Nil{}: Unit
    case Con{h, t}: entry(Model.entry(h)) & snapshot(t)

def reflect(es: List<&2, Model.Entry>, h: list(Model.entries(es))) -> snapshot(es):
  match es:
    case Nil{}: Unit{}
    case Con{hd, tl}:
      (a, b) = h
      (a, reflect(tl, b))
