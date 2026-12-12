import Base
import ../bytes/bytes.bend as Local
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def canonical(b: Bytes.Bytes) -> Bool:
  match b:
    case Bytes.Bytes{+n, a}: Local.canonical(Local.Bytes{n, a})

def Field(b: Bytes.Bytes) -> Data:
  {canonical(b) == True{} : Bool}

def Fields(fs: List<&1, Bytes.Bytes>) -> Data:
  match fs:
    case Nil{}: Unit
    case Con{x, t}: +Sigma<Field(x), _ => Fields(t)>

def Rows(rs: List<&1, List<&1, Bytes.Bytes>>) -> Data:
  match rs:
    case Nil{}: Unit
    case Con{r, t}: +Sigma<Fields(r), _ => Rows(t)>

def text.row(fs: List<&1, Bytes.Bytes>) -> List<&2, String>:
  match fs:
    case Nil{}: Nil{}
    case Con{x, t}: Bytes.to_string(x) <> text.row(t)

def text(rs: List<&1, List<&1, Bytes.Bytes>>) -> List<&2, List<&2, String>>:
  match rs:
    case Nil{}: Nil{}
    case Con{r, t}: text.row(r) <> text(t)
