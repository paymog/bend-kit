import Base
import ./unicode.bend as U
import ./tables.bend as T

def one(+c: U32) -> String:
  SCon{Chr{c}, SNil{}}

def fixed(s: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{Chr{+c}, tail}: {U.decomp(c) == one(c) : String} & fixed(tail)

type DecLeaf<-c: U32, -s: String> is Type:
  Identity{same: {s == one(c) : String}}
  Stable{points: fixed(s)}

def table_fixed(+c: U32, +eq: {U.decomp(c) == T.dec(c) : String}, p: DecLeaf<c, T.dec(c)>) -> fixed(T.dec(c)):
  match p:
    case Stable{points}: points
    case Identity{+same}:
      %Equal.sym(String, T.dec(c), one(c), same) : fixed(_)
      (Equal.trans(String, U.decomp(c), T.dec(c), one(c), eq, same), Unit{})

def table_output(+c: U32, +eq: {U.decomp(c) == T.dec(c) : String}, p: DecLeaf<c, T.dec(c)>) -> fixed(U.decomp(c)):
  %Equal.sym(String, U.decomp(c), T.dec(c), eq) : fixed(_)
  table_fixed(c, eq, p)
