import Base
import ./notch.bend as Notch
import ../encoding/utf8-spec.bend as UTF8
import ../json/structure-proof.bend as Tree

def octets(s: String) -> List<&2, U32>:
  match s:
    case SNil{}: Nil{}
    case SCon{Chr{c}, more}: Con{c, octets(more)}

def utf8(s: String) -> List<&2, U32>:
  octets(UTF8.encode(s))

def str(s: String) -> Tree.Value:
  Tree.Leaf{Tree.SText{utf8(s)}}

def value(v: Notch.Value) -> Tree.Value:
  match v:
    case Notch.Str{s}: str(s)
    case Notch.Num{n}: Tree.Leaf{Tree.SNumber{octets(U32.show(n))}}
    case Notch.Flag{b}: Tree.Leaf{Tree.SFlag{b}}

def fields(xs: List<&2, Notch.Field>) -> List<&2, Tree.Field>:
  match xs:
    case Nil{}: Nil{}
    case Con{Notch.Field{k, v}, rest}: Con{Tree.Field{utf8(k), value(v)}, fields(rest)}

def timed(t: Maybe<&2, String>, fields: List<&2, Tree.Field>) -> List<&2, Tree.Field>:
  match t:
    case None{}: fields
    case Some{s}: Con{Tree.Field{utf8("time"), str(s)}, fields}

def expected(ctx: List<&2, Notch.Field>, t: Maybe<&2, String>, lvl: Notch.Level, msg: String, xs: List<&2, Notch.Field>) -> Tree.Value:
  Tree.ObjectOf{timed(t, Con{Tree.Field{utf8("level"), str(Notch.Level.name(lvl))},
    Con{Tree.Field{utf8("msg"), str(msg)}, fields(List.append(&2, Notch.Field, ctx, xs))}})}

def value_text(v: Notch.Value) -> Data:
  match v:
    case Notch.Str{s}: UTF8.scalars(s)
    case Notch.Num{n}: Unit
    case Notch.Flag{b}: Unit

def fields_text(xs: List<&2, Notch.Field>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{Notch.Field{k, v}, rest}: +Sigma<UTF8.scalars(k), _ => +Sigma<value_text(v), _ => fields_text(rest)>>

def optional_text(t: Maybe<&2, String>) -> Data:
  match t:
    case None{}: Unit
    case Some{s}: UTF8.scalars(s)
