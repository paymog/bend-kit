import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./LAWS.bend as Laws
import ./array-proof.bend as A
import ./writer-proof.bend as W
import ./prefix-proof.bend as Prefix
import ./position-proof.bend as Pos
import ./huff-short-index-proof.bend as Short
import ./huff-decode-sequence-proof.bend as Seq

def fields(+msb: Bool, es: List<&2, B.Encoding>) -> List<&2, Laws.F>:
  match es:
    case Nil{}: Nil{}
    case Con{B.Encoding{s, +len, code}, rest}: Con{Laws.F{len, Short.wire(msb, len, code)}, fields(msb, rest)}

def widths(es: List<&2, B.Encoding>) -> Type:
  match es:
    case Nil{}: Unit
    case Con{B.Encoding{s, len, c}, rest}: N.le(U32.to_nat(len), 32n) & widths(rest)

def one(msb: Bool, -w: B.Writer, +sym: U32, +len: U32, +c: U32) ->
    {B.Writer.code(msb, w, B.Encoding{sym, len, c}) == Laws.put(msb, w, len, Short.wire(msb, len, c)) : B.Writer}:
  match msb:
    case True{}: {==}
    case False{}: {==}

def exact(es: List<&2, B.Encoding>, +msb: Bool, -w: B.Writer) -> {Laws.enc.puts(es, msb, w) == Laws.puts(fields(msb, es), msb, w) : B.Writer}:
  match es:
    case Nil{}: {==}
    case Con{B.Encoding{+sym, +len, +c}, +rest}:
      %Equal.sym(B.Writer, B.Writer.code(msb, w, B.Encoding{sym, len, c}), Laws.put(msb, w, len, Short.wire(msb, len, c)), one(msb, w, sym, len, c)) :
        {Laws.enc.puts(rest, msb, _) == Laws.puts(fields(msb, rest), msb, Laws.put(msb, w, len, Short.wire(msb, len, c))) : B.Writer}
      exact(rest, msb, Laws.put(msb, w, len, Short.wire(msb, len, c)))

def prefix_bits(+msb: Bool, es: List<&2, B.Encoding>, bounded: widths(es)) -> {Laws.prefix_bits(fields(msb, es)) == Seq.span(es) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{B.Encoding{+sym, +len, +c}, +rest}:
      (width, tail) = bounded
      +n = U32.to_nat(len)
      %Equal.sym(U32, U32.min(len, 32), len, Prefix.min_width(len, width)) : {Nat.add(U32.to_nat(_), Laws.prefix_bits(fields(msb, rest))) == Nat.add(n, Seq.span(rest)) : Nat}
      Equal.cong(Nat, Nat, m => Nat.add(n, m), Laws.prefix_bits(fields(msb, rest)), Seq.span(rest), prefix_bits(msb, rest, tail))

def model(+msb: Bool, es: List<&2, B.Encoding>) -> W.State:
  W.puts(fields(msb, es), msb, W.new())

def position(+msb: Bool, +es: List<&2, B.Encoding>, h: widths(es)) -> {W.position(model(msb, es)) == Seq.span(es) : Nat}:
  Equal.trans(Nat, W.position(model(msb, es)), Laws.prefix_bits(fields(msb, es)), Seq.span(es), Prefix.prefix_position(fields(msb, es), msb), prefix_bits(msb, es, h))

def round_finish(+msb: Bool, +s: W.State) -> {B.Writer.finish(W.build(msb, s)) == Bytes.Bytes{Pos.finish_bytes(W.position(s)), A.build(Prefix.image(s))} : Bytes.Bytes}:
  match s:
    case W.State{t, depth, pos}: {==}

def written(+msb: Bool, es: List<&2, B.Encoding>, bounded: widths(es)) ->
    {B.Writer.finish(Laws.enc.puts(es, msb, B.Writer.new())) == Bytes.Bytes{Pos.finish_bytes(Seq.span(es)), A.build(Prefix.image(model(msb, es)))} : Bytes.Bytes}:
  match es:
    case Nil{}: {==}
    case Con{B.Encoding{+s, +l, +c}, +rest}:
      +all : List<&2, B.Encoding> = Con{B.Encoding{s, l, c}, rest}
      +word = Short.wire(msb, l, c)
      +t = fields(msb, rest)
      +w = model(msb, all)
      %Equal.sym(B.Writer, Laws.enc.puts(all, msb, B.Writer.new()), Laws.puts(fields(msb, all), msb, B.Writer.new()), exact(all, msb, B.Writer.new())) :
        {B.Writer.finish(_) == Bytes.Bytes{Pos.finish_bytes(Seq.span(all)), A.build(Prefix.image(w))} : Bytes.Bytes}
      %Equal.sym(B.Writer, Laws.puts(fields(msb, all), msb, B.Writer.new()), W.build(msb, w), Prefix.prefix_nonempty_bridge(l, word, t, msb)) :
        {B.Writer.finish(_) == Bytes.Bytes{Pos.finish_bytes(Seq.span(all)), A.build(Prefix.image(w))} : Bytes.Bytes}
      %position(msb, all, bounded) : {B.Writer.finish(W.build(msb, w)) == Bytes.Bytes{Pos.finish_bytes(_), A.build(Prefix.image(w))} : Bytes.Bytes}
      round_finish(msb, w)
