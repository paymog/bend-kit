import Base
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-quote-grammar-copy-proof.bend as Copy
import ./json-container-punctuation-proof.bend as Punct
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-valid.bend as Domain
import ./json-payload-proof.bend as Payload
import ../encoding/utf8-spec.bend as Utf8
import ../encoding/utf8-roundtrip-proof.bend as Round
import ../json/scan-proof.bend as Scan
import ../json/value-model.bend as Model

def white(s: String,h: Token.All(~J.is_ws,s)) -> Scan.Oks(~J.is_ws,Domain.codes(s)):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c},+t}:
      (q,r) = h
      (q,white(t,r))

def duplicate(+w: U32,+s: String,h: Punct.Missing<w,s>) -> Copy.Dup(Punct.Missing<w,s>):
  match h:
    case Punct.End{+eq}: (Punct.End{eq},Punct.End{eq})
    case Punct.Wrong{+c,+t,+eq,+miss}: (Punct.Wrong{c,t,eq,miss},Punct.Wrong{c,t,eq,miss})

def octets(+s: String,valid: Utf8.scalars(s)) -> Model.octets(Wire.bytes(s)):
  Payload.mask_octets(Utf8.encode(s),Round.mask(s,valid))
