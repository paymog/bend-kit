import Base
import ./codec.bend as C
import ../bits/field-proof.bend as F
import bend-kit-bytes@0.3.3.3/bytes.bend as B

type Tag<-k: U32> is Data:
  AuthTag{eq: {k == 82 : U32}}
  ParameterTag{eq: {k == 83 : U32}}
  KeyTag{eq: {k == 75 : U32}}
  ReadyTag{eq: {k == 90 : U32}}
  FieldsTag{eq: {k == 84 : U32}}
  RowTag{eq: {k == 68 : U32}}
  CommandTag{eq: {k == 67 : U32}}
  ErrorTag{eq: {k == 69 : U32}}
  NoticeTag{eq: {k == 78 : U32}}
  ParsedTag{eq: {k == 49 : U32}}
  BoundTag{eq: {k == 50 : U32}}
  ClosedTag{eq: {k == 51 : U32}}
  NoDataTag{eq: {k == 110 : U32}}
  EmptyTag{eq: {k == 73 : U32}}
  SuspendedTag{eq: {k == 115 : U32}}
  OtherTag{eq: {C.back.form(k) == C.BUnknown{} : C.BackForm}}

# Classify the low octet; the other 24 bits cannot affect backend dispatch.
def masked(+w: Word(32n)) -> Tag<U32{F.low(32n,8n,w)} >:
  match w:
    case WCon{False{},WCon{False{},WCon{False{},_}}}: OtherTag{{==}}
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},_}}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}}}: RowTag{{==}}
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},_}}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}}}: FieldsTag{{==}}
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},_}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},_}}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}}}: AuthTag{{==}}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},_}}}}}}}}: BoundTag{{==}}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},_}}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},_}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},_}}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}}}: ReadyTag{{==}}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},_}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{True{},WCon{False{},_}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},_}}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}}}: NoticeTag{{==}}
    case WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},_}}}}}}}}: NoDataTag{{==}}
    case WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},_}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},_}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},_}}}}}}}}: ParsedTag{{==}}
    case WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},_}}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},_}}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}}}: EmptyTag{{==}}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},_}}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}}}: ErrorTag{{==}}
    case WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}: OtherTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},_}}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}}}: CommandTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},WCon{True{},_}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},_}}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}}}: ParameterTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{False{},_}}}}}}}}: ClosedTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{False{},_}}}}}}}}: SuspendedTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},WCon{True{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{False{},_}}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{False{},_}}}}}}}}: KeyTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{False{},WCon{True{},WCon{True{},_}}}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{False{},WCon{True{},_}}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{True{},WCon{False{},WCon{True{},WCon{True{},_}}}}}: OtherTag{{==}}
    case WCon{True{},WCon{True{},WCon{True{},_}}}: OtherTag{{==}}

def classify(+n: U32,octet: {B.b8(n) == n : U32}) -> Tag<n>:
  %octet : Tag<_>
  %Equal.sym(U32,B.b8(n),U32{F.low(32n,8n,F.word(n))},F.and_mask_word(n,8)) : Tag<_>
  masked(F.word(n))
