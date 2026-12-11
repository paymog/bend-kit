import Base
import ./json-number-string-proof.bend as StringSide
import ./json-number-grammar-proof.bend as Grammar
import ../json/scan-proof.bend as Scan
import ../json/value-model.bend as Model
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/list.bend as ListProof

type Run<-s: String> is Data:
  Run{digits: List<&2,U32>, rest: String, spelling: {s == Model.byte.text(digits) ++ rest : String},
    valid: Scan.Oks(~Ref.digit,digits), stopped: StringSide.no_digit(rest)}

def first_is_digit(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{Chr{h},t}: Ref.digit(h)

def extend(+h: U32,+s: String,yes: {Ref.digit(h) == True{} : Bool},r: Run<s>) -> Run<SCon{Chr{h},s}>:
  Run{+p,+t,spell,valid,stopped} = r
  Run{h <> p,t,Equal.cong(String,String,x => SCon{Chr{h},x},s,Model.byte.text(p) ++ t,spell),(yes,valid),stopped}

def run(s: String,b: Bool,e: {first_is_digit(s) == b : Bool}) -> Run<s>:
  match s b:
    case SNil{} _: Run{Nil{},SNil{},{==},Unit{},Unit{}}
    case SCon{Chr{+h},+t} False{}: Run{Nil{},SCon{Chr{h},t},{==},Unit{},e}
    case SCon{Chr{+h},+t} True{}: extend(h,t,e,run(t,first_is_digit(t),{==}))

def span(+s: String) -> Run<s>:
  run(s,first_is_digit(s),{==})

type Digits<-s: String> is Data:
  Good{digits: Grammar.Digits, rest: String, spelling: {s == StringSide.digit_text(digits) ++ rest : String},
    stopped: StringSide.no_digit(rest)}
  Bad{stopped: StringSide.no_digit(s)}

def digit_run(+h: U32,+s: String,+yes: {Ref.digit(h) == True{} : Bool},r: Run<s>) -> Digits<SCon{Chr{h},s}>:
  Run{+p,+t,spell,+valid,stopped} = r
  +g : Grammar.Digits = Grammar.Digits{h,p,yes,valid}
  +raw = Model.byte.text(p)
  +packed = Model.byte.text(List.append(&2,U32,p,Nil{}))
  Good{g,t,Equal.trans(String,SCon{Chr{h},s},SCon{Chr{h},raw ++ t},SCon{Chr{h},packed ++ t},
    Equal.cong(String,String,x => SCon{Chr{h},x},s,raw ++ t,spell),
    Equal.cong(List<&2,U32>,String,x => SCon{Chr{h},Model.byte.text(x) ++ t},p,List.append(&2,U32,p,Nil{}),
      Equal.sym(List<&2,U32>,List.append(&2,U32,p,Nil{}),p,ListProof.append_nil(&2,U32,p)))),stopped}

def at(s: String,b: Bool,e: {first_is_digit(s) == b : Bool}) -> Digits<s>:
  match s b:
    case SNil{} _: Bad{Unit{}}
    case SCon{Chr{+h},+t} False{}: Bad{e}
    case SCon{Chr{+h},+t} True{}: digit_run(h,t,e,span(t))

def digits(+s: String) -> Digits<s>:
  at(s,first_is_digit(s),{==})
