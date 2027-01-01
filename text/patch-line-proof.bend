import Base

type Physical is Data:
  Physical{line: String,rest: String}

def push(c: Char,p: Maybe<&2,Physical>) -> Maybe<&2,Physical>:
  match p:
    case None{}: None{}
    case Some{Physical{line,rest}}: Some{Physical{SCon{c,line},rest}}

def is_lf(c: Char) -> Bool:
  Char.is_eq(c,Chr{10})

def physical_step(lf: Bool,c: Char,t: String,next: Maybe<&2,Physical>) -> Maybe<&2,Physical>:
  match lf:
    case True{}: Some{Physical{SNil{},t}}
    case False{}: push(c,next)

def physical(s: String) -> Maybe<&2,Physical>:
  match s:
    case SNil{}: None{}
    case SCon{+c,+t}: physical_step(is_lf(c),c,t,physical(t))

def NoLF(s: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{+c,t}: {is_lf(c) == False{} : Bool} & NoLF(t)

def split(+s: String,+suffix: String,h: NoLF(s)) -> {physical(s ++ "\n" ++ suffix) == Some{Physical{s,suffix}} : Maybe<&2,Physical>}:
  match s:
    case SNil{}: {==}
    case SCon{+c,+t}:
      (e,tail) = h
      +stream = t ++ "\n" ++ suffix
      %Equal.sym(Bool,is_lf(c),False{},e) :
        {physical_step(_,c,stream,physical(stream)) == Some{Physical{SCon{c,t},suffix}} : Maybe<&2,Physical>}
      Equal.cong(Maybe<&2,Physical>,Maybe<&2,Physical>,p => push(c,p),physical(stream),Some{Physical{t,suffix}},split(t,suffix,tail))

type BodyLine is Data:
  BodyLine{sign: Char,line: String,rest: String}

def marker(s: String) -> Bool:
  match s:
    case SCon{Chr{92},_}: True{}
    case _: False{}

def marked(+sign: Char,+s: String,p: Maybe<&2,Physical>) -> Maybe<&2,BodyLine>:
  match p:
    case None{}: None{}
    case Some{Physical{_,rest}}: Some{BodyLine{sign,s,rest}}

def decorate(has_marker: Bool,+sign: Char,+s: String,+suffix: String) -> Maybe<&2,BodyLine>:
  match has_marker:
    case False{}: Some{BodyLine{sign,(s ++ "\n"),suffix}}
    case True{}: marked(sign,s,physical(suffix))

def body_record(p: Maybe<&2,Physical>) -> Maybe<&2,BodyLine>:
  match p:
    case Some{Physical{SCon{+sign,s},+suffix}}: decorate(marker(suffix),sign,s,suffix)
    case _: None{}

def newline(+sign: Char,+s: String,+suffix: String,sign_ok: {is_lf(sign) == False{} : Bool},has: NoLF(s),e: {marker(suffix) == False{} : Bool}) ->
  {body_record(physical(SCon{sign,s} ++ "\n" ++ suffix)) == Some{BodyLine{sign,(s ++ "\n"),suffix}} : Maybe<&2,BodyLine>}:
  +line : String = SCon{sign,s}
  +p = physical(line ++ "\n" ++ suffix)
  +q : Maybe<&2,Physical> = Some{Physical{line,suffix}}
  +r : Maybe<&2,BodyLine> = Some{BodyLine{sign,(s ++ "\n"),suffix}}
  +eq = Equal.cong(Maybe<&2,Physical>,Maybe<&2,BodyLine>,body_record,p,q,split(line,suffix,(sign_ok,has)))
  Equal.trans(Maybe<&2,BodyLine>,body_record(p),body_record(q),r,eq,
    (%Equal.sym(Bool,marker(suffix),False{},e) : {decorate(_,sign,s,suffix) == r : Maybe<&2,BodyLine>}; {==}))

def no_newline(+sign: Char,+s: String,+suffix: String,sign_ok: {is_lf(sign) == False{} : Bool},h: NoLF(s)) ->
  {body_record(physical(SCon{sign,s} ++ "\n\\ No newline at end of file\n" ++ suffix)) == Some{BodyLine{sign,s,suffix}} : Maybe<&2,BodyLine>}:
  +tail = "\\ No newline at end of file\n" ++ suffix
  +line : String = SCon{sign,s}
  +p = physical(line ++ "\n" ++ tail)
  +q : Maybe<&2,Physical> = Some{Physical{line,tail}}
  Equal.cong(Maybe<&2,Physical>,Maybe<&2,BodyLine>,body_record,p,q,split(line,tail,(sign_ok,h)))
