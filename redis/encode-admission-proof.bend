import Base
import ./pure.bend as R
import ./encode-domain.bend as M
import ./encode-view.bend as V
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def info(st: R.E) -> M.Flags:
  R.E{o,ok,n} = st
  (ok,n)

def put_info(st: R.E, -head: String, -body: Bytes.Bytes, -good: Bool) ->
    {info(R.put(st,head,body,good)) == M.mark(good,info(st)) : M.Flags}:
  match st:
    case R.E{o,ok,n}: {==}

def line_info(st: R.E, -tag: String, r: Bytes.Bytes & Bool) ->
    {info(R.line(st,tag,r)) == M.mark(M.line_ok(r),info(st)) : M.Flags}:
  (b,good) = r
  put_info(st,tag,b,good)

def lf_agrees(+cr: Bool, r: Bytes.Bytes & Maybe<&2,U32>) ->
    {M.line_ok(R.clean.lf(cr,r)) == Bool.and(cr,M.no_lf(r)) : Bool}:
  match r:
    case Tuple{b,None{}}: {==}
    case Tuple{b,Some{i}}: {==}

def cr_agrees(r: Bytes.Bytes & Maybe<&2,U32>) ->
    {M.line_ok(R.clean.cr(r)) == M.no_eol.after(r) : Bool}:
  match r:
    case Tuple{b,None{}}: lf_agrees(True{},Bytes.find(b,"\n"))
    case Tuple{b,Some{i}}: lf_agrees(False{},Bytes.find(b,"\n"))

def blob_info(st: R.E, -tag: String, b: Bytes.Bytes) ->
    {info(R.blob(st,tag,b)) == M.mark(True{},info(st)) : M.Flags}:
  match b:
    case Bytes.Bytes{+len,buf}: put_info(st,tag ++ U32.show(len) ++ "\r\n",Bytes.Bytes{len,buf},True{})

def verb_info(st: R.E, f: Bytes.Bytes, t: Bytes.Bytes) ->
    {info(R.verbatim(st,f,t)) == M.mark(U32.is_eq(M.size(f),3),info(st)) : M.Flags}:
  match f t:
    case Bytes.Bytes{+fl,fa} Bytes.Bytes{+tl,ta}:
      put_info(st,"=" ++ U32.show(U32.add(tl,4)) ++ "\r\n",
        Bytes.append(Bytes.append(Bytes.Bytes{fl,fa},R.text(":")),Bytes.Bytes{tl,ta}),U32.is_eq(fl,3))

def agg_info(st: R.E, -k: U32, sub: R.E) ->
    {info(R.agg(st,k,sub)) == M.aggregate(k,info(st),info(sub)) : M.Flags}:
  match st sub:
    case R.E{a,ok,n} R.E{b,good,m}: {==}

def agg_flags(+st: V.State, +k: U32, +items: List<&2,V.V>, +flags: M.Flags,
    e: {info(R.enc(V.unpack(items),R.fresh())) == flags : M.Flags}) ->
    {info(R.agg(V.state(st),k,R.enc(V.unpack(items),R.fresh()))) == M.aggregate(k,info(V.state(st)),flags) : M.Flags}:
  %e : {info(R.agg(V.state(st),k,R.enc(V.unpack(items),R.fresh()))) == M.aggregate(k,info(V.state(st)),_) : M.Flags}
  agg_info(V.state(st),k,R.enc(V.unpack(items),R.fresh()))

def run_step(+xs: List<&2,V.V>, -st: R.E, +flags: M.Flags,
    see: {info(st) == flags : M.Flags},
    ih: {info(R.enc(V.unpack(xs),st)) == M.scan(V.unpack(xs),info(st)) : M.Flags}) ->
    {info(R.enc(V.unpack(xs),st)) == M.scan(V.unpack(xs),flags) : M.Flags}:
  %see : {info(R.enc(V.unpack(xs),st)) == M.scan(V.unpack(xs),_) : M.Flags}
  ih

def line_state(+st: V.State, +tag: String, +b: V.Buf) -> R.E:
  R.line(V.state(st),tag,R.clean(V.pack(b)))

def line_state_info(+st: V.State, +tag: String, +b: V.Buf) ->
    {info(line_state(st,tag,b)) == M.mark(M.no_eol(V.pack(b)),info(V.state(st))) : M.Flags}:
  %cr_agrees(Bytes.find(V.pack(b),"\r")) :
    {info(line_state(st,tag,b)) == M.mark(_,info(V.state(st))) : M.Flags}
  line_info(V.state(st),tag,R.clean(V.pack(b)))

def zero_state(+st: V.State, +tag: String) -> R.E:
  R.put(V.state(st),tag,Bytes.new(0),True{})

def blob_state(+st: V.State, +tag: String, +b: V.Buf) -> R.E:
  R.blob(V.state(st),tag,V.pack(b))

def verb_state(+st: V.State, +f: V.Buf, +b: V.Buf) -> R.E:
  R.verbatim(V.state(st),V.pack(f),V.pack(b))

def agg_state(+st: V.State, +k: U32, +items: List<&2,V.V>) -> R.E:
  R.agg(V.state(st),k,R.enc(V.unpack(items),R.fresh()))

def agg_agree(+xs: List<&2,V.V>, +st: V.State, +k: U32, +items: List<&2,V.V>,
    p: {info(R.enc(V.unpack(xs),agg_state(st,k,items))) == M.scan(V.unpack(xs),info(agg_state(st,k,items))) : M.Flags},
    child: {info(R.enc(V.unpack(items),R.fresh())) == M.scan(V.unpack(items),(True{},0)) : M.Flags}) ->
    {info(R.enc(V.unpack(xs),agg_state(st,k,items))) ==
      M.scan(V.unpack(xs),M.aggregate(k,info(V.state(st)),M.scan(V.unpack(items),(True{},0)))) : M.Flags}:
  run_step(xs,agg_state(st,k,items),M.aggregate(k,info(V.state(st)),M.scan(V.unpack(items),(True{},0))),
    agg_flags(st,k,items,M.scan(V.unpack(items),(True{},0)),child),p)


def agree(+xs: List<&2,V.V>, -st: R.E, sv: V.StateView(st)) ->
    {info(R.enc(V.unpack(xs),st)) == M.scan(V.unpack(xs),info(st)) : M.Flags}:
  match xs sv:
    case Nil{} _: {==}
    case Con{V.Simple{+b},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      -next = line_state(s,"+",b)
      run_step(t,next,M.mark(M.no_eol(V.pack(b)),info(V.state(s))),line_state_info(s,"+",b),agree(t,next,V.state_view(line_state(s,"+",b))))
    case Con{V.Error{+b},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      -next = line_state(s,"-",b)
      run_step(t,next,M.mark(M.no_eol(V.pack(b)),info(V.state(s))),line_state_info(s,"-",b),agree(t,next,V.state_view(line_state(s,"-",b))))
    case Con{V.Double{+b},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      -next = line_state(s,",",b)
      run_step(t,next,M.mark(M.no_eol(V.pack(b)),info(V.state(s))),line_state_info(s,",",b),agree(t,next,V.state_view(line_state(s,",",b))))
    case Con{V.BigNum{+b},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      -next = line_state(s,"(",b)
      run_step(t,next,M.mark(M.no_eol(V.pack(b)),info(V.state(s))),line_state_info(s,"(",b),agree(t,next,V.state_view(line_state(s,"(",b))))
    case Con{V.Int{hi,lo},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      +tag = ":" ++ R.i64.show(hi,lo)
      -next = zero_state(s,tag)
      run_step(t,next,M.mark(True{},info(V.state(s))),put_info(V.state(s),tag,Bytes.new(0),True{}),agree(t,next,V.state_view(zero_state(s,tag))))
    case Con{V.Null{},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      -next = zero_state(s,"_")
      run_step(t,next,M.mark(True{},info(V.state(s))),put_info(V.state(s),"_",Bytes.new(0),True{}),agree(t,next,V.state_view(zero_state(s,"_"))))
    case Con{V.Boolean{x},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      +tag = "#" ++ R.boolean(x)
      -next = zero_state(s,tag)
      run_step(t,next,M.mark(True{},info(V.state(s))),put_info(V.state(s),tag,Bytes.new(0),True{}),agree(t,next,V.state_view(zero_state(s,tag))))
    case Con{V.Bulk{+b},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      -next = blob_state(s,"$",b)
      run_step(t,next,M.mark(True{},info(V.state(s))),blob_info(V.state(s),"$",V.pack(b)),agree(t,next,V.state_view(blob_state(s,"$",b))))
    case Con{V.BulkError{+b},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      -next = blob_state(s,"!",b)
      run_step(t,next,M.mark(True{},info(V.state(s))),blob_info(V.state(s),"!",V.pack(b)),agree(t,next,V.state_view(blob_state(s,"!",b))))
    case Con{V.Verbatim{+f,+b},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      -next = verb_state(s,f,b)
      run_step(t,next,M.mark(U32.is_eq(M.size(V.pack(f)),3),info(V.state(s))),verb_info(V.state(s),V.pack(f),V.pack(b)),agree(t,next,V.state_view(verb_state(s,f,b))))
    case Con{V.Arr{+items},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      -next = agg_state(s,0,items)
      agg_agree(t,s,0,items,agree(t,next,V.state_view(agg_state(s,0,items))),agree(items,R.fresh(),V.state_view(R.fresh())))
    case Con{V.Dict{+items},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      -next = agg_state(s,1,items)
      agg_agree(t,s,1,items,agree(t,next,V.state_view(agg_state(s,1,items))),agree(items,R.fresh(),V.state_view(R.fresh())))
    case Con{V.Set{+items},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      -next = agg_state(s,2,items)
      agg_agree(t,s,2,items,agree(t,next,V.state_view(agg_state(s,2,items))),agree(items,R.fresh(),V.state_view(R.fresh())))
    case Con{V.Attr{+items},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      -next = agg_state(s,3,items)
      agg_agree(t,s,3,items,agree(t,next,V.state_view(agg_state(s,3,items))),agree(items,R.fresh(),V.state_view(R.fresh())))
    case Con{V.Push{+items},+t} Tuple{+s,e}:
      %e : {info(R.enc(V.unpack(xs),_)) == M.scan(V.unpack(xs),info(_)) : M.Flags}
      -next = agg_state(s,4,items)
      agg_agree(t,s,4,items,agree(t,next,V.state_view(agg_state(s,4,items))),agree(items,R.fresh(),V.state_view(R.fresh())))

def finish(st: R.E) -> {M.present(R.encode.done(st)) == M.valid(info(st)) : Bool}:
  match st:
    case R.E{o,True{},n}: {==}
    case R.E{o,False{},n}: {==}

def exact_view(+xs: List<&2,V.V>) ->
    {M.present(R.encode.done(R.enc(V.unpack(xs),R.fresh()))) == M.valid(M.scan(V.unpack(xs),(True{},0))) : Bool}:
  %agree(xs,R.fresh(),V.state_view(R.fresh())) :
    {M.present(R.encode.done(R.enc(V.unpack(xs),R.fresh()))) == M.valid(_) : Bool}
  finish(R.enc(V.unpack(xs),R.fresh()))

def exact_recovered(-v: R.Val, found: V.View(Con{v,Nil{}})) ->
    {M.present(R.encode(v)) == M.encodable(v) : Bool}:
  (+xs,e) = found
  %e : {M.present(R.encode.done(R.enc(_,R.fresh()))) == M.valid(M.scan(_,(True{},0))) : Bool}
  exact_view(xs)

def exact(v: R.Val) -> {M.present(R.encode(v)) == M.encodable(v) : Bool}:
  exact_recovered(v,V.view(Con{v,Nil{}}))
