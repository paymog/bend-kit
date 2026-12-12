import Base
import ./pure.bend as R
import ./encode-domain.bend as M
import ./encode-admission-proof.bend as A
import ./encode-view.bend as V
import ./roundtrip-wire.bend as W

def counter(st: M.Flags) -> U32:
  (ok,n) = st
  n

def mark_count(+good: Bool,st: M.Flags) -> {counter(M.mark(good,st)) == U32.add(counter(st),1) : U32}:
  (ok,n) = st
  {==}

def agg_count(+k: U32,+st: M.Flags,child: M.Flags) -> {counter(M.aggregate(k,st,child)) == U32.add(counter(st),1) : U32}:
  (ok,n) = child
  mark_count(Bool.and(ok,M.count_ok(k,n)),st)

def step(+xs: List<&2,V.V>,+st: M.Flags,+n: U32,e: {counter(st) == n : U32},
    ih: {counter(M.scan(V.unpack(xs),st)) == W.count_from(xs,counter(st)) : U32}) ->
    {counter(M.scan(V.unpack(xs),st)) == W.count_from(xs,n) : U32}:
  %e : {counter(M.scan(V.unpack(xs),st)) == W.count_from(xs,_) : U32}
  ih

def count_scan(+xs: List<&2,V.V>,+st: M.Flags) ->
    {counter(M.scan(V.unpack(xs),st)) == W.count_from(xs,counter(st)) : U32}:
  match xs:
    case Nil{}: {==}
    case Con{V.Simple{+b},+tail}:
      step(tail,M.mark(M.no_eol(V.pack(b)),st),U32.add(counter(st),1),mark_count(M.no_eol(V.pack(b)),st),count_scan(tail,M.mark(M.no_eol(V.pack(b)),st)))
    case Con{V.Error{+b},+tail}:
      step(tail,M.mark(M.no_eol(V.pack(b)),st),U32.add(counter(st),1),mark_count(M.no_eol(V.pack(b)),st),count_scan(tail,M.mark(M.no_eol(V.pack(b)),st)))
    case Con{V.Double{+b},+tail}:
      step(tail,M.mark(M.no_eol(V.pack(b)),st),U32.add(counter(st),1),mark_count(M.no_eol(V.pack(b)),st),count_scan(tail,M.mark(M.no_eol(V.pack(b)),st)))
    case Con{V.BigNum{+b},+tail}:
      step(tail,M.mark(M.no_eol(V.pack(b)),st),U32.add(counter(st),1),mark_count(M.no_eol(V.pack(b)),st),count_scan(tail,M.mark(M.no_eol(V.pack(b)),st)))
    case Con{V.Verbatim{+f,+b},+tail}:
      step(tail,M.mark(U32.is_eq(M.size(V.pack(f)),3),st),U32.add(counter(st),1),mark_count(U32.is_eq(M.size(V.pack(f)),3),st),count_scan(tail,M.mark(U32.is_eq(M.size(V.pack(f)),3),st)))
    case Con{V.Arr{+items},+tail}:
      step(tail,M.aggregate(0,st,M.scan(V.unpack(items),(True{},0))),U32.add(counter(st),1),agg_count(0,st,M.scan(V.unpack(items),(True{},0))),count_scan(tail,M.aggregate(0,st,M.scan(V.unpack(items),(True{},0)))))
    case Con{V.Dict{+items},+tail}:
      step(tail,M.aggregate(1,st,M.scan(V.unpack(items),(True{},0))),U32.add(counter(st),1),agg_count(1,st,M.scan(V.unpack(items),(True{},0))),count_scan(tail,M.aggregate(1,st,M.scan(V.unpack(items),(True{},0)))))
    case Con{V.Set{+items},+tail}:
      step(tail,M.aggregate(2,st,M.scan(V.unpack(items),(True{},0))),U32.add(counter(st),1),agg_count(2,st,M.scan(V.unpack(items),(True{},0))),count_scan(tail,M.aggregate(2,st,M.scan(V.unpack(items),(True{},0)))))
    case Con{V.Attr{+items},+tail}:
      step(tail,M.aggregate(3,st,M.scan(V.unpack(items),(True{},0))),U32.add(counter(st),1),agg_count(3,st,M.scan(V.unpack(items),(True{},0))),count_scan(tail,M.aggregate(3,st,M.scan(V.unpack(items),(True{},0)))))
    case Con{V.Push{+items},+tail}:
      step(tail,M.aggregate(4,st,M.scan(V.unpack(items),(True{},0))),U32.add(counter(st),1),agg_count(4,st,M.scan(V.unpack(items),(True{},0))),count_scan(tail,M.aggregate(4,st,M.scan(V.unpack(items),(True{},0)))))
    case Con{V.Int{+hi,+lo},+tail}:
      step(tail,M.mark(True{},st),U32.add(counter(st),1),mark_count(True{},st),count_scan(tail,M.mark(True{},st)))
    case Con{V.Bulk{+b},+tail}:
      step(tail,M.mark(True{},st),U32.add(counter(st),1),mark_count(True{},st),count_scan(tail,M.mark(True{},st)))
    case Con{V.Null{},+tail}:
      step(tail,M.mark(True{},st),U32.add(counter(st),1),mark_count(True{},st),count_scan(tail,M.mark(True{},st)))
    case Con{V.Boolean{+b},+tail}:
      step(tail,M.mark(True{},st),U32.add(counter(st),1),mark_count(True{},st),count_scan(tail,M.mark(True{},st)))
    case Con{V.BulkError{+b},+tail}:
      step(tail,M.mark(True{},st),U32.add(counter(st),1),mark_count(True{},st),count_scan(tail,M.mark(True{},st)))

def count(+xs: List<&2,V.V>) ->
    {counter(A.info(R.enc(V.unpack(xs),R.fresh()))) == W.count(xs) : U32}:
  %Equal.sym(M.Flags,A.info(R.enc(V.unpack(xs),R.fresh())),M.scan(V.unpack(xs),(True{},0)),A.agree(xs,R.fresh(),V.state_view(R.fresh()))) :
    {counter(_) == W.count(xs) : U32}
  count_scan(xs,(True{},0))
