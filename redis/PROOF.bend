import Base
import ./LAWS.bend as Laws
import ./encode-admission-proof.bend as Admission
import ./decoder-entry-proof.bend as Entry
import ../lemmas/array.bend as Tree
import ./pure.bend as R
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

import ./head-phase-proof.bend as Head
import ./blob-prefix-proof.bend as Blob
import ./item-prefix-proof.bend as Item
import ../bytes/search-proof.bend as Search
import ../bytes/append-proof.bend as Packed
import ./proper-prefix-proof.bend as Prefix
import ./stream-trace-proof.bend as Stream
import bend-mathlib@0.8.0.0/nat.bend as N

def next_from_snapshot(+len: U32,-a: Array<U32>,-out: Bytes.Bytes,-v: R.Val,+end: U32,
    w: Tree.Snapshot(U32,a), got: {R.decode(Bytes.Bytes{len,a},0) == (out,R.Reply{v,end}) : Bytes.Bytes & R.Step}) ->
    {R.next(R.Reader{Bytes.Bytes{len,a},0,R.SHead{0,Nil{}}}) ==
      (R.Reader{out,end,R.SHead{end,Nil{}}},R.Got{v}) : R.Reader & R.Next}:
  match w:
    case Tuple{+tree,Tuple{+same,unit}}:
      %same : {R.next(R.Reader{Bytes.Bytes{len,_},0,R.SHead{0,Nil{}}}) ==
        (R.Reader{out,end,R.SHead{end,Nil{}}},R.Got{v}) : R.Reader & R.Next}
      Entry.next_success(len,tree,out,v,end,
        (%Equal.sym(Array<U32>,Tree.reify(U32,tree),a,same) :
          {R.decode(Bytes.Bytes{len,_},0) == (out,R.Reply{v,end}) : Bytes.Bytes & R.Step}; got))

def Laws.decode_agrees_with_unchunked_next(input,out,v,end,got):
  match input:
    case Bytes.Bytes{+len,a}: next_from_snapshot(len,a,out,v,end,Tree.snapshot(U32,a),got)

def Laws.proper_prefix_needs_more(old,a,len,b,tail,count,limit,ca,cb,sa,sb,fits,width,joined,nonempty,short,v,got):
  Prefix.decode_prefix(old,a,len,b,tail,count,limit,
    Blob.Extension{ca,cb,sa,sb,fits,N.le_of_lt(U32.to_nat(old),U32.to_nat(len),short),joined},width,nonempty,v,short,got)

def Laws.feed_next_chunking(trace,len,a,limit,valid,domain,fits,empty,joined):
  Stream.chunking(trace,len,a,limit,valid,domain,fits,empty,joined)

def Laws.resume_line_agreement(fuel,prior_fuel,kind,pos,stack,old,a,len,b,tail,extra,limit,
    ca,cb,sa,sb,fits,extends,joined,width,inside,seen,known,more,miss):
  +observed : {Packed.peek(a,pos) == kind : U32} = (
    %Item.byte_pair(old,a,pos,inside) : {Laws.byte_value(_) == kind : U32}
    seen)
  +missing = Equal.cong(Bytes.Bytes & Maybe<&2,U32>,Maybe<&2,Nat>,Search.result,
    Bytes.find.from(Laws.buffer(old,a),"\r\n",U32.add(pos,1)),(Laws.buffer(old,a),None{}),miss)
  Head.from_parked(fuel,prior_fuel,kind,pos,old,a,len,b,tail,extra,limit,stack,Blob.Extension{ca,cb,sa,sb,fits,extends,joined},
    width,inside,observed,known,more,missing)

def Laws.encode_admits_exactly_resp_values(v):
  Admission.exact(v)

def Laws.rt_simple():
  {==}

def Laws.rt_error():
  {==}

def Laws.rt_int_zero():
  {==}

def Laws.rt_int_minus_one():
  {==}

def Laws.rt_int_max():
  {==}

def Laws.rt_int_min():
  {==}

def Laws.rt_bulk():
  {==}

def Laws.rt_bulk_empty():
  {==}

def Laws.rt_array():
  {==}

def Laws.rt_null():
  {==}

def Laws.rt_true():
  {==}

def Laws.rt_false():
  {==}

def Laws.rt_double():
  {==}

def Laws.rt_bignum():
  {==}

def Laws.rt_bulk_error():
  {==}

def Laws.rt_verbatim():
  {==}

def Laws.rt_dict():
  {==}

def Laws.rt_dict_empty():
  {==}

def Laws.rt_set():
  {==}

def Laws.rt_attr():
  {==}

def Laws.rt_push():
  {==}

def Laws.enc_nested():
  {==}

def Laws.enc_command():
  {==}

def Laws.dec_resp2_nulls():
  {==}

def Laws.dec_int_overflow():
  {==}

def Laws.dec_int_min():
  {==}

def Laws.dec_next():
  {==}

def Laws.dec_bad_type():
  {==}

def Laws.dec_bad_length():
  {==}

def Laws.dec_bad_digit():
  {==}
