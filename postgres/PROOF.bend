import Base
import ./LAWS.bend as Laws
import ./codec.bend as C
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./uint-proof.bend as Uint
import ./take-proof.bend as Take
import ./nul-proof.bend as Nul
import ./feed-view-proof.bend as Feed
import ./back-window-proof.bend as BackWindow
import ./stream-whole-proof.bend as Stream

def header_short(+len: U32, +pos: U32, h: N.lt(U32.to_nat(len),Nat.add(U32.to_nat(pos),5n))) ->
    {Bytes.fits(len,pos,5) == False{} : Bool}:
  Equal.trans(Bool,Bytes.fits(len,pos,5),Nat.is_le(Nat.add(U32.to_nat(pos),5n),U32.to_nat(len)),False{},
    L.u32_fits_nat(len,pos,5),N.not_le_of_lt(U32.to_nat(len),Nat.add(U32.to_nat(pos),5n),h))

def header_result(ok: Bool, +len: U32, -buf: Array<U32>, +pos: U32, h: {ok == False{} : Bool}) ->
    {C.next.room(ok,pos,len,Bytes.Bytes{len,buf}) == (C.Reader{Bytes.Bytes{len,buf},pos},C.Want{}) : C.Reader & C.Next}:
  %Equal.sym(Bool,ok,False{},h) :
    {C.next.room(_,pos,len,Bytes.Bytes{len,buf}) == (C.Reader{Bytes.Bytes{len,buf},pos},C.Want{}) : C.Reader & C.Next}
  {==}

def Laws.next_waits_for_full_header(len,buf,pos,short):
  header_result(Bytes.fits(len,pos,5),len,buf,pos,header_short(len,pos,short))

def Laws.next_waits_for_full_body(t,len,pos,tag,size_octets,size,width,wire,size_word,header,legal,short):
  Uint.waits(t,len,pos,size,header,Uint.length_word(t,pos,tag,size_octets,size,width,wire,size_word),legal,short)

def Laws.feed_preserves_unread_bytes(la,a,pos,lb,b,lim,ca,cb,room,cap):
  Feed.feed(la,a,pos,lb,b,lim,ca,cb,room,cap)

def Laws.backend_chunking(actions,fuel,len,tree,lim,wire,canon,cap,room,chunks):
  Stream.whole(actions,fuel,len,tree,lim,wire,canon,cap,room,chunks)

def Laws.enc_startup():
  {==}

def Laws.enc_ssl_request():
  {==}

def Laws.enc_password():
  {==}

def Laws.enc_sasl_initial():
  {==}

def Laws.enc_sasl_response():
  {==}

def Laws.enc_parse():
  {==}

def Laws.enc_bind():
  {==}

def Laws.enc_describe():
  {==}

def Laws.enc_execute():
  {==}

def Laws.enc_sync():
  {==}

def Laws.enc_close():
  {==}

def Laws.enc_terminate():
  {==}

def Laws.rt_startup():
  {==}

def Laws.rt_password():
  {==}

def Laws.rt_sasl_initial():
  {==}

def Laws.rt_sasl_response():
  {==}

def Laws.rt_parse():
  {==}

def Laws.rt_bind():
  {==}

def Laws.rt_describe():
  {==}

def Laws.rt_execute():
  {==}

def Laws.rt_close():
  {==}

def Laws.dec_front_trailing():
  {==}

def Laws.dec_front_bad_kind():
  {==}

def Laws.enc_auth_ok():
  {==}

def Laws.enc_auth_sasl():
  {==}

def Laws.enc_row_description():
  {==}

def Laws.enc_data_row():
  {==}

def Laws.enc_error():
  {==}

def Laws.rt_auth_sasl():
  {==}

def Laws.rt_auth_sasl_continue():
  {==}

def Laws.rt_auth_sasl_final():
  {==}

def Laws.dec_auth_md5():
  {==}

def Laws.rt_parameter_status():
  {==}

def Laws.rt_backend_key_data():
  {==}

def Laws.rt_ready_for_query():
  {==}

def Laws.rt_row_description():
  {==}

def Laws.rt_row_description_empty():
  {==}

def Laws.rt_data_row():
  {==}

def Laws.rt_command_complete():
  {==}

def Laws.rt_error():
  {==}

def Laws.rt_notice():
  {==}

def Laws.rt_other():
  {==}

def Laws.dec_short_length():
  {==}

def Laws.dec_huge_length():
  {==}

def Laws.dec_bad_status():
  {==}

def Laws.dec_no_nul():
  {==}

def Laws.dec_trailing():
  {==}

def Laws.dec_col_overrun():
  {==}

def Laws.dec_col_negative():
  {==}

def Laws.dec_notice_unterminated():
  {==}
