import Base
import ./f32array.bend as A
import ./LAWS.bend as Laws
import ./proofs.bend as P
import ./roundtrip-proof.bend as Roundtrip
import ./codec-model.bend as C
import ./endian-proof.bend as Endian
import ./alignment-proof.bend as Alignment
import ./frame-proof.bend as Frame
import ./list-access-proof.bend as Access
import ./list-roundtrip-proof.bend as ListRoundtrip
import ./map-proof.bend as Map
import ./fold-proof.bend as Fold
import ./slice-proof.bend as Slice
import ./concat-proof.bend as Concat
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../lemmas/lemmas.bend as L

def Laws.new_zeros():
  {==}

def Laws.list_roundtrip(xs,limit,word_limit,h):
  ListRoundtrip.with_limit(xs,limit,word_limit,h)

def Laws.get_list(a,valid,i):
  Access.well_packed(a,valid,i)

def Laws.get_after_set(a, i, v, h):
  P.get_after_set(a, i, v, h)

def Laws.set_keeps_others(a,valid,i,j,v,different):
  Frame.well_packed(a,valid,i,j,v,different)

def Laws.set_past_len(a,i,v,h):
  A.F32Array{+n,buf} = a
  %Equal.sym(Bool,U32.is_lt(i,n),False{},h) : {A.set.if(_,n,buf,i,v) == A.F32Array{n,buf} : A.F32Array}
  {==}

def Laws.slice_matches_list(a,start,count,valid,fits):
  Slice.well_packed(a,start,count,valid,L.pow2(32n),{==},fits)

def Laws.concat_matches_list(xs,valid,fits):
  Concat.transport(xs,L.pow2(32n),{==},valid)(fits)

def Laws.map_matches_list(f,a,valid,limit,word_limit,fit):
  Map.with_limit(~f,a,valid,limit,word_limit,fit)

def Laws.map_keeps_tail():
  {==}

def Laws.fold_matches_list(T,f,a,acc,valid):
  Fold.well_packed(~T,~f,a,acc,valid)

def Laws.zip_pairs():
  {==}

def Laws.zip_gives_b_back():
  {==}

def Laws.to_bytes_le():
  {==}

def Laws.to_bytes_be():
  {==}

def Laws.from_bytes_le():
  {==}

def Laws.from_bytes_be():
  {==}

def Laws.from_bytes_alignment_le(b):
  Bytes.Bytes{+n,buf} = b
  Alignment.model(~A.of_bits,n,buf)

def Laws.from_bytes_alignment_be(b):
  Bytes.Bytes{+n,buf} = b
  Alignment.model(~A.of_bits.be,n,buf)

def Laws.bytes_roundtrip_le(a, h):
  Roundtrip.roundtrip(~A.to_bits, ~A.of_bits, ~A.from_bytes.le, ~C.from_bytes_le, ~C.bits_roundtrip, a, h)

def Laws.bytes_roundtrip_be(a, h):
  Roundtrip.roundtrip(~A.to_bits.be, ~A.of_bits.be, ~A.from_bytes.be, ~C.from_bytes_be, ~Endian.roundtrip, a, h)

def Laws.set_second_cell():
  {==}

def Laws.slice_aligned_tail():
  {==}

def Laws.zip_cells():
  {==}

def Laws.zip_keeps_tail():
  {==}

def Laws.from_bytes_tail():
  {==}
