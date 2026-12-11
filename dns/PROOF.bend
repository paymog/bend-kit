import Base
import ./pure.bend as Dns
import ./LAWS.bend as Laws
import ./answer-header-proof.bend as Header
import ./answer-record-proof.bend as Record
import ./query-validity-proof.bend as Query
import ./query-readback-proof.bend as Readback
import ./response-roundtrip-proof.bend as Response
import ./answer-bounds-proof.bend as Bounds

def Laws.answer_wrong_id_any(id, packet, mismatch):
  Header.wrong_id(id, packet, mismatch)

def Laws.answer_requires_valid_header(id, packet, addressed):
  Header.answer_header(id, packet, addressed)

def Laws.answer_record_requires_in_bounds_a_rdata(ty, class, length, addressed):
  Record.record.len(ty, class, length, addressed)

def Laws.answer_selects_first_in_bounds_a_record(id,packet,addressed):
  Bounds.answer(id,packet,addressed)

def Laws.packet_read_in_bounds(size,cursor,got):
  Record.read.bounded(size,cursor,got)

def Laws.query_accepts_valid_host_names(id,name):
  Query.accepted(id,name)

def Laws.query_roundtrip(id,name,id16,valid):
  Readback.roundtrip(id,name,id16,valid)

def Laws.response_roundtrip(id,name,ip,id16,valid):
  Response.roundtrip(id,name,ip,id16,valid)

def Laws.query_wire():
  {==}

def Laws.query_fqdn():
  {==}

def Laws.answer_a():
  {==}

def Laws.answer_cname_then_a():
  {==}

def Laws.answer_nxdomain():
  {==}

def Laws.answer_truncated():
  {==}

def Laws.answer_not_response():
  {==}

def Laws.answer_short_rdata():
  {==}

def Laws.answer_no_a():
  {==}

