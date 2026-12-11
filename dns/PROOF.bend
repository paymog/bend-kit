import Base
import ./pure.bend as Dns
import ./LAWS.bend as Laws
import ./answer-header-proof.bend as Header
import ./answer-record-proof.bend as Record

def Laws.answer_wrong_id_any(id, packet, mismatch):
  Header.wrong_id(id, packet, mismatch)

def Laws.answer_requires_valid_header(id, packet, addressed):
  Header.answer_header(id, packet, addressed)

def Laws.answer_record_requires_in_bounds_a_rdata(ty, class, length, addressed):
  Record.record.len(ty, class, length, addressed)

def Laws.query_wire():
  {==}

def Laws.query_fqdn():
  {==}

def Laws.query_empty_label():
  {==}

def Laws.query_long_label():
  {==}

def Laws.query_non_ascii():
  {==}

def Laws.query_name_255():
  {==}

def Laws.query_name_256():
  {==}

def Laws.answer_a():
  {==}

def Laws.answer_cname_then_a():
  {==}

def Laws.answer_wrong_id():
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

def Laws.nameserver_first():
  {==}

def Laws.nameserver_none():
  {==}

def Laws.nameservers_two():
  {==}

def Laws.hosts_hit():
  {==}

def Laws.hosts_miss():
  {==}

def Laws.resolve_ipv6_literal():
  {==}

def Laws.resolve_localhost():
  {==}

def Laws.hosts_ipv6():
  {==}
