import Base
import ./LAWS.bend as Laws
import ./xml-char-proof.bend as XmlChar
import ./pure.bend as Sigv4
import ./sign-framing-proof.bend as Framing
import ./header-normalization-proof.bend as Header
import ./query-normalization-proof.bend as Query

def Laws.canonical_normalization(service,method,path,q1,q2,a,b,hash,query_edits,header_edits,qs,hs):
  +uri = Sigv4.uri(service,path)
  +p1 = Sigv4.query(q1)
  +a1 = Sigv4.headers(a)
  +a2 = Sigv4.headers(b)
  %Query.query(query_edits,q1,q2,qs) :
    {Sigv4.canonical(service,method,path,q1,a,hash) ==
      method ++ "\n" ++ uri ++ "\n" ++ _ ++ "\n" ++ Sigv4.lines(a2) ++ "\n" ++ String.join(Sigv4.names(a2),";") ++ "\n" ++ hash : String}
  Equal.cong(Header.Fields(),String,(headers =>
    +h = headers
    method ++ "\n" ++ uri ++ "\n" ++ p1 ++ "\n" ++ Sigv4.lines(h) ++ "\n" ++ String.join(Sigv4.names(h),";") ++ "\n" ++ hash),
    a1,a2,Header.headers(header_edits,a,b,hs))

def Laws.string_to_sign_injective(d1, s1, h1, d2, s2, h2, ld1, ls1, ld2, ls2, same):
  +m1 = Sigv4.to_sign(d1, s1, h1)
  +m2 = Sigv4.to_sign(d2, s2, h2)
  Equal.trans(String & (String & String), (d1, (s1, h1)), Framing.recover(m1), (d2, (s2, h2)),
    Equal.sym(String & (String & String), Framing.recover(m1), (d1, (s1, h1)), Framing.recover_exact(d1, s1, h1, ld1, ls1)),
    Equal.trans(String & (String & String), Framing.recover(m1), Framing.recover(m2), (d2, (s2, h2)),
      Equal.cong(String, String & (String & String), Framing.recover, m1, m2, same),
      Framing.recover_exact(d2, s2, h2, ld2, ls2)))

def Laws.xml_decimal_char_exact(c):
  XmlChar.decimal(c)

def Laws.get_vanilla_creq():
  {==}

def Laws.get_vanilla_sts():
  {==}

def Laws.get_vanilla_query_order_key_case_creq():
  {==}

def Laws.get_vanilla_query_order_key_case_sts():
  {==}

def Laws.get_vanilla_query_order_value_creq():
  {==}

def Laws.get_vanilla_query_order_value_sts():
  {==}

def Laws.get_vanilla_query_unreserved_creq():
  {==}

def Laws.get_vanilla_query_unreserved_sts():
  {==}

def Laws.get_vanilla_utf8_query_creq():
  {==}

def Laws.get_vanilla_utf8_query_sts():
  {==}

def Laws.get_vanilla_empty_query_key_creq():
  {==}

def Laws.get_vanilla_empty_query_key_sts():
  {==}

def Laws.get_unreserved_creq():
  {==}

def Laws.get_unreserved_sts():
  {==}

def Laws.get_utf8_creq():
  {==}

def Laws.get_utf8_sts():
  {==}

def Laws.get_header_value_trim_creq():
  {==}

def Laws.get_header_value_trim_sts():
  {==}

def Laws.get_space_creq():
  {==}

def Laws.get_space_sts():
  {==}

def Laws.get_slash_creq():
  {==}

def Laws.get_slash_sts():
  {==}

def Laws.get_slash_dot_slash_creq():
  {==}

def Laws.get_slash_dot_slash_sts():
  {==}

def Laws.post_vanilla_query_creq():
  {==}

def Laws.post_vanilla_query_sts():
  {==}

def Laws.post_x_www_form_urlencoded_creq():
  {==}

def Laws.post_x_www_form_urlencoded_sts():
  {==}

def Laws.post_sts_header_before_creq():
  {==}

def Laws.post_sts_header_before_sts():
  {==}

def Laws.s3_lifecycle_creq():
  {==}

def Laws.s3_list_creq():
  {==}

def Laws.s3_presign_query():
  {==}

def Laws.presign_token_query():
  {==}

def Laws.authorization_header():
  {==}

def Laws.uri_s3_as_sent():
  {==}

def Laws.uri_s3_reencodes():
  {==}

def Laws.uri_s3_raw_utf8():
  {==}

def Laws.uri_dots():
  {==}

def Laws.uri_dots_pop_all():
  {==}

def Laws.uri_non_s3_wire_escape():
  {==}

def Laws.uri_empty():
  {==}

def Laws.query_dup_keys():
  {==}

def Laws.query_value_eq():
  {==}

def Laws.query_bad_escape():
  {==}

def Laws.encode_key():
  {==}

def Laws.encode_value():
  {==}

def Laws.header_dup_trim():
  {==}

def Laws.xml_namespace():
  {==}

def Laws.xml_nested():
  {==}

def Laws.xml_attributes_self_close():
  {==}

def Laws.xml_named_entities():
  {==}

def Laws.xml_numeric_entities():
  {==}

def Laws.xml_numeric_overflow_hex():
  {==}

def Laws.xml_numeric_overflow_decimal():
  {==}

def Laws.xml_numeric_empty_hex():
  {==}

def Laws.xml_numeric_empty_decimal():
  {==}

def Laws.xml_numeric_zero_hex():
  {==}

def Laws.xml_numeric_zero_decimal():
  {==}

def Laws.xml_numeric_surrogate_start_hex():
  {==}

def Laws.xml_numeric_surrogate_end_hex():
  {==}

def Laws.xml_numeric_surrogate_start_decimal():
  {==}

def Laws.xml_numeric_surrogate_end_decimal():
  {==}

def Laws.xml_numeric_above_unicode_hex():
  {==}

def Laws.xml_numeric_above_unicode_decimal():
  {==}

def Laws.xml_numeric_control_hex():
  {==}

def Laws.xml_numeric_control_decimal():
  {==}

def Laws.xml_numeric_fffe_hex():
  {==}

def Laws.xml_numeric_ffff_hex():
  {==}

def Laws.xml_numeric_fffe_decimal():
  {==}

def Laws.xml_numeric_ffff_decimal():
  {==}

def Laws.xml_numeric_boundaries_decimal():
  {==}

def Laws.xml_numeric_boundaries_hex():
  {==}

def Laws.xml_comment():
  {==}

def Laws.xml_cdata():
  {==}

def Laws.xml_instruction():
  {==}

def Laws.xml_mismatched():
  {==}

def Laws.xml_unclosed():
  {==}

def Laws.xml_extra_close():
  {==}

def Laws.xml_unknown_entity():
  {==}

def Laws.xml_bad_numeric_entity():
  {==}

def Laws.xml_unfinished_entity():
  {==}

def Laws.xml_unfinished_comment():
  {==}

def Laws.xml_unfinished_cdata():
  {==}

def Laws.xml_unfinished_attribute():
  {==}

def Laws.xml_unfinished_instruction():
  {==}

def Laws.xml_s3_error():
  {==}

def Laws.xml_s3_error_missing_fields():
  {==}

def Laws.xml_s3_error_malformed():
  {==}

def Laws.xml_s3_list():
  {==}

def Laws.xml_s3_list_empty():
  {==}

def Laws.xml_s3_list_complete():
  {==}

def Laws.xml_s3_list_missing_token():
  {==}

def Laws.xml_s3_list_wrong_root():
  {==}

def Laws.xml_s3_list_malformed():
  {==}
