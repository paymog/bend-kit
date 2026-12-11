import Base
import ./url.bend as Url
import ./LAWS.bend as Laws

import ./pct-roundtrip-proof.bend as Pct
import ./resolve-dots-proof.bend as Dots
import ./show-proof.bend as Show

def Laws.percent_path_roundtrip(s, octets):
  Pct.roundtrip(s, octets)

def Laws.absolute_roundtrip(a, valid):
  Show.parse(a, valid)

def Laws.resolve_absolute_roundtrip(base, a, valid):
  Show.resolves(base, a, valid)

def Laws.resolve_local_dot_free(ref, base, local):
  Dots.resolve(ref, base, local)

def Laws.form_space():
  {==}

def Laws.pct_space():
  {==}

def Laws.abs_basic():
  {==}

def Laws.abs_full():
  {==}

def Laws.abs_query_only():
  {==}

def Laws.abs_empty_port():
  {==}

def Laws.abs_userinfo_rejects():
  {==}

def Laws.abs_empty_host_rejects():
  {==}

def Laws.abs_port_range_rejects():
  {==}

def Laws.abs_port_digits_rejects():
  {==}

def Laws.abs_relative_rejects():
  {==}

def Laws.abs_unknown_scheme_rejects():
  {==}

def Laws.resolve_g():
  {==}

def Laws.resolve_dot_g():
  {==}

def Laws.resolve_g_slash():
  {==}

def Laws.resolve_abs_path():
  {==}

def Laws.resolve_net_path():
  {==}

def Laws.resolve_query():
  {==}

def Laws.resolve_g_query():
  {==}

def Laws.resolve_frag():
  {==}

def Laws.resolve_g_frag():
  {==}

def Laws.resolve_g_query_frag():
  {==}

def Laws.resolve_semi():
  {==}

def Laws.resolve_g_semi():
  {==}

def Laws.resolve_empty():
  {==}

def Laws.resolve_dot():
  {==}

def Laws.resolve_dot_slash():
  {==}

def Laws.resolve_up():
  {==}

def Laws.resolve_up_slash():
  {==}

def Laws.resolve_up_g():
  {==}

def Laws.resolve_up2():
  {==}

def Laws.resolve_up2_slash():
  {==}

def Laws.resolve_up2_g():
  {==}

def Laws.resolve_ab_up3_g():
  {==}

def Laws.resolve_ab_up4_g():
  {==}

def Laws.resolve_ab_root_dot():
  {==}

def Laws.resolve_ab_root_up():
  {==}

def Laws.resolve_ab_g_dot():
  {==}

def Laws.resolve_ab_dot_g():
  {==}

def Laws.resolve_ab_g_dotdot():
  {==}

def Laws.resolve_ab_dotdot_g():
  {==}

def Laws.resolve_ab_dot_up_g():
  {==}

def Laws.resolve_ab_g_dot_end():
  {==}

def Laws.resolve_ab_g_dot_h():
  {==}

def Laws.resolve_ab_g_up_h():
  {==}

def Laws.resolve_ab_params_dot():
  {==}

def Laws.resolve_ab_params_up():
  {==}

def Laws.resolve_ab_query_dots():
  {==}

def Laws.resolve_absolute():
  {==}

def Laws.resolve_other_scheme():
  {==}
