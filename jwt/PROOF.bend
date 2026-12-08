import Base
import ./LAWS.bend as Laws
import ./pure.bend as Jwt
import ./spec-proof.bend as Spec
import ./b64u-proof.bend as B64u

def Laws.b64u_rfc_header():
  {==}

def Laws.b64u_rfc_signature():
  {==}

def Laws.b64u_url_alphabet():
  {==}

def Laws.b64u_unpadded():
  {==}

def Laws.b64u_rejects_padding():
  {==}

def Laws.b64u_rejects_std_alphabet():
  {==}

def Laws.b64u_rejects_pad_bits():
  {==}

def Laws.b64u_rejects_one_char_group():
  {==}

def Laws.secs_whole():
  {==}

def Laws.secs_fraction_up():
  {==}

def Laws.secs_zero_fraction():
  {==}

def Laws.secs_cap():
  {==}

def Laws.secs_negative():
  {==}

def Laws.secs_exponent():
  {==}

def Laws.rfc_before_exp():
  {==}

def Laws.rfc_at_exp():
  {==}

def Laws.rfc_leeway():
  {==}

def Laws.rfc_past_leeway():
  {==}

def Laws.rfc_iss():
  {==}

def Laws.rfc_wrong_iss():
  {==}

def Laws.rfc_missing_aud():
  {==}

def Laws.alg_missing():
  {==}

def Laws.header_dup():
  {==}

def Laws.header_crit():
  {==}

def Laws.header_b64():
  {==}

def Laws.aud_in_array():
  {==}

def Laws.aud_wrong():
  {==}

def Laws.aud_unwanted():
  {==}

def Laws.aud_string():
  {==}

def Laws.nbf_early():
  {==}

def Laws.nbf_reached():
  {==}

def Laws.nbf_leeway():
  {==}

def Laws.iat_future():
  {==}

def Laws.exp_fraction_valid():
  {==}

def Laws.exp_fraction_expired():
  {==}

def Laws.exp_string():
  {==}

def Laws.exp_exponent():
  {==}

def Laws.claims_not_object():
  {==}

def Laws.two_segments():
  {==}

def Laws.padded_segment():
  {==}

def Laws.jwks_rsa_sig_key():
  {==}

def Laws.jwks_ec_p256():
  {==}

def Laws.jwks_kty_mismatch():
  {==}

def Laws.jwks_no_oct():
  {==}

def Laws.jwks_unknown_kid():
  {==}
