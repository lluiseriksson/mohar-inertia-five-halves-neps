import verify_zero_float as vzf

def test_witness_ladder():
    res = vzf.check_witness_ladder()
    assert res["r9_exp5_2"]["k_poly_asc"] == [4, -49, 107, -93, 31]
    assert res["r9_exp5_2"]["non_singular_all_m_ge_2"] is True
    assert res["r10_lift_B_size"] == 577
    assert res["r10_spectral_iso_m2_m3"] is True

def test_chebyshev_markov_duality():
    res = vzf.check_chebyshev_markov_duality()
    assert len(res["exact_primal_dual_certs"]) == 4
    assert res["strictly_below_3"] is True

def test_simplicial_and_schur():
    res = vzf.check_simplicial_and_schur()
    assert res["simplicial_chi"]["S2_oct"] == 1
    assert len(res["schur_Wm_verified"]) == 4

def test_zero_float_ast():
    res = vzf.self_ast_zero_float_audit()
    assert res["ast_zero_float_pass"] is True
