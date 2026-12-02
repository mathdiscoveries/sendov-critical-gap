/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SendovGap

/-!
# SendovGap.Verify

Pure-kernel declaration & axiom audit covering 100% of public declarations
across every module of `SendovGap` (`Defs`, `Basic`, `QuarticCert`, `CubicAndQuartic`,
`MillerCert`, `MillerRefutation`, `BoundaryAndWindows`, `Supporting`, `PackedHorner`,
`CompanionAnalytic`, `CompanionCertA`, `CompanionCertB`, `CompanionCertC`,
`CompanionCertD`, `CompanionTwoChannel`).
-/

-- === Basic.lean (74 public declarations) ===
#check @SendovGap.HasUnitDiskRoots
#print axioms SendovGap.HasUnitDiskRoots
#check @SendovGap.SatisfiesSendovGap
#print axioms SendovGap.SatisfiesSendovGap
#check @SendovGap.IsValidSendovGapConst
#print axioms SendovGap.IsValidSendovGapConst
#check @SendovGap.polarQuad
#print axioms SendovGap.polarQuad
#check @SendovGap.originQuad
#print axioms SendovGap.originQuad
#check @SendovGap.originA
#print axioms SendovGap.originA
#check @SendovGap.originB
#print axioms SendovGap.originB
#check @SendovGap.originK
#print axioms SendovGap.originK
#check @SendovGap.list_prod_map_eq_fin_prod
#print axioms SendovGap.list_prod_map_eq_fin_prod
#check @SendovGap.list_sum_map_range
#print axioms SendovGap.list_sum_map_range
#check @SendovGap.gauss_lucas_unit_disk
#print axioms SendovGap.gauss_lucas_unit_disk
#check @SendovGap.exists_fin_factorization
#print axioms SendovGap.exists_fin_factorization
#check @SendovGap.exists_roots_and_crit_tuples
#print axioms SendovGap.exists_roots_and_crit_tuples
#check @SendovGap.derivative_prod_X_sub_C
#print axioms SendovGap.derivative_prod_X_sub_C
#check @SendovGap.coeff_prod_X_sub_C_pred
#print axioms SendovGap.coeff_prod_X_sub_C_pred
#check @SendovGap.sum_inv_sub_crit_eq_two_mul_sum_inv_sub_root
#print axioms SendovGap.sum_inv_sub_crit_eq_two_mul_sum_inv_sub_root
#check @SendovGap.satisfiesSendovGap_zero
#print axioms SendovGap.satisfiesSendovGap_zero
#check @SendovGap.half_le_re_inv_one_sub
#print axioms SendovGap.half_le_re_inv_one_sub
#check @SendovGap.satisfiesSendovGap_one
#print axioms SendovGap.satisfiesSendovGap_one
#check @SendovGap.real_unit_disk_defect
#print axioms SendovGap.real_unit_disk_defect
#check @SendovGap.cohn_SC2_general
#print axioms SendovGap.cohn_SC2_general
#check @SendovGap.polarQuad_ge_sq
#print axioms SendovGap.polarQuad_ge_sq
#check @SendovGap.polarQuad_nonneg
#print axioms SendovGap.polarQuad_nonneg
#check @SendovGap.polarQuad_mono_x
#print axioms SendovGap.polarQuad_mono_x
#check @SendovGap.originQuad_ge_sq
#print axioms SendovGap.originQuad_ge_sq
#check @SendovGap.integral_eval_derivative_line
#print axioms SendovGap.integral_eval_derivative_line
#check @SendovGap.polar_channel_complex_identity
#print axioms SendovGap.polar_channel_complex_identity
#check @SendovGap.polar_channel_P_R
#print axioms SendovGap.polar_channel_P_R
#check @SendovGap.polar_channel_scalar_bound
#print axioms SendovGap.polar_channel_scalar_bound
#check @SendovGap.maclaurin_m_sub_one_le
#print axioms SendovGap.maclaurin_m_sub_one_le
#check @SendovGap.origin_channel_tangent_elim
#print axioms SendovGap.origin_channel_tangent_elim
#check @SendovGap.origin_F_hasDerivAt
#print axioms SendovGap.origin_F_hasDerivAt
#check @SendovGap.origin_channel_exact
#print axioms SendovGap.origin_channel_exact
#check @SendovGap.rootCentroid
#print axioms SendovGap.rootCentroid
#check @SendovGap.rootTwoVarianceSq
#print axioms SendovGap.rootTwoVarianceSq
#check @SendovGap.rootTwoVarianceSq_le
#print axioms SendovGap.rootTwoVarianceSq_le
#check @SendovGap.borcea_algebraic_identity
#print axioms SendovGap.borcea_algebraic_identity
#check @SendovGap.borcea_two_variance_implies_inv_n
#print axioms SendovGap.borcea_two_variance_implies_inv_n
#check @SendovGap.qPolyEval
#print axioms SendovGap.qPolyEval
#check @SendovGap.bernsteinCoeffs01
#print axioms SendovGap.bernsteinCoeffs01
#check @SendovGap.qPolyEval_eq_sum
#print axioms SendovGap.qPolyEval_eq_sum
#check @SendovGap.choose_bernstein_id
#print axioms SendovGap.choose_bernstein_id
#check @SendovGap.qPolyEval_eq_bernstein_sum
#print axioms SendovGap.qPolyEval_eq_bernstein_sum
#check @SendovGap.list_getD_mem
#print axioms SendovGap.list_getD_mem
#check @SendovGap.bernstein_nonneg_of_coeffs_nonneg
#print axioms SendovGap.bernstein_nonneg_of_coeffs_nonneg
#check @SendovGap.zPolyEval
#print axioms SendovGap.zPolyEval
#check @SendovGap.zPolyAdd
#print axioms SendovGap.zPolyAdd
#check @SendovGap.zPolyScale
#print axioms SendovGap.zPolyScale
#check @SendovGap.zPolySub
#print axioms SendovGap.zPolySub
#check @SendovGap.zPolyMul
#print axioms SendovGap.zPolyMul
#check @SendovGap.zPolyPow
#print axioms SendovGap.zPolyPow
#check @SendovGap.zPolyComposeHomog
#print axioms SendovGap.zPolyComposeHomog
#check @SendovGap.zBernsteinCoeffs
#print axioms SendovGap.zBernsteinCoeffs
#check @SendovGap.zBernsteinPosOn
#print axioms SendovGap.zBernsteinPosOn
#check @SendovGap.zBernsteinNonnegOn
#print axioms SendovGap.zBernsteinNonnegOn
#check @SendovGap.zPolyDiv1mXStep
#print axioms SendovGap.zPolyDiv1mXStep
#check @SendovGap.zPolyDiv1mX
#print axioms SendovGap.zPolyDiv1mX
#check @SendovGap.zPolyTrimAux
#print axioms SendovGap.zPolyTrimAux
#check @SendovGap.zPolyTrim
#print axioms SendovGap.zPolyTrim
#check @SendovGap.zPolyEval_add
#print axioms SendovGap.zPolyEval_add
#check @SendovGap.zPolyEval_scale
#print axioms SendovGap.zPolyEval_scale
#check @SendovGap.zPolyEval_sub
#print axioms SendovGap.zPolyEval_sub
#check @SendovGap.zPolyEval_mul
#print axioms SendovGap.zPolyEval_mul
#check @SendovGap.zPolyEval_pow
#print axioms SendovGap.zPolyEval_pow
#check @SendovGap.zPolyEval_append
#print axioms SendovGap.zPolyEval_append
#check @SendovGap.zPolyEval_trimAux_reverse
#print axioms SendovGap.zPolyEval_trimAux_reverse
#check @SendovGap.zPolyEval_trim
#print axioms SendovGap.zPolyEval_trim
#check @SendovGap.zPolyEval_composeHomog
#print axioms SendovGap.zPolyEval_composeHomog
#check @SendovGap.zPolyEval_eq_sum
#print axioms SendovGap.zPolyEval_eq_sum
#check @SendovGap.zPolyEval_eq_zBernstein_sum
#print axioms SendovGap.zPolyEval_eq_zBernstein_sum
#check @SendovGap.zPolyEval_pos_of_zBernsteinPosOn
#print axioms SendovGap.zPolyEval_pos_of_zBernsteinPosOn
#check @SendovGap.zPolyEval_nonneg_of_zBernsteinNonnegOn
#print axioms SendovGap.zPolyEval_nonneg_of_zBernsteinNonnegOn
#check @SendovGap.zPolyEval_of_div1mX_eq
#print axioms SendovGap.zPolyEval_of_div1mX_eq

-- === QuarticCert.lean (84 public declarations) ===
#check @SendovGap.SPoly
#print axioms SendovGap.SPoly
#check @SendovGap.SPoly.eval
#print axioms SendovGap.SPoly.eval
#check @SendovGap.SPoly.ofInt
#print axioms SendovGap.SPoly.ofInt
#check @SendovGap.SPoly.ofRat
#print axioms SendovGap.SPoly.ofRat
#check @SendovGap.SPoly.varX
#print axioms SendovGap.SPoly.varX
#check @SendovGap.SPoly.add
#print axioms SendovGap.SPoly.add
#check @SendovGap.SPoly.scale
#print axioms SendovGap.SPoly.scale
#check @SendovGap.SPoly.scaleQ
#print axioms SendovGap.SPoly.scaleQ
#check @SendovGap.SPoly.sub
#print axioms SendovGap.SPoly.sub
#check @SendovGap.SPoly.mul
#print axioms SendovGap.SPoly.mul
#check @SendovGap.SPoly.sq
#print axioms SendovGap.SPoly.sq
#check @SendovGap.SPoly.pow
#print axioms SendovGap.SPoly.pow
#check @SendovGap.SPoly.posOn
#print axioms SendovGap.SPoly.posOn
#check @SendovGap.SPoly.nonnegOn
#print axioms SendovGap.SPoly.nonnegOn
#check @SendovGap.SPoly.div1mXPosOn
#print axioms SendovGap.SPoly.div1mXPosOn
#check @SendovGap.SPoly.eval_ofInt
#print axioms SendovGap.SPoly.eval_ofInt
#check @SendovGap.SPoly.eval_ofRat
#print axioms SendovGap.SPoly.eval_ofRat
#check @SendovGap.SPoly.eval_varX
#print axioms SendovGap.SPoly.eval_varX
#check @SendovGap.SPoly.eval_scale
#print axioms SendovGap.SPoly.eval_scale
#check @SendovGap.SPoly.eval_scaleQ
#print axioms SendovGap.SPoly.eval_scaleQ
#check @SendovGap.SPoly.eval_add
#print axioms SendovGap.SPoly.eval_add
#check @SendovGap.SPoly.den_pos_add
#print axioms SendovGap.SPoly.den_pos_add
#check @SendovGap.SPoly.den_pos_scale
#print axioms SendovGap.SPoly.den_pos_scale
#check @SendovGap.SPoly.den_pos_scaleQ
#print axioms SendovGap.SPoly.den_pos_scaleQ
#check @SendovGap.SPoly.den_pos_sub
#print axioms SendovGap.SPoly.den_pos_sub
#check @SendovGap.SPoly.den_pos_mul
#print axioms SendovGap.SPoly.den_pos_mul
#check @SendovGap.SPoly.den_pos_pow
#print axioms SendovGap.SPoly.den_pos_pow
#check @SendovGap.SPoly.eval_sub
#print axioms SendovGap.SPoly.eval_sub
#check @SendovGap.SPoly.eval_mul
#print axioms SendovGap.SPoly.eval_mul
#check @SendovGap.SPoly.eval_sq
#print axioms SendovGap.SPoly.eval_sq
#check @SendovGap.SPoly.eval_pow
#print axioms SendovGap.SPoly.eval_pow
#check @SendovGap.SPoly.eval_pos_of_posOn
#print axioms SendovGap.SPoly.eval_pos_of_posOn
#check @SendovGap.SPoly.eval_nonneg_of_nonnegOn
#print axioms SendovGap.SPoly.eval_nonneg_of_nonnegOn
#check @SendovGap.SPoly.eval_pos_of_div1mXPosOn
#print axioms SendovGap.SPoly.eval_pos_of_div1mXPosOn
#check @SendovGap.q4_aP
#print axioms SendovGap.q4_aP
#check @SendovGap.q4_one
#print axioms SendovGap.q4_one
#check @SendovGap.q4_oneMA
#print axioms SendovGap.q4_oneMA
#check @SendovGap.q4_oneMA2
#print axioms SendovGap.q4_oneMA2
#check @SendovGap.q4_R
#print axioms SendovGap.q4_R
#check @SendovGap.q4_a2
#print axioms SendovGap.q4_a2
#check @SendovGap.q4_a3
#print axioms SendovGap.q4_a3
#check @SendovGap.q4_R2
#print axioms SendovGap.q4_R2
#check @SendovGap.q4_R3
#print axioms SendovGap.q4_R3
#check @SendovGap.q4_C0
#print axioms SendovGap.q4_C0
#check @SendovGap.q4_C1
#print axioms SendovGap.q4_C1
#check @SendovGap.q4_C2
#print axioms SendovGap.q4_C2
#check @SendovGap.q4_D0
#print axioms SendovGap.q4_D0
#check @SendovGap.q4_D1
#print axioms SendovGap.q4_D1
#check @SendovGap.q4_D2
#print axioms SendovGap.q4_D2
#check @SendovGap.q4_H0
#print axioms SendovGap.q4_H0
#check @SendovGap.q4_H1
#print axioms SendovGap.q4_H1
#check @SendovGap.q4_H2
#print axioms SendovGap.q4_H2
#check @SendovGap.q4_xtPoly
#print axioms SendovGap.q4_xtPoly
#check @SendovGap.q4_dPoly
#print axioms SendovGap.q4_dPoly
#check @SendovGap.q4_polarSecantMargin
#print axioms SendovGap.q4_polarSecantMargin
#check @SendovGap.checkPolarSecantQ4
#print axioms SendovGap.checkPolarSecantQ4
#check @SendovGap.q4_A
#print axioms SendovGap.q4_A
#check @SendovGap.q4_BR
#print axioms SendovGap.q4_BR
#check @SendovGap.q4_Dp
#print axioms SendovGap.q4_Dp
#check @SendovGap.q4_cJMargin
#print axioms SendovGap.q4_cJMargin
#check @SendovGap.q4_originMargin
#print axioms SendovGap.q4_originMargin
#check @SendovGap.checkPolarOriginPiece
#print axioms SendovGap.checkPolarOriginPiece
#check @SendovGap.SLin
#print axioms SendovGap.SLin
#check @SendovGap.SQuad
#print axioms SendovGap.SQuad
#check @SendovGap.sLinMul
#print axioms SendovGap.sLinMul
#check @SendovGap.sQuadAdd
#print axioms SendovGap.sQuadAdd
#check @SendovGap.sQuadSub
#print axioms SendovGap.sQuadSub
#check @SendovGap.q4_case2TotQuad
#print axioms SendovGap.q4_case2TotQuad
#check @SendovGap.checkCase2Signs
#print axioms SendovGap.checkCase2Signs
#check @SendovGap.checkCase2Endpoint
#print axioms SendovGap.checkCase2Endpoint
#check @SendovGap.q4_case1Triple
#print axioms SendovGap.q4_case1Triple
#check @SendovGap.checkPolarGoldenPiece
#print axioms SendovGap.checkPolarGoldenPiece
#check @SendovGap.q4_cert_piece1
#print axioms SendovGap.q4_cert_piece1
#check @SendovGap.q4_cert_piece2
#print axioms SendovGap.q4_cert_piece2
#check @SendovGap.q4_cert_piece3
#print axioms SendovGap.q4_cert_piece3
#check @SendovGap.q4_cert_piece4
#print axioms SendovGap.q4_cert_piece4
#check @SendovGap.q4_cert_piece5
#print axioms SendovGap.q4_cert_piece5
#check @SendovGap.q4_cert_piece6
#print axioms SendovGap.q4_cert_piece6
#check @SendovGap.q4_cert_piece7
#print axioms SendovGap.q4_cert_piece7
#check @SendovGap.q4_cert_piece8
#print axioms SendovGap.q4_cert_piece8
#check @SendovGap.q4_cert_piece9
#print axioms SendovGap.q4_cert_piece9
#check @SendovGap.q4_cert_piece10
#print axioms SendovGap.q4_cert_piece10
#check @SendovGap.q4_cert_piece11
#print axioms SendovGap.q4_cert_piece11
#check @SendovGap.q4_cert_piece12
#print axioms SendovGap.q4_cert_piece12

-- === CubicAndQuartic.lean (72 public declarations) ===
#check @SendovGap.cubic_polar_sos_identity
#print axioms SendovGap.cubic_polar_sos_identity
#check @SendovGap.cubic_polar_bernstein_coeffs
#print axioms SendovGap.cubic_polar_bernstein_coeffs
#check @SendovGap.cubic_sendov_gap_one_third
#print axioms SendovGap.cubic_sendov_gap_one_third
#check @SendovGap.cubicSharpPoly
#print axioms SendovGap.cubicSharpPoly
#check @SendovGap.unit_circle_roots_of_quad
#print axioms SendovGap.unit_circle_roots_of_quad
#check @SendovGap.cubicSharpPoly_hasUnitDiskRoots
#print axioms SendovGap.cubicSharpPoly_hasUnitDiskRoots
#check @SendovGap.cubicSharpPoly_crit_dist_sq
#print axioms SendovGap.cubicSharpPoly_crit_dist_sq
#check @SendovGap.cubic_sharpness_at_999_1000
#print axioms SendovGap.cubic_sharpness_at_999_1000
#check @SendovGap.cubic_sendov_gap_le_one_third
#print axioms SendovGap.cubic_sendov_gap_le_one_third
#check @SendovGap.cubic_sendov_gap_exact
#print axioms SendovGap.cubic_sendov_gap_exact
#check @SendovGap.quartic_scalar_polar_sos_identity
#print axioms SendovGap.quartic_scalar_polar_sos_identity
#check @SendovGap.quartic_P6_ge_89
#print axioms SendovGap.quartic_P6_ge_89
#check @SendovGap.quartic_sendov_gap_one_sixth
#print axioms SendovGap.quartic_sendov_gap_one_sixth
#check @SendovGap.quartic_golden_identity
#print axioms SendovGap.quartic_golden_identity
#check @SendovGap.rpow_three_halves_secant_le
#print axioms SendovGap.rpow_three_halves_secant_le
#check @SendovGap.quartic_polar_secant_majorant
#print axioms SendovGap.quartic_polar_secant_majorant
#check @SendovGap.quartic_polar_secant_at_cut
#print axioms SendovGap.quartic_polar_secant_at_cut
#check @SendovGap.quartic_origin_poly_at_cut
#print axioms SendovGap.quartic_origin_poly_at_cut
#check @SendovGap.q4_R_den_pos
#print axioms SendovGap.q4_R_den_pos
#check @SendovGap.q4_C0_den_pos
#print axioms SendovGap.q4_C0_den_pos
#check @SendovGap.q4_C1_den_pos
#print axioms SendovGap.q4_C1_den_pos
#check @SendovGap.q4_C2_den_pos
#print axioms SendovGap.q4_C2_den_pos
#check @SendovGap.q4_D0_den_pos
#print axioms SendovGap.q4_D0_den_pos
#check @SendovGap.q4_D1_den_pos
#print axioms SendovGap.q4_D1_den_pos
#check @SendovGap.q4_D2_den_pos
#print axioms SendovGap.q4_D2_den_pos
#check @SendovGap.q4_H0_den_pos
#print axioms SendovGap.q4_H0_den_pos
#check @SendovGap.q4_H1_den_pos
#print axioms SendovGap.q4_H1_den_pos
#check @SendovGap.q4_H2_den_pos
#print axioms SendovGap.q4_H2_den_pos
#check @SendovGap.q4_A_den_pos
#print axioms SendovGap.q4_A_den_pos
#check @SendovGap.q4_BR_den_pos
#print axioms SendovGap.q4_BR_den_pos
#check @SendovGap.q4_Dp_den_pos
#print axioms SendovGap.q4_Dp_den_pos
#check @SendovGap.q4_R_eval
#print axioms SendovGap.q4_R_eval
#check @SendovGap.q4_oneMA_eval
#print axioms SendovGap.q4_oneMA_eval
#check @SendovGap.q4_oneMA2_eval
#print axioms SendovGap.q4_oneMA2_eval
#check @SendovGap.q4_xtPoly_eval
#print axioms SendovGap.q4_xtPoly_eval
#check @SendovGap.q4_dPoly_eval
#print axioms SendovGap.q4_dPoly_eval
#check @SendovGap.q4_C0_eval
#print axioms SendovGap.q4_C0_eval
#check @SendovGap.q4_C1_eval
#print axioms SendovGap.q4_C1_eval
#check @SendovGap.q4_C2_eval
#print axioms SendovGap.q4_C2_eval
#check @SendovGap.q4_D0_eval
#print axioms SendovGap.q4_D0_eval
#check @SendovGap.q4_D1_eval
#print axioms SendovGap.q4_D1_eval
#check @SendovGap.q4_D2_eval
#print axioms SendovGap.q4_D2_eval
#check @SendovGap.q4_H0_eval
#print axioms SendovGap.q4_H0_eval
#check @SendovGap.q4_H1_eval
#print axioms SendovGap.q4_H1_eval
#check @SendovGap.q4_H2_eval
#print axioms SendovGap.q4_H2_eval
#check @SendovGap.q4_A_eval
#print axioms SendovGap.q4_A_eval
#check @SendovGap.q4_BR_eval
#print axioms SendovGap.q4_BR_eval
#check @SendovGap.q4_Dp_eval
#print axioms SendovGap.q4_Dp_eval
#check @SendovGap.q4_cJMargin_eval
#print axioms SendovGap.q4_cJMargin_eval
#check @SendovGap.q4_polarSecantMargin_eval
#print axioms SendovGap.q4_polarSecantMargin_eval
#check @SendovGap.q4_originMargin_eval
#print axioms SendovGap.q4_originMargin_eval
#check @SendovGap.quartic_polar_secant_cert_sound
#print axioms SendovGap.quartic_polar_secant_cert_sound
#check @SendovGap.quartic_polar_origin_cert_sound
#print axioms SendovGap.quartic_polar_origin_cert_sound
#check @SendovGap.quartic_u_perturbation_bounds
#print axioms SendovGap.quartic_u_perturbation_bounds
#check @SendovGap.quad_le_max_endpoints
#print axioms SendovGap.quad_le_max_endpoints
#check @SendovGap.quad_neg_on_unit_interval
#print axioms SendovGap.quad_neg_on_unit_interval
#check @SendovGap.sLinEval
#print axioms SendovGap.sLinEval
#check @SendovGap.sQuadEval
#print axioms SendovGap.sQuadEval
#check @SendovGap.sLinMul_eval
#print axioms SendovGap.sLinMul_eval
#check @SendovGap.sQuadAdd_eval
#print axioms SendovGap.sQuadAdd_eval
#check @SendovGap.sQuadSub_eval
#print axioms SendovGap.sQuadSub_eval
#check @SendovGap.SLinDenPos
#print axioms SendovGap.SLinDenPos
#check @SendovGap.SQuadDenPos
#print axioms SendovGap.SQuadDenPos
#check @SendovGap.sLinMul_denPos
#print axioms SendovGap.sLinMul_denPos
#check @SendovGap.sQuadAdd_denPos
#print axioms SendovGap.sQuadAdd_denPos
#check @SendovGap.sQuadSub_denPos
#print axioms SendovGap.sQuadSub_denPos
#check @SendovGap.sLinMul_eval_of_denPos
#print axioms SendovGap.sLinMul_eval_of_denPos
#check @SendovGap.sQuadAdd_eval_of_denPos
#print axioms SendovGap.sQuadAdd_eval_of_denPos
#check @SendovGap.sQuadSub_eval_of_denPos
#print axioms SendovGap.sQuadSub_eval_of_denPos
#check @SendovGap.quartic_polar_golden_cert_sound
#print axioms SendovGap.quartic_polar_golden_cert_sound
#check @SendovGap.quartic_sendov_gap_31_100
#print axioms SendovGap.quartic_sendov_gap_31_100
#check @SendovGap.quartic_two_channel_defeat_witness
#print axioms SendovGap.quartic_two_channel_defeat_witness

-- === MillerCert.lean (75 public declarations) ===
#check @SendovGap.zDerivAux
#print axioms SendovGap.zDerivAux
#check @SendovGap.zDeriv
#print axioms SendovGap.zDeriv
#check @SendovGap.zHomogEval
#print axioms SendovGap.zHomogEval
#check @SendovGap.zQuadFacPoly
#print axioms SendovGap.zQuadFacPoly
#check @SendovGap.zLinFacPoly
#print axioms SendovGap.zLinFacPoly
#check @SendovGap.zFacProd
#print axioms SendovGap.zFacProd
#check @SendovGap.zSchurCohnStep
#print axioms SendovGap.zSchurCohnStep
#check @SendovGap.zSchurCohnLoop
#print axioms SendovGap.zSchurCohnLoop
#check @SendovGap.zSchurCohnCheck
#print axioms SendovGap.zSchurCohnCheck
#check @SendovGap.checkRealWitness
#print axioms SendovGap.checkRealWitness
#check @SendovGap.ZI
#print axioms SendovGap.ZI
#check @SendovGap.ziAdd
#print axioms SendovGap.ziAdd
#check @SendovGap.ziSub
#print axioms SendovGap.ziSub
#check @SendovGap.ziMul
#print axioms SendovGap.ziMul
#check @SendovGap.ziConj
#print axioms SendovGap.ziConj
#check @SendovGap.ziNormSq
#print axioms SendovGap.ziNormSq
#check @SendovGap.ziScaleZ
#print axioms SendovGap.ziScaleZ
#check @SendovGap.ziPolyAdd
#print axioms SendovGap.ziPolyAdd
#check @SendovGap.ziPolyScale
#print axioms SendovGap.ziPolyScale
#check @SendovGap.ziPolyScaleZ
#print axioms SendovGap.ziPolyScaleZ
#check @SendovGap.ziPolyMul
#print axioms SendovGap.ziPolyMul
#check @SendovGap.ziPolyPow
#print axioms SendovGap.ziPolyPow
#check @SendovGap.ziDerivAux
#print axioms SendovGap.ziDerivAux
#check @SendovGap.ziDeriv
#print axioms SendovGap.ziDeriv
#check @SendovGap.ziHomogEval
#print axioms SendovGap.ziHomogEval
#check @SendovGap.ziLinFacPoly
#print axioms SendovGap.ziLinFacPoly
#check @SendovGap.ziFacProd
#print axioms SendovGap.ziFacProd
#check @SendovGap.ziSchurCohnStep
#print axioms SendovGap.ziSchurCohnStep
#check @SendovGap.ziSchurCohnLoop
#print axioms SendovGap.ziSchurCohnLoop
#check @SendovGap.ziSchurCohnCheck
#print axioms SendovGap.ziSchurCohnCheck
#check @SendovGap.checkQIWitness
#print axioms SendovGap.checkQIWitness
#check @SendovGap.millerCs_n4
#print axioms SendovGap.millerCs_n4
#check @SendovGap.millerQuads_n4
#print axioms SendovGap.millerQuads_n4
#check @SendovGap.millerLins_n4
#print axioms SendovGap.millerLins_n4
#check @SendovGap.miller_cert_n4
#print axioms SendovGap.miller_cert_n4
#check @SendovGap.millerCs_n5
#print axioms SendovGap.millerCs_n5
#check @SendovGap.millerQuads_n5
#print axioms SendovGap.millerQuads_n5
#check @SendovGap.millerLins_n5
#print axioms SendovGap.millerLins_n5
#check @SendovGap.miller_cert_n5
#print axioms SendovGap.miller_cert_n5
#check @SendovGap.millerCs_n6
#print axioms SendovGap.millerCs_n6
#check @SendovGap.millerQuads_n6
#print axioms SendovGap.millerQuads_n6
#check @SendovGap.millerLins_n6
#print axioms SendovGap.millerLins_n6
#check @SendovGap.miller_cert_n6
#print axioms SendovGap.miller_cert_n6
#check @SendovGap.millerCs_n8
#print axioms SendovGap.millerCs_n8
#check @SendovGap.millerQuads_n8
#print axioms SendovGap.millerQuads_n8
#check @SendovGap.millerLins_n8
#print axioms SendovGap.millerLins_n8
#check @SendovGap.miller_cert_n8
#print axioms SendovGap.miller_cert_n8
#check @SendovGap.millerCs_n11
#print axioms SendovGap.millerCs_n11
#check @SendovGap.millerQuads_n11
#print axioms SendovGap.millerQuads_n11
#check @SendovGap.millerLins_n11
#print axioms SendovGap.millerLins_n11
#check @SendovGap.miller_cert_n11
#print axioms SendovGap.miller_cert_n11
#check @SendovGap.millerCs_n12
#print axioms SendovGap.millerCs_n12
#check @SendovGap.millerQuads_n12
#print axioms SendovGap.millerQuads_n12
#check @SendovGap.millerLins_n12
#print axioms SendovGap.millerLins_n12
#check @SendovGap.miller_cert_n12
#print axioms SendovGap.miller_cert_n12
#check @SendovGap.millerCs_n15
#print axioms SendovGap.millerCs_n15
#check @SendovGap.millerQuads_n15
#print axioms SendovGap.millerQuads_n15
#check @SendovGap.millerLins_n15
#print axioms SendovGap.millerLins_n15
#check @SendovGap.miller_cert_n15
#print axioms SendovGap.miller_cert_n15
#check @SendovGap.millerCs_n20
#print axioms SendovGap.millerCs_n20
#check @SendovGap.millerQuads_n20
#print axioms SendovGap.millerQuads_n20
#check @SendovGap.millerLins_n20
#print axioms SendovGap.millerLins_n20
#check @SendovGap.miller_cert_n20
#print axioms SendovGap.miller_cert_n20
#check @SendovGap.millerCs_n25
#print axioms SendovGap.millerCs_n25
#check @SendovGap.millerQuads_n25
#print axioms SendovGap.millerQuads_n25
#check @SendovGap.millerLins_n25
#print axioms SendovGap.millerLins_n25
#check @SendovGap.miller_cert_n25
#print axioms SendovGap.miller_cert_n25
#check @SendovGap.millerCs_n30
#print axioms SendovGap.millerCs_n30
#check @SendovGap.millerQuads_n30
#print axioms SendovGap.millerQuads_n30
#check @SendovGap.millerLins_n30
#print axioms SendovGap.millerLins_n30
#check @SendovGap.miller_cert_n30
#print axioms SendovGap.miller_cert_n30
#check @SendovGap.millerCs_n12_qi
#print axioms SendovGap.millerCs_n12_qi
#check @SendovGap.millerFacs_n12_qi
#print axioms SendovGap.millerFacs_n12_qi
#check @SendovGap.miller_cert_n12_qi
#print axioms SendovGap.miller_cert_n12_qi
#check @SendovGap.miller_cert_n12_qi_nonreal
#print axioms SendovGap.miller_cert_n12_qi_nonreal

-- === MillerRefutation.lean (61 public declarations) ===
#check @SendovGap.poly_exists_root_of_sphere_bound
#print axioms SendovGap.poly_exists_root_of_sphere_bound
#check @SendovGap.polyRev
#print axioms SendovGap.polyRev
#check @SendovGap.polyRev_coeff
#print axioms SendovGap.polyRev_coeff
#check @SendovGap.polyRev_natDegree_le
#print axioms SendovGap.polyRev_natDegree_le
#check @SendovGap.polyRev_eval_unit_circle
#print axioms SendovGap.polyRev_eval_unit_circle
#check @SendovGap.polyRev_norm_unit_circle
#print axioms SendovGap.polyRev_norm_unit_circle
#check @SendovGap.schurCohn_step_open_disk
#print axioms SendovGap.schurCohn_step_open_disk
#check @SendovGap.zPolyToC
#print axioms SendovGap.zPolyToC
#check @SendovGap.zPolyToC_coeff
#print axioms SendovGap.zPolyToC_coeff
#check @SendovGap.zPolyToC_natDegree_le
#print axioms SendovGap.zPolyToC_natDegree_le
#check @SendovGap.list_getD_last_eq
#print axioms SendovGap.list_getD_last_eq
#check @SendovGap.zPolyToC_natDegree_eq
#print axioms SendovGap.zPolyToC_natDegree_eq
#check @SendovGap.zPolyToC_add
#print axioms SendovGap.zPolyToC_add
#check @SendovGap.zPolyToC_scale
#print axioms SendovGap.zPolyToC_scale
#check @SendovGap.zPolyToC_mul
#print axioms SendovGap.zPolyToC_mul
#check @SendovGap.zPolyToC_pow
#print axioms SendovGap.zPolyToC_pow
#check @SendovGap.zDerivAux_getD
#print axioms SendovGap.zDerivAux_getD
#check @SendovGap.zPolyToC_deriv
#print axioms SendovGap.zPolyToC_deriv
#check @SendovGap.zHomogEval_eq
#print axioms SendovGap.zHomogEval_eq
#check @SendovGap.zSchurCohnStep_sound
#print axioms SendovGap.zSchurCohnStep_sound
#check @SendovGap.zSchurCohnLoop_sound
#print axioms SendovGap.zSchurCohnLoop_sound
#check @SendovGap.zSchurCohnCheck_sound
#print axioms SendovGap.zSchurCohnCheck_sound
#check @SendovGap.realWitness_upper_bound
#print axioms SendovGap.realWitness_upper_bound
#check @SendovGap.ziToC
#print axioms SendovGap.ziToC
#check @SendovGap.ziPolyToC
#print axioms SendovGap.ziPolyToC
#check @SendovGap.ziToC_add
#print axioms SendovGap.ziToC_add
#check @SendovGap.ziToC_sub
#print axioms SendovGap.ziToC_sub
#check @SendovGap.ziToC_mul
#print axioms SendovGap.ziToC_mul
#check @SendovGap.ziToC_conj
#print axioms SendovGap.ziToC_conj
#check @SendovGap.ziToC_scaleZ
#print axioms SendovGap.ziToC_scaleZ
#check @SendovGap.ziToC_norm_sq
#print axioms SendovGap.ziToC_norm_sq
#check @SendovGap.ziPolyToC_coeff
#print axioms SendovGap.ziPolyToC_coeff
#check @SendovGap.ziPolyToC_natDegree_le
#print axioms SendovGap.ziPolyToC_natDegree_le
#check @SendovGap.ziPolyToC_natDegree_eq
#print axioms SendovGap.ziPolyToC_natDegree_eq
#check @SendovGap.ziPolyToC_add
#print axioms SendovGap.ziPolyToC_add
#check @SendovGap.ziPolyToC_scale
#print axioms SendovGap.ziPolyToC_scale
#check @SendovGap.ziPolyToC_scaleZ
#print axioms SendovGap.ziPolyToC_scaleZ
#check @SendovGap.ziPolyToC_mul
#print axioms SendovGap.ziPolyToC_mul
#check @SendovGap.ziPolyToC_pow
#print axioms SendovGap.ziPolyToC_pow
#check @SendovGap.ziDerivAux_getD
#print axioms SendovGap.ziDerivAux_getD
#check @SendovGap.ziPolyToC_deriv
#print axioms SendovGap.ziPolyToC_deriv
#check @SendovGap.ziHomogEval_eq
#print axioms SendovGap.ziHomogEval_eq
#check @SendovGap.ziSchurCohnStep_sound
#print axioms SendovGap.ziSchurCohnStep_sound
#check @SendovGap.ziSchurCohnLoop_sound
#print axioms SendovGap.ziSchurCohnLoop_sound
#check @SendovGap.ziSchurCohnCheck_sound
#print axioms SendovGap.ziSchurCohnCheck_sound
#check @SendovGap.qiWitness_upper_bound
#print axioms SendovGap.qiWitness_upper_bound
#check @SendovGap.miller_upper_n4
#print axioms SendovGap.miller_upper_n4
#check @SendovGap.miller_upper_n5
#print axioms SendovGap.miller_upper_n5
#check @SendovGap.miller_upper_n6
#print axioms SendovGap.miller_upper_n6
#check @SendovGap.miller_upper_n8
#print axioms SendovGap.miller_upper_n8
#check @SendovGap.miller_upper_n11
#print axioms SendovGap.miller_upper_n11
#check @SendovGap.miller_upper_n12
#print axioms SendovGap.miller_upper_n12
#check @SendovGap.miller_upper_n15
#print axioms SendovGap.miller_upper_n15
#check @SendovGap.miller_upper_n20
#print axioms SendovGap.miller_upper_n20
#check @SendovGap.miller_upper_n25
#print axioms SendovGap.miller_upper_n25
#check @SendovGap.miller_upper_n30
#print axioms SendovGap.miller_upper_n30
#check @SendovGap.miller_nonconj_qi_n12
#print axioms SendovGap.miller_nonconj_qi_n12
#check @SendovGap.refute_universal_one_third
#print axioms SendovGap.refute_universal_one_third
#check @SendovGap.refute_miller_2004_three_tenths
#print axioms SendovGap.refute_miller_2004_three_tenths
#check @SendovGap.quartic_two_sided_sandwich
#print axioms SendovGap.quartic_two_sided_sandwich
#check @SendovGap.unconditional_separation_c30_lt_3_10_lt_31_100_le_c4
#print axioms SendovGap.unconditional_separation_c30_lt_3_10_lt_31_100_le_c4

-- === BoundaryAndWindows.lean (52 public declarations) ===
#check @SendovGap.twoChannelBdryThreshold
#print axioms SendovGap.twoChannelBdryThreshold
#check @SendovGap.xiPol
#print axioms SendovGap.xiPol
#check @SendovGap.xiOrig
#print axioms SendovGap.xiOrig
#check @SendovGap.twoChannelBdryThreshold_denom_pos
#print axioms SendovGap.twoChannelBdryThreshold_denom_pos
#check @SendovGap.twoChannelBdryThreshold_pos
#print axioms SendovGap.twoChannelBdryThreshold_pos
#check @SendovGap.twoChannelBdryThreshold_at_3
#print axioms SendovGap.twoChannelBdryThreshold_at_3
#check @SendovGap.twoChannelBdryThreshold_at_4
#print axioms SendovGap.twoChannelBdryThreshold_at_4
#check @SendovGap.twoChannelBdryThreshold_lt_three_over_two_n
#print axioms SendovGap.twoChannelBdryThreshold_lt_three_over_two_n
#check @SendovGap.xiOrig_lt_xiPol_iff
#print axioms SendovGap.xiOrig_lt_xiPol_iff
#check @SendovGap.xtGL
#print axioms SendovGap.xtGL
#check @SendovGap.gauss_lucas_x_tilde_lower_bound
#print axioms SendovGap.gauss_lucas_x_tilde_lower_bound
#check @SendovGap.polarQuad_at_xtGL
#print axioms SendovGap.polarQuad_at_xtGL
#check @SendovGap.polarQuad_at_xtGL_lt_one
#print axioms SendovGap.polarQuad_at_xtGL_lt_one
#check @SendovGap.polar_integral_at_xtGL_lt_one
#print axioms SendovGap.polar_integral_at_xtGL_lt_one
#check @SendovGap.polar_strictly_implies_gt_xtGL
#print axioms SendovGap.polar_strictly_implies_gt_xtGL
#check @SendovGap.singleClusterPoly
#print axioms SendovGap.singleClusterPoly
#check @SendovGap.sc2SingleClusterQ0
#print axioms SendovGap.sc2SingleClusterQ0
#check @SendovGap.sc2SingleClusterQp0
#print axioms SendovGap.sc2SingleClusterQp0
#check @SendovGap.sc2SingleClusterE1
#print axioms SendovGap.sc2SingleClusterE1
#check @SendovGap.sc2SingleClusterMargin
#print axioms SendovGap.sc2SingleClusterMargin
#check @SendovGap.sc2SingleClusterMargin_nonneg_of_unit_disk
#print axioms SendovGap.sc2SingleClusterMargin_nonneg_of_unit_disk
#check @SendovGap.hasDerivAt_sc2SingleClusterQ0
#print axioms SendovGap.hasDerivAt_sc2SingleClusterQ0
#check @SendovGap.hasDerivAt_sc2SingleClusterQp0
#print axioms SendovGap.hasDerivAt_sc2SingleClusterQp0
#check @SendovGap.sc2SingleClusterMargin_tendsto_slope
#print axioms SendovGap.sc2SingleClusterMargin_tendsto_slope
#check @SendovGap.sc2_single_cluster_eliminates_below_one_third
#print axioms SendovGap.sc2_single_cluster_eliminates_below_one_third
#check @SendovGap.sc2_single_cluster_feasible_above_one_third
#print axioms SendovGap.sc2_single_cluster_feasible_above_one_third
#check @SendovGap.quadratic_sendov_gap_half
#print axioms SendovGap.quadratic_sendov_gap_half
#check @SendovGap.zCenterMarginPoly
#print axioms SendovGap.zCenterMarginPoly
#check @SendovGap.zCenterMarginPoly_eval
#print axioms SendovGap.zCenterMarginPoly_eval
#check @SendovGap.zCenterMarginPoly_cert_3
#print axioms SendovGap.zCenterMarginPoly_cert_3
#check @SendovGap.zCenterMarginPoly_cert_4
#print axioms SendovGap.zCenterMarginPoly_cert_4
#check @SendovGap.choose_div_pow_le_inv_factorial
#print axioms SendovGap.choose_div_pow_le_inv_factorial
#check @SendovGap.two_pow_pred_le_factorial
#print axioms SendovGap.two_pow_pred_le_factorial
#check @SendovGap.factorial_ge_24_mul_five_pow
#print axioms SendovGap.factorial_ge_24_mul_five_pow
#check @SendovGap.one_add_inv_pow_lt_three
#print axioms SendovGap.one_add_inv_pow_lt_three
#check @SendovGap.pow_one_add_five_over_three_n_le
#print axioms SendovGap.pow_one_add_five_over_three_n_le
#check @SendovGap.center_window_inv_n
#print axioms SendovGap.center_window_inv_n
#check @SendovGap.le_three_pow_pred
#print axioms SendovGap.le_three_pow_pred
#check @SendovGap.center_window_log
#print axioms SendovGap.center_window_log
#check @SendovGap.center_window_nat_log
#print axioms SendovGap.center_window_nat_log
#check @SendovGap.borceaOddOmega
#print axioms SendovGap.borceaOddOmega
#check @SendovGap.borceaEvenOmega
#print axioms SendovGap.borceaEvenOmega
#check @SendovGap.norm_borceaOddOmega
#print axioms SendovGap.norm_borceaOddOmega
#check @SendovGap.norm_borceaEvenOmega
#print axioms SendovGap.norm_borceaEvenOmega
#check @SendovGap.borceaCapRoots
#print axioms SendovGap.borceaCapRoots
#check @SendovGap.borceaCapPoly
#print axioms SendovGap.borceaCapPoly
#check @SendovGap.sum_alt_pm_one
#print axioms SendovGap.sum_alt_pm_one
#check @SendovGap.borceaCapRoots_norm_rest
#print axioms SendovGap.borceaCapRoots_norm_rest
#check @SendovGap.borceaCapPoly_hasUnitDiskRoots
#print axioms SendovGap.borceaCapPoly_hasUnitDiskRoots
#check @SendovGap.borceaCapRoots_centroid_zero
#print axioms SendovGap.borceaCapRoots_centroid_zero
#check @SendovGap.borceaCapRoots_twoVarianceSq
#print axioms SendovGap.borceaCapRoots_twoVarianceSq
#check @SendovGap.borcea_two_variance_cannot_exceed_inv_n
#print axioms SendovGap.borcea_two_variance_cannot_exceed_inv_n

-- === Supporting.lean (12 public declarations) ===
#check @SendovGap.nearestCritDist
#print axioms SendovGap.nearestCritDist
#check @SendovGap.sendovRadius
#print axioms SendovGap.sendovRadius
#check @SendovGap.sendovGapConst
#print axioms SendovGap.sendovGapConst
#check @SendovGap.quarticScalarPolarJ3
#print axioms SendovGap.quarticScalarPolarJ3
#check @SendovGap.nearestCritDist_le_iff
#print axioms SendovGap.nearestCritDist_le_iff
#check @SendovGap.exists_hasUnitDiskRoots
#print axioms SendovGap.exists_hasUnitDiskRoots
#check @SendovGap.sendovRadius_le_iff
#print axioms SendovGap.sendovRadius_le_iff
#check @SendovGap.isValidSendovGapConst_iff_le_sendovGapConst
#print axioms SendovGap.isValidSendovGapConst_iff_le_sendovGapConst
#check @SendovGap.quartic_scalar_polar_sharp_one_sixth
#print axioms SendovGap.quartic_scalar_polar_sharp_one_sixth
#check @SendovGap.quarter_window_third_inv_n
#print axioms SendovGap.quarter_window_third_inv_n
#check @SendovGap.two_channel_boundary_feasible
#print axioms SendovGap.two_channel_boundary_feasible
#check @SendovGap.isValidSendovGapConst_neg_two_mul
#print axioms SendovGap.isValidSendovGapConst_neg_two_mul

-- === PackedHorner.lean (44 public declarations) ===
#check @SendovGap.listNorm1
#print axioms SendovGap.listNorm1
#check @SendovGap.evalDescZAux
#print axioms SendovGap.evalDescZAux
#check @SendovGap.evalDescZ
#print axioms SendovGap.evalDescZ
#check @SendovGap.evalDescRealAux
#print axioms SendovGap.evalDescRealAux
#check @SendovGap.evalDescReal
#print axioms SendovGap.evalDescReal
#check @SendovGap.toPolyDescAux
#print axioms SendovGap.toPolyDescAux
#check @SendovGap.toPolyDesc
#print axioms SendovGap.toPolyDesc
#check @SendovGap.toPolyDescAux_eval
#print axioms SendovGap.toPolyDescAux_eval
#check @SendovGap.toPolyDesc_eval
#print axioms SendovGap.toPolyDesc_eval
#check @SendovGap.toPolyDescAux_aeval
#print axioms SendovGap.toPolyDescAux_aeval
#check @SendovGap.toPolyDesc_aeval
#print axioms SendovGap.toPolyDesc_aeval
#check @SendovGap.polyNorm1
#print axioms SendovGap.polyNorm1
#check @SendovGap.polyNorm1_eq_sum_range
#print axioms SendovGap.polyNorm1_eq_sum_range
#check @SendovGap.polyNorm1_coeff_le
#print axioms SendovGap.polyNorm1_coeff_le
#check @SendovGap.polyNorm1_sum_range_le
#print axioms SendovGap.polyNorm1_sum_range_le
#check @SendovGap.polyNorm1_zero
#print axioms SendovGap.polyNorm1_zero
#check @SendovGap.polyNorm1_C
#print axioms SendovGap.polyNorm1_C
#check @SendovGap.polyNorm1_one
#print axioms SendovGap.polyNorm1_one
#check @SendovGap.polyNorm1_X
#print axioms SendovGap.polyNorm1_X
#check @SendovGap.polyNorm1_neg
#print axioms SendovGap.polyNorm1_neg
#check @SendovGap.polyNorm1_add_le
#print axioms SendovGap.polyNorm1_add_le
#check @SendovGap.polyNorm1_sub_le
#print axioms SendovGap.polyNorm1_sub_le
#check @SendovGap.polyNorm1_finset_sum_le
#print axioms SendovGap.polyNorm1_finset_sum_le
#check @SendovGap.polyNorm1_C_mul
#print axioms SendovGap.polyNorm1_C_mul
#check @SendovGap.polyNorm1_X_mul
#print axioms SendovGap.polyNorm1_X_mul
#check @SendovGap.polyNorm1_X_pow_mul
#print axioms SendovGap.polyNorm1_X_pow_mul
#check @SendovGap.polyNorm1_mul_le
#print axioms SendovGap.polyNorm1_mul_le
#check @SendovGap.polyNorm1_pow_le
#print axioms SendovGap.polyNorm1_pow_le
#check @SendovGap.polyNorm1_toPolyDescAux_le
#print axioms SendovGap.polyNorm1_toPolyDescAux_le
#check @SendovGap.polyNorm1_toPolyDesc_le
#print axioms SendovGap.polyNorm1_toPolyDesc_le
#check @SendovGap.poly_eq_zero_of_eval_big
#print axioms SendovGap.poly_eq_zero_of_eval_big
#check @SendovGap.poly_eq_of_eval_big
#print axioms SendovGap.poly_eq_of_eval_big
#check @SendovGap.packedHornerAux
#print axioms SendovGap.packedHornerAux
#check @SendovGap.packedHorner
#print axioms SendovGap.packedHorner
#check @SendovGap.posDigits
#print axioms SendovGap.posDigits
#check @SendovGap.goodBox
#print axioms SendovGap.goodBox
#check @SendovGap.evalHomogRealAux
#print axioms SendovGap.evalHomogRealAux
#check @SendovGap.packedPolyAux
#print axioms SendovGap.packedPolyAux
#check @SendovGap.packedPoly
#print axioms SendovGap.packedPoly
#check @SendovGap.goodBox_sound
#print axioms SendovGap.goodBox_sound
#check @SendovGap.BoxSpec
#print axioms SendovGap.BoxSpec
#check @SendovGap.checkBoxesChain
#print axioms SendovGap.checkBoxesChain
#check @SendovGap.checkBoxesCover
#print axioms SendovGap.checkBoxesCover
#check @SendovGap.checkBoxesCover_sound
#print axioms SendovGap.checkBoxesCover_sound

-- === CompanionAnalytic.lean (66 public declarations) ===
#check @SendovGap.lcmUpTo
#print axioms SendovGap.lcmUpTo
#check @SendovGap.lcmUpTo_pos
#print axioms SendovGap.lcmUpTo_pos
#check @SendovGap.dvd_lcmUpTo
#print axioms SendovGap.dvd_lcmUpTo
#check @SendovGap.lAdd
#print axioms SendovGap.lAdd
#check @SendovGap.lScale
#print axioms SendovGap.lScale
#check @SendovGap.convQuad
#print axioms SendovGap.convQuad
#check @SendovGap.convCubic
#print axioms SendovGap.convCubic
#check @SendovGap.lEval
#print axioms SendovGap.lEval
#check @SendovGap.lIntWeighted
#print axioms SendovGap.lIntWeighted
#check @SendovGap.lIntWeightedZ
#print axioms SendovGap.lIntWeightedZ
#check @SendovGap.lIntWeightedZ_eq
#print axioms SendovGap.lIntWeightedZ_eq
#check @SendovGap.lAdd_map
#print axioms SendovGap.lAdd_map
#check @SendovGap.lScale_map
#print axioms SendovGap.lScale_map
#check @SendovGap.convQuad_map
#print axioms SendovGap.convQuad_map
#check @SendovGap.convCubic_map
#print axioms SendovGap.convCubic_map
#check @SendovGap.lIntWeighted_map
#print axioms SendovGap.lIntWeighted_map
#check @SendovGap.lAdd_length_le
#print axioms SendovGap.lAdd_length_le
#check @SendovGap.convQuad_length_le
#print axioms SendovGap.convQuad_length_le
#check @SendovGap.convCubic_length_le
#print axioms SendovGap.convCubic_length_le
#check @SendovGap.lEval_lAdd
#print axioms SendovGap.lEval_lAdd
#check @SendovGap.lEval_lScale
#print axioms SendovGap.lEval_lScale
#check @SendovGap.lEval_convQuad
#print axioms SendovGap.lEval_convQuad
#check @SendovGap.lEval_convCubic
#print axioms SendovGap.lEval_convCubic
#check @SendovGap.lIntWeighted_eq_integral
#print axioms SendovGap.lIntWeighted_eq_integral
#check @SendovGap.listPolyNorm1
#print axioms SendovGap.listPolyNorm1
#check @SendovGap.listPolyNorm1_lAdd_le
#print axioms SendovGap.listPolyNorm1_lAdd_le
#check @SendovGap.listPolyNorm1_lScale_le
#print axioms SendovGap.listPolyNorm1_lScale_le
#check @SendovGap.listPolyNorm1_convQuad_le
#print axioms SendovGap.listPolyNorm1_convQuad_le
#check @SendovGap.listPolyNorm1_convCubic_le
#print axioms SendovGap.listPolyNorm1_convCubic_le
#check @SendovGap.polyNorm1_lIntWeighted_le
#print axioms SendovGap.polyNorm1_lIntWeighted_le
#check @SendovGap.nR2mList
#print axioms SendovGap.nR2mList
#check @SendovGap.dpList
#print axioms SendovGap.dpList
#check @SendovGap.growList
#print axioms SendovGap.growList
#check @SendovGap.capList
#print axioms SendovGap.capList
#check @SendovGap.nR2mList_eval
#print axioms SendovGap.nR2mList_eval
#check @SendovGap.dpList_eval
#print axioms SendovGap.dpList_eval
#check @SendovGap.growList_eval
#print axioms SendovGap.growList_eval
#check @SendovGap.capList_eval
#print axioms SendovGap.capList_eval
#check @SendovGap.polarMarginGen
#print axioms SendovGap.polarMarginGen
#check @SendovGap.polarMarginEvalZ
#print axioms SendovGap.polarMarginEvalZ
#check @SendovGap.polarMarginPoly
#print axioms SendovGap.polarMarginPoly
#check @SendovGap.polarMarginBound
#print axioms SendovGap.polarMarginBound
#check @SendovGap.polarMarginGen_map
#print axioms SendovGap.polarMarginGen_map
#check @SendovGap.polarMarginPoly_eval
#print axioms SendovGap.polarMarginPoly_eval
#check @SendovGap.polarMarginPoly_aeval
#print axioms SendovGap.polarMarginPoly_aeval
#check @SendovGap.polyNorm1_polarMarginPoly_le
#print axioms SendovGap.polyNorm1_polarMarginPoly_le
#check @SendovGap.originMarginGen
#print axioms SendovGap.originMarginGen
#check @SendovGap.originMarginEvalZ
#print axioms SendovGap.originMarginEvalZ
#check @SendovGap.originMarginPoly
#print axioms SendovGap.originMarginPoly
#check @SendovGap.originMarginBound
#print axioms SendovGap.originMarginBound
#check @SendovGap.originMarginGen_map
#print axioms SendovGap.originMarginGen_map
#check @SendovGap.originMarginPoly_eval
#print axioms SendovGap.originMarginPoly_eval
#check @SendovGap.originMarginPoly_aeval
#print axioms SendovGap.originMarginPoly_aeval
#check @SendovGap.polyNorm1_originMarginPoly_le
#print axioms SendovGap.polyNorm1_originMarginPoly_le
#check @SendovGap.intervalIntegral_mul_sq_le
#print axioms SendovGap.intervalIntegral_mul_sq_le
#check @SendovGap.rpow_three_halves_add_le
#print axioms SendovGap.rpow_three_halves_add_le
#check @SendovGap.originQuad_anti_x
#print axioms SendovGap.originQuad_anti_x
#check @SendovGap.polar_cut_contradiction
#print axioms SendovGap.polar_cut_contradiction
#check @SendovGap.origin_cut_contradiction
#print axioms SendovGap.origin_cut_contradiction
#check @SendovGap.CutMode
#print axioms SendovGap.CutMode
#check @SendovGap.CutSpec
#print axioms SendovGap.CutSpec
#check @SendovGap.checkGlobal
#print axioms SendovGap.checkGlobal
#check @SendovGap.checkPartitionChain
#print axioms SendovGap.checkPartitionChain
#check @SendovGap.checkPartition
#print axioms SendovGap.checkPartition
#check @SendovGap.checkCut
#print axioms SendovGap.checkCut
#check @SendovGap.isValidSendovGapConst_of_cuts
#print axioms SendovGap.isValidSendovGapConst_of_cuts

-- === CompanionCertA.lean (63 public declarations) ===
#check @SendovGap.globalBoxes_n4
#print axioms SendovGap.globalBoxes_n4
#check @SendovGap.cut_n4_0
#print axioms SendovGap.cut_n4_0
#check @SendovGap.cuts_n4
#print axioms SendovGap.cuts_n4
#check @SendovGap.companion_valid_n4
#print axioms SendovGap.companion_valid_n4
#check @SendovGap.globalBoxes_n5
#print axioms SendovGap.globalBoxes_n5
#check @SendovGap.cut_n5_0
#print axioms SendovGap.cut_n5_0
#check @SendovGap.cut_n5_1
#print axioms SendovGap.cut_n5_1
#check @SendovGap.cut_n5_2
#print axioms SendovGap.cut_n5_2
#check @SendovGap.cut_n5_3
#print axioms SendovGap.cut_n5_3
#check @SendovGap.cut_n5_4
#print axioms SendovGap.cut_n5_4
#check @SendovGap.cut_n5_5
#print axioms SendovGap.cut_n5_5
#check @SendovGap.cut_n5_6
#print axioms SendovGap.cut_n5_6
#check @SendovGap.cut_n5_7
#print axioms SendovGap.cut_n5_7
#check @SendovGap.cuts_n5
#print axioms SendovGap.cuts_n5
#check @SendovGap.companion_valid_n5
#print axioms SendovGap.companion_valid_n5
#check @SendovGap.globalBoxes_n6
#print axioms SendovGap.globalBoxes_n6
#check @SendovGap.cut_n6_0
#print axioms SendovGap.cut_n6_0
#check @SendovGap.cuts_n6
#print axioms SendovGap.cuts_n6
#check @SendovGap.companion_valid_n6
#print axioms SendovGap.companion_valid_n6
#check @SendovGap.globalBoxes_n7
#print axioms SendovGap.globalBoxes_n7
#check @SendovGap.cut_n7_0
#print axioms SendovGap.cut_n7_0
#check @SendovGap.cut_n7_1
#print axioms SendovGap.cut_n7_1
#check @SendovGap.cut_n7_2
#print axioms SendovGap.cut_n7_2
#check @SendovGap.cut_n7_3
#print axioms SendovGap.cut_n7_3
#check @SendovGap.cut_n7_4
#print axioms SendovGap.cut_n7_4
#check @SendovGap.cut_n7_5
#print axioms SendovGap.cut_n7_5
#check @SendovGap.cut_n7_6
#print axioms SendovGap.cut_n7_6
#check @SendovGap.cuts_n7
#print axioms SendovGap.cuts_n7
#check @SendovGap.companion_valid_n7
#print axioms SendovGap.companion_valid_n7
#check @SendovGap.globalBoxes_n8
#print axioms SendovGap.globalBoxes_n8
#check @SendovGap.cut_n8_0
#print axioms SendovGap.cut_n8_0
#check @SendovGap.cuts_n8
#print axioms SendovGap.cuts_n8
#check @SendovGap.companion_valid_n8
#print axioms SendovGap.companion_valid_n8
#check @SendovGap.globalBoxes_n9
#print axioms SendovGap.globalBoxes_n9
#check @SendovGap.cut_n9_0
#print axioms SendovGap.cut_n9_0
#check @SendovGap.cut_n9_1
#print axioms SendovGap.cut_n9_1
#check @SendovGap.cut_n9_2
#print axioms SendovGap.cut_n9_2
#check @SendovGap.cut_n9_3
#print axioms SendovGap.cut_n9_3
#check @SendovGap.cut_n9_4
#print axioms SendovGap.cut_n9_4
#check @SendovGap.cut_n9_5
#print axioms SendovGap.cut_n9_5
#check @SendovGap.cuts_n9
#print axioms SendovGap.cuts_n9
#check @SendovGap.companion_valid_n9
#print axioms SendovGap.companion_valid_n9
#check @SendovGap.globalBoxes_n10
#print axioms SendovGap.globalBoxes_n10
#check @SendovGap.cut_n10_0
#print axioms SendovGap.cut_n10_0
#check @SendovGap.cut_n10_1
#print axioms SendovGap.cut_n10_1
#check @SendovGap.cut_n10_2
#print axioms SendovGap.cut_n10_2
#check @SendovGap.cut_n10_3
#print axioms SendovGap.cut_n10_3
#check @SendovGap.cut_n10_4
#print axioms SendovGap.cut_n10_4
#check @SendovGap.cut_n10_5
#print axioms SendovGap.cut_n10_5
#check @SendovGap.cut_n10_6
#print axioms SendovGap.cut_n10_6
#check @SendovGap.cut_n10_7
#print axioms SendovGap.cut_n10_7
#check @SendovGap.cuts_n10
#print axioms SendovGap.cuts_n10
#check @SendovGap.companion_valid_n10
#print axioms SendovGap.companion_valid_n10
#check @SendovGap.globalBoxes_n11
#print axioms SendovGap.globalBoxes_n11
#check @SendovGap.cut_n11_0
#print axioms SendovGap.cut_n11_0
#check @SendovGap.cut_n11_1
#print axioms SendovGap.cut_n11_1
#check @SendovGap.cut_n11_2
#print axioms SendovGap.cut_n11_2
#check @SendovGap.cut_n11_3
#print axioms SendovGap.cut_n11_3
#check @SendovGap.cut_n11_4
#print axioms SendovGap.cut_n11_4
#check @SendovGap.cut_n11_5
#print axioms SendovGap.cut_n11_5
#check @SendovGap.cut_n11_6
#print axioms SendovGap.cut_n11_6
#check @SendovGap.cuts_n11
#print axioms SendovGap.cuts_n11
#check @SendovGap.companion_valid_n11
#print axioms SendovGap.companion_valid_n11

-- === CompanionCertB.lean (41 public declarations) ===
#check @SendovGap.globalBoxes_n12
#print axioms SendovGap.globalBoxes_n12
#check @SendovGap.cut_n12_0
#print axioms SendovGap.cut_n12_0
#check @SendovGap.cut_n12_1
#print axioms SendovGap.cut_n12_1
#check @SendovGap.cut_n12_2
#print axioms SendovGap.cut_n12_2
#check @SendovGap.cut_n12_3
#print axioms SendovGap.cut_n12_3
#check @SendovGap.cut_n12_4
#print axioms SendovGap.cut_n12_4
#check @SendovGap.cut_n12_5
#print axioms SendovGap.cut_n12_5
#check @SendovGap.cuts_n12
#print axioms SendovGap.cuts_n12
#check @SendovGap.companion_valid_n12
#print axioms SendovGap.companion_valid_n12
#check @SendovGap.globalBoxes_n13
#print axioms SendovGap.globalBoxes_n13
#check @SendovGap.cut_n13_0
#print axioms SendovGap.cut_n13_0
#check @SendovGap.cut_n13_1
#print axioms SendovGap.cut_n13_1
#check @SendovGap.cut_n13_2
#print axioms SendovGap.cut_n13_2
#check @SendovGap.cut_n13_3
#print axioms SendovGap.cut_n13_3
#check @SendovGap.cut_n13_4
#print axioms SendovGap.cut_n13_4
#check @SendovGap.cut_n13_5
#print axioms SendovGap.cut_n13_5
#check @SendovGap.cut_n13_6
#print axioms SendovGap.cut_n13_6
#check @SendovGap.cuts_n13
#print axioms SendovGap.cuts_n13
#check @SendovGap.companion_valid_n13
#print axioms SendovGap.companion_valid_n13
#check @SendovGap.globalBoxes_n14
#print axioms SendovGap.globalBoxes_n14
#check @SendovGap.cut_n14_0
#print axioms SendovGap.cut_n14_0
#check @SendovGap.cut_n14_1
#print axioms SendovGap.cut_n14_1
#check @SendovGap.cut_n14_2
#print axioms SendovGap.cut_n14_2
#check @SendovGap.cut_n14_3
#print axioms SendovGap.cut_n14_3
#check @SendovGap.cut_n14_4
#print axioms SendovGap.cut_n14_4
#check @SendovGap.cut_n14_5
#print axioms SendovGap.cut_n14_5
#check @SendovGap.cuts_n14
#print axioms SendovGap.cuts_n14
#check @SendovGap.companion_valid_n14
#print axioms SendovGap.companion_valid_n14
#check @SendovGap.globalBoxes_n15
#print axioms SendovGap.globalBoxes_n15
#check @SendovGap.cut_n15_0
#print axioms SendovGap.cut_n15_0
#check @SendovGap.cut_n15_1
#print axioms SendovGap.cut_n15_1
#check @SendovGap.cut_n15_2
#print axioms SendovGap.cut_n15_2
#check @SendovGap.cut_n15_3
#print axioms SendovGap.cut_n15_3
#check @SendovGap.cut_n15_4
#print axioms SendovGap.cut_n15_4
#check @SendovGap.cut_n15_5
#print axioms SendovGap.cut_n15_5
#check @SendovGap.cut_n15_6
#print axioms SendovGap.cut_n15_6
#check @SendovGap.cut_n15_7
#print axioms SendovGap.cut_n15_7
#check @SendovGap.cut_n15_8
#print axioms SendovGap.cut_n15_8
#check @SendovGap.cut_n15_9
#print axioms SendovGap.cut_n15_9
#check @SendovGap.cuts_n15
#print axioms SendovGap.cuts_n15
#check @SendovGap.companion_valid_n15
#print axioms SendovGap.companion_valid_n15

-- === CompanionCertC.lean (35 public declarations) ===
#check @SendovGap.globalBoxes_n16
#print axioms SendovGap.globalBoxes_n16
#check @SendovGap.cut_n16_0
#print axioms SendovGap.cut_n16_0
#check @SendovGap.cut_n16_1
#print axioms SendovGap.cut_n16_1
#check @SendovGap.cut_n16_2
#print axioms SendovGap.cut_n16_2
#check @SendovGap.cut_n16_3
#print axioms SendovGap.cut_n16_3
#check @SendovGap.cut_n16_4
#print axioms SendovGap.cut_n16_4
#check @SendovGap.cut_n16_5
#print axioms SendovGap.cut_n16_5
#check @SendovGap.cut_n16_6
#print axioms SendovGap.cut_n16_6
#check @SendovGap.cut_n16_7
#print axioms SendovGap.cut_n16_7
#check @SendovGap.cuts_n16
#print axioms SendovGap.cuts_n16
#check @SendovGap.companion_valid_n16
#print axioms SendovGap.companion_valid_n16
#check @SendovGap.globalBoxes_n17
#print axioms SendovGap.globalBoxes_n17
#check @SendovGap.cut_n17_0
#print axioms SendovGap.cut_n17_0
#check @SendovGap.cut_n17_1
#print axioms SendovGap.cut_n17_1
#check @SendovGap.cut_n17_2
#print axioms SendovGap.cut_n17_2
#check @SendovGap.cut_n17_3
#print axioms SendovGap.cut_n17_3
#check @SendovGap.cut_n17_4
#print axioms SendovGap.cut_n17_4
#check @SendovGap.cut_n17_5
#print axioms SendovGap.cut_n17_5
#check @SendovGap.cut_n17_6
#print axioms SendovGap.cut_n17_6
#check @SendovGap.cut_n17_7
#print axioms SendovGap.cut_n17_7
#check @SendovGap.cut_n17_8
#print axioms SendovGap.cut_n17_8
#check @SendovGap.cuts_n17
#print axioms SendovGap.cuts_n17
#check @SendovGap.companion_valid_n17
#print axioms SendovGap.companion_valid_n17
#check @SendovGap.globalBoxes_n18
#print axioms SendovGap.globalBoxes_n18
#check @SendovGap.cut_n18_0
#print axioms SendovGap.cut_n18_0
#check @SendovGap.cut_n18_1
#print axioms SendovGap.cut_n18_1
#check @SendovGap.cut_n18_2
#print axioms SendovGap.cut_n18_2
#check @SendovGap.cut_n18_3
#print axioms SendovGap.cut_n18_3
#check @SendovGap.cut_n18_4
#print axioms SendovGap.cut_n18_4
#check @SendovGap.cut_n18_5
#print axioms SendovGap.cut_n18_5
#check @SendovGap.cut_n18_6
#print axioms SendovGap.cut_n18_6
#check @SendovGap.cut_n18_7
#print axioms SendovGap.cut_n18_7
#check @SendovGap.cut_n18_8
#print axioms SendovGap.cut_n18_8
#check @SendovGap.cuts_n18
#print axioms SendovGap.cuts_n18
#check @SendovGap.companion_valid_n18
#print axioms SendovGap.companion_valid_n18

-- === CompanionCertD.lean (22 public declarations) ===
#check @SendovGap.globalBoxes_n19
#print axioms SendovGap.globalBoxes_n19
#check @SendovGap.cut_n19_0
#print axioms SendovGap.cut_n19_0
#check @SendovGap.cut_n19_1
#print axioms SendovGap.cut_n19_1
#check @SendovGap.cut_n19_2
#print axioms SendovGap.cut_n19_2
#check @SendovGap.cut_n19_3
#print axioms SendovGap.cut_n19_3
#check @SendovGap.cut_n19_4
#print axioms SendovGap.cut_n19_4
#check @SendovGap.cut_n19_5
#print axioms SendovGap.cut_n19_5
#check @SendovGap.cut_n19_6
#print axioms SendovGap.cut_n19_6
#check @SendovGap.cut_n19_7
#print axioms SendovGap.cut_n19_7
#check @SendovGap.cuts_n19
#print axioms SendovGap.cuts_n19
#check @SendovGap.companion_valid_n19
#print axioms SendovGap.companion_valid_n19
#check @SendovGap.globalBoxes_n20
#print axioms SendovGap.globalBoxes_n20
#check @SendovGap.cut_n20_0
#print axioms SendovGap.cut_n20_0
#check @SendovGap.cut_n20_1
#print axioms SendovGap.cut_n20_1
#check @SendovGap.cut_n20_2
#print axioms SendovGap.cut_n20_2
#check @SendovGap.cut_n20_3
#print axioms SendovGap.cut_n20_3
#check @SendovGap.cut_n20_4
#print axioms SendovGap.cut_n20_4
#check @SendovGap.cut_n20_5
#print axioms SendovGap.cut_n20_5
#check @SendovGap.cut_n20_6
#print axioms SendovGap.cut_n20_6
#check @SendovGap.cut_n20_7
#print axioms SendovGap.cut_n20_7
#check @SendovGap.cuts_n20
#print axioms SendovGap.cuts_n20
#check @SendovGap.companion_valid_n20
#print axioms SendovGap.companion_valid_n20

-- === CompanionTwoChannel.lean (1 public declaration) ===
#check @SendovGap.companion_two_channel_bounds_4_to_20
#print axioms SendovGap.companion_two_channel_bounds_4_to_20
