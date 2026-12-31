import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskElimCertsOccP5Sec

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Disk Elimination — Occupied Residue Disk `P5`
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology Stage2
open scoped Matrix Polynomial

private lemma p5_H1_zero (m : ℤ_[7]) (hm : m ≠ 0) (T2_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2))
    (hHess : qcHessPrim (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 ≠ 0)
    (hDx : qfDx (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 ≠ 0)
    (h1 : qcH1 .P5 m T2_div hT2.deg = 0) :
    p5H1_343 (mod5To343 (PadicInt.toZModPow 5 m)) = 0 := by
  rcases t2P5_cert with ⟨vA2, hM2, m0_2, h0_2, h1_2, hfA2_5, hm4_2, hs5_2, hfA2_Q2, _, hT2_all⟩
  rcases secP5_cert with ⟨m0_s1, m0_s2, h0_s1, h1_s1, h0_s2, h1_s2, hm4_s1, hm4_s2, hs5_s1, hs5_s2, hsec_all⟩
  let fA2 := chowMovingF 1 (t2PwPS .P5 1) vA2 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P5_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P5_b s)) hM2
  rcases toModSer5_coords .P5 with ⟨hx5, hy5, hz5⟩
  let f2QPS := Stage2.evalV 3 fA2 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS
  let f2P0PS := Stage2.evalV 3 fA2 1 0 0
  let l1PS := (diskSpec .P5).xPS + (diskSpec .P5).yPS + (diskSpec .P5).zPS
  let l0PS := lineL0 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS
  let lsecPS := PowerSeries.C (diskSpec .P1).y0 * (diskSpec .P5).zPS - PowerSeries.C (diskSpec .P1).z0 * (diskSpec .P5).yPS
  let ltanPS := PowerSeries.C (diskSpec .P1).x0 * qfDx (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS +
    PowerSeries.C (diskSpec .P1).y0 * qfDy (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS +
    PowerSeries.C (diskSpec .P1).z0 * qfDz (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS
  have hf2Q_Q2 : toTruncSerQ7Hom 2 f2QPS = truncSerQToQ7 2 p5_f2Q_Q2 := by
    have hx := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.1
    have hy := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.2.1
    have hz := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.2.2
    dsimp only [f2QPS]
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 (toTruncSerQ7Hom 2) fA2 = Stage2.mapV 3 (truncSerQToQ7 2) t2P5_fAQ from funext hfA2_Q2,
      hx, hy, hz, ← Stage2.mapV_evalV]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel
  have hf2Q_M5 : toModSerN 5 f2QPS = p5_f2Q_M5 := by
    have h5 : toModSer5 f2QPS = Stage2.evalV 3 t2P5_fA5 (diskX5 .P5) (diskY5 .P5) (diskZ5 .P5) := by
      dsimp only [f2QPS]; rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P5_fA5 from funext hfA2_5, hx5, hy5, hz5]
    rw [toModSerN5_of_toModSer5 h5]; apply modSerN_eq_of_coeff; decide +kernel
  have hf2P0_5 : toModSer5 f2P0PS = p5_f2P0_5 := by
    dsimp only [f2P0PS]; rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P5_fA5 from funext hfA2_5, map_one, map_zero]; decide +kernel
  have hz_5 : toModSer5 (diskSpec .P5).zPS = p5_z_5 := by rw [hz5]; decide +kernel
  have hL1_5 : toModSer5 l1PS = p5_l1_5 := by simp only [l1PS, map_add, hx5, hy5, hz5]; decide +kernel
  have hL0_5 : toModSer5 l0PS = p5_l0_5 := by simp only [l0PS, lineL0, map_add, map_mul, map_ofNat, hy5, hz5]; decide +kernel
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p5_f2Q_Q2 hf2Q_Q2 (by decide) p5_f2Q_M5 hf2Q_M5 (by decide) with
    ⟨h2Q_lt, hq2Q_u, hq2Q_M4, _, h2Q_ev⟩
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p5_f4_Q2 p5_f4_Q2_eq (by decide) p5_f4_M5 p5_f4_M5_eq (by decide) with
    ⟨hf4_lt, hqF4_u, hqF4_M4, _, hf4_ev⟩
  let q2Q := divXPowPS 1 _ h2Q_lt
  let qF4 := divXPowPS 1 _ hf4_lt
  let pU1 := f2P0PS ^ 3 * lsecPS ^ 2 * qF4 ^ 3 * l0PS ^ 13
  let qU1 := q2Q ^ 3 * ltanPS ^ 2 * (diskSpec .P5).zPS ^ 9 * l1PS ^ 3
  have hpU1_M3 : toModSerN 3 pU1 = p5_pU1_3 := by
    dsimp only [pU1, lsecPS, qF4]
    simp only [map_mul, map_pow, toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hf2P0_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 secP5_hlsecP0),
      toModSerN_trunc_occ (by decide : 3 ≤ 4) hqF4_M4,
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hL0_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hqU1_M3 : toModSerN 3 qU1 = p5_qU1_3 := by
    dsimp only [qU1, ltanPS, q2Q]
    simp only [map_mul, map_pow, toModSerN_trunc_occ (by decide : 3 ≤ 4) hq2Q_M4,
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 secP5_hltanA),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hz_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hL1_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hpU1_u : PadicInt.toZMod (PowerSeries.constantCoeff pU1) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 pU1) = p5_pU1_3.coeff 0 := congrArg (fun s : ModSerN 3 => s.coeff 0) hpU1_M3
    rw [hc]; decide
  have hqU1_u : PadicInt.toZMod (PowerSeries.constantCoeff qU1) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 qU1) = p5_qU1_3.coeff 0 := congrArg (fun s : ModSerN 3 => s.coeff 0) hqU1_M3
    rw [hc]; decide
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let p := diskParam .P5 m
  have h7m_ne : ((7 * m : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hm)
  have hne_u : ∀ (q : PowerSeries ℤ_[7]), PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0 →
      (ev q : ℚ_[7]) ≠ 0 := fun q hq h0 =>
    hq (by rw [← toZMod_evalPS (dvd_mul_right 7 m) q, PadicInt.coe_eq_zero.mp h0, map_zero])
  have hf2P0_u : PadicInt.toZMod (PowerSeries.constantCoeff f2P0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f2P0PS).c0 ≠ 0; rw [hf2P0_5]; decide
  have hz_u : PadicInt.toZMod (PowerSeries.constantCoeff (diskSpec .P5).zPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 (diskSpec .P5).zPS).c0 ≠ 0; rw [hz_5]; decide
  have hl0_u : PadicInt.toZMod (PowerSeries.constantCoeff l0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 l0PS).c0 ≠ 0; rw [hL0_5]; decide
  have hf2P0_ne := hne_u f2P0PS hf2P0_u; have hz_ne := hne_u (diskSpec .P5).zPS hz_u; have hl0_ne := hne_u l0PS hl0_u
  have hq2Q_ne := hne_u q2Q hq2Q_u; have hqF4_ne := hne_u qF4 hqF4_u
  have hf2Q_ne : (ev f2QPS : ℚ_[7]) ≠ 0 := by
    rw [show ev f2QPS = (7 * m) ^ 1 * ev q2Q from h2Q_ev m, PadicInt.coe_mul, PadicInt.coe_pow]; exact mul_ne_zero (pow_ne_zero 1 h7m_ne) hq2Q_ne
  have hl1_ne : ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ≠ 0 := diskParam_L1_Q7_ne_occ .P5 m
  have hHess_ne : ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr hHess
  have hDx_ne : ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr hDx
  rcases hT2_all m hm T2_div hT2 hf2Q_ne hf2P0_ne with ⟨_, hd_T2, hv_T2⟩
  rcases hsec_all m hHess_ne hDx_ne with ⟨hlsec_u, hltan_u, _, _, _, _, hd_tan, hv_tan⟩
  have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .P5 .P1 (by decide) (by decide) m
  have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .P5 .P4 (by decide) (by decide) m
  have hd_3T2 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_T2
  have hd_3P1 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_P1
  have hd_3P4 := Disjoint.mono_right (support_zsmul_subset (3 : ℤ) _) hd_P4
  have hd_a := disjoint_support_sub hd_3T2 hd_tan
  have hd_b := disjoint_support_add hd_a hd_3P1
  have h1' := h1; unfold qcH1 at h1'
  rw [Eclean1Q7_eq, h7LocQ7_add_right hd_b hd_3P4, h7LocQ7_add_right hd_a hd_3P1,
    h7LocQ7_sub_right hd_3T2 hd_tan, h7LocQ7_zsmul_right 3 hd_T2,
    h7LocQ7_zsmul_right 3 hd_P1, h7LocQ7_zsmul_right 3 hd_P4, hv_T2, hv_tan] at h1'
  have hlog_comb :
      -3 * log7 (((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7])) +
      log7 ((((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) /
        (((diskSpec .P1).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P1).y0 * qfDy p.1 p.2.1 p.2.2 + (diskSpec .P1).z0 * qfDz p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ^ 2) /
        (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (((diskSpec .P1).y0 * p.2.2 - (diskSpec .P1).z0 * p.2.1 : ℤ_[7]) : ℚ_[7]) ^ 2)) +
      log7 (qcPsi1Q7 .P5 m) =
      log7 ((ev pU1 : ℚ_[7]) / (ev qU1 : ℚ_[7])) := by
    have hev_lsec : (diskSpec .P1).y0 * p.2.2 - (diskSpec .P1).z0 * p.2.1 = ev lsecPS := by
      simp only [ev, p, lsecPS, map_sub, map_mul, evalPS_C]; rfl
    have hev_ltan : (diskSpec .P1).x0 * qfDx p.1 p.2.1 p.2.2 + (diskSpec .P1).y0 * qfDy p.1 p.2.1 p.2.2 + (diskSpec .P1).z0 * qfDz p.1 p.2.1 p.2.2 = ev ltanPS := by
      simp only [ev, p, ltanPS, qfDx, qfDy, qfDz, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, evalPS_C]; rfl
    have hlsec_ne : (ev lsecPS : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (fun h0 => hlsec_u (by rw [hev_lsec, h0, map_zero]))
    have hltan_ne : (ev ltanPS : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (fun h0 => hltan_u (by rw [hev_ltan, h0, map_zero]))
    have hL1_ev : ev l1PS = p.1 + p.2.1 + p.2.2 := by simp only [ev, p, l1PS, map_add]; rfl
    have hL1_coe : ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) = (p.1 : ℚ_[7]) + p.2.1 + p.2.2 := by simp
    have hPsi1N : ((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev (qcF4Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) : ℚ_[7]) ^ 3 * ((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * (ev l0PS : ℚ_[7]) ^ 13 := by
      have h : qcPsi1Num p.1 p.2.1 p.2.2 = (ev (qcF4Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS)) ^ 3 * qfDx p.1 p.2.1 p.2.2 * (ev l0PS) ^ 13 := by
        simp only [ev, p, qcPsi1Num, qcF4Prim, lineL0, l0PS, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow]
    have hPsi1D : ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev (diskSpec .P5).zPS : ℚ_[7]) ^ 9 * ((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 13 := by
      have h : qcPsi1Den p.1 p.2.1 p.2.2 = (ev (diskSpec .P5).zPS) ^ 9 * qcHessPrim p.1 p.2.1 p.2.2 * (p.1 + p.2.1 + p.2.2) ^ 13 := by
        simp only [ev, p, qcPsi1Den, lineL1, map_add, map_mul, map_pow]; rfl
      rw [h, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow]; simp
    have hA_ne : ((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf2Q_ne (pow_ne_zero 3 hl1_ne)) hf2P0_ne
    have hB_ne : (((qcHessPrim p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) * ((p.1 + p.2.1 + p.2.2 : ℤ_[7]) : ℚ_[7]) / (ev ltanPS : ℚ_[7]) ^ 2) /
        (((qfDx p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / (ev lsecPS : ℚ_[7]) ^ 2) ≠ 0 :=
      div_ne_zero (div_ne_zero (mul_ne_zero hHess_ne (hL1_coe.symm ▸ hl1_ne)) (pow_ne_zero 2 hltan_ne)) (div_ne_zero hDx_ne (pow_ne_zero 2 hlsec_ne))
    have hD_ne : qcPsi1Q7 .P5 m ≠ 0 := by
      unfold qcPsi1Q7; dsimp only; change ((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0
      rw [hPsi1N, hPsi1D, show ev (qcF4Prim _ _ _) = (7 * m) ^ 1 * ev qF4 from hf4_ev m]
      simp only [PadicInt.coe_mul, PadicInt.coe_pow]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqF4_ne)) hDx_ne) (pow_ne_zero 13 hl0_ne))
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 9 hz_ne) hHess_ne) (pow_ne_zero 13 hl1_ne))
    rw [hev_lsec, hev_ltan]
    have hpow3 : ∀ (x : ℚ_[7]), x ≠ 0 → -3 * log7 x = log7 (x ^ (-3 : ℤ)) := fun x hx => by rw [log7_zpow hx (-3)]; norm_num
    rw [hpow3 _ hA_ne, ← log7_mul (zpow_ne_zero (-3) hA_ne) hB_ne, ← log7_mul (mul_ne_zero (zpow_ne_zero (-3) hA_ne) hB_ne) hD_ne]
    congr 1; unfold qcPsi1Q7; dsimp only
    change ((ev f2QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3 / (ev f2P0PS : ℚ_[7])) ^ (-3 : ℤ) * _ *
      (((qcPsi1Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi1Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])) = _
    rw [hPsi1N, hPsi1D, show ev f2QPS = (7 * m) ^ 1 * ev q2Q from h2Q_ev m,
      show ev (qcF4Prim _ _ _) = (7 * m) ^ 1 * ev qF4 from hf4_ev m, hL1_coe]
    simp only [pU1, qU1, map_mul, map_pow, hL1_ev, hL1_coe, PadicInt.coe_mul, PadicInt.coe_pow]
    exact (by
      intro v7m vl1 vq2Q vf2P0 vl0 vlsec vltan vqF4 vz vHess vDx
        (h1 : v7m ≠ 0) (h2 : vl1 ≠ 0) (h3 : vq2Q ≠ 0) (h4 : vf2P0 ≠ 0) (h5 : vl0 ≠ 0) (h6 : vlsec ≠ 0)
        (h7 : vltan ≠ 0) (h8 : vqF4 ≠ 0) (h9 : vz ≠ 0) (h10 : vHess ≠ 0) (h11 : vDx ≠ 0)
      simp only [zpow_neg, zpow_ofNat]; field_simp :
      ∀ (v7m vl1 vq2Q vf2P0 vl0 vlsec vltan vqF4 vz vHess vDx : ℚ_[7]),
        v7m ≠ 0 → vl1 ≠ 0 → vq2Q ≠ 0 → vf2P0 ≠ 0 → vl0 ≠ 0 → vlsec ≠ 0 → vltan ≠ 0 → vqF4 ≠ 0 → vz ≠ 0 → vHess ≠ 0 → vDx ≠ 0 →
        (((v7m ^ 1 * vq2Q) / vl1 ^ 3 / vf2P0) ^ (-3 : ℤ)) *
        ((vHess * vl1 / vltan ^ 2) / (vDx / vlsec ^ 2)) *
        (((v7m ^ 1 * vqF4) ^ 3 * vDx * vl0 ^ 13) / (vz ^ 9 * vHess * vl1 ^ 13)) =
        (vf2P0 ^ 3 * vlsec ^ 2 * vqF4 ^ 3 * vl0 ^ 13) / (vq2Q ^ 3 * vltan ^ 2 * vz ^ 9 * vl1 ^ 3))
      _ _ _ _ _ _ _ _ _ _ _ h7m_ne hl1_ne hq2Q_ne hf2P0_ne hl0_ne hlsec_ne hltan_ne hqF4_ne hz_ne hHess_ne hDx_ne
  have h0 := congrArg (fun x => mod5To343 (PadicInt.toZModPow 5 x)) h1'
  rw [map_zero, map_zero] at h0; rw [← h0]
  let LsecPS := secLineV1 (PowerSeries.C (diskSpec .P1).x0) (PowerSeries.C (diskSpec .P1).y0)
    (PowerSeries.C (diskSpec .P1).z0) (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS
  let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P5_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
  let mS1 := m0_s1 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P3 m0_s1 h0_s1 h1_s1)
  let mS2 := m0_s2 + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 1 LsecPS .P4 m0_s2 h0_s2 h1_s2)
  have hmT2 : ∀ j : Fin 3, mod5To343 (PadicInt.toZModPow 5 (mB2 j)) =
      henselM343 (t2P5_m4 j) (t2P5_s5 j) (mod5To343 (PadicInt.toZModPow 5 m)) := fun j =>
    mod5To343_hensel_root 3 (t2P5_B3 j) fA2 (m0_2 j) (h0_2 j) (h1_2 j) (t2P5_m4 j) (t2P5_s5 j) (hm4_2 j) (hs5_2 j) m
  have hmS1 : mod5To343 (PadicInt.toZModPow 5 mS1) = henselM343 0 secP5_s5_1 (mod5To343 (PadicInt.toZModPow 5 m)) :=
    mod5To343_hensel_root 1 .P3 LsecPS m0_s1 h0_s1 h1_s1 0 secP5_s5_1 hm4_s1 hs5_s1 m
  have hmS2 : mod5To343 (PadicInt.toZModPow 5 mS2) = henselM343 0 secP5_s5_2 (mod5To343 (PadicInt.toZModPow 5 m)) :=
    mod5To343_hensel_root 1 .P4 LsecPS m0_s2 h0_s2 h1_s2 0 secP5_s5_2 hm4_s2 hs5_s2 m
  have hcomb_eq : mod5To343 (PadicInt.toZModPow 5 (
      -trueGlobalQ1 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P5 m))) +
      log7 ((ev pU1 : ℚ_[7]) / (ev qU1 : ℚ_[7])) +
      4 * h7LocQ7 (ptDiv0Q7 .P5 m) baseOffsetQ7 -
      3 * h7LocQ7 (ptDiv0Q7 .P5 m) (WBasisQ7 1) -
      3 * h7LocQ7 (ptDiv0Q7 .P5 m) (WBasisQ7 2) +
      2 * h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 .P1) +
      3 * h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 .P2) +
      5 * h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 .P3) -
      h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 .P4) +
      3 * ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P5 m) ⟨tinyDiv [(t2P5_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩ +
      2 * (h7LocQ7 (ptDiv0Q7 .P5 m) ⟨tinyDiv [(.P3, mS1, 0)], degDiv_tinyDiv _⟩ +
           h7LocQ7 (ptDiv0Q7 .P5 m) ⟨tinyDiv [(.P4, mS2, 0)], degDiv_tinyDiv _⟩))) =
      p5H1_343 (mod5To343 (PadicInt.toZModPow 5 m)) := by
    dsimp only [ev]
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, Fin.sum_univ_three,
      toZModPow5_trueGlobalQ1_disk, mod5To343_globalQ1Disk5,
      mod5To343_log7_unit_div_N3 hpU1_u hqU1_u hpU1_M3 hqU1_M3,
      toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To343_h7TinyBaseOffset5,
      toZModPow5_h7LocQ7_ptDiv0_WBasis, mod5To343_h7TinyW5,
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P5 .P1 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P5 .P2 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P5 .P3 (by decide) (by decide),
      toZModPow5_h7LocQ7_ptDiv0_baseAlt .P5 .P4 (by decide) (by decide),
      mod5To343_h7TinyBaseAlt5]
    rw [mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P5 (t2P5_B3 0) (by decide) (by decide),
      mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P5 (t2P5_B3 1) (by decide) (by decide),
      mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P5 (t2P5_B3 2) (by decide) (by decide),
      mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P5 .P3 (by decide) (by decide),
      mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P5 .P4 (by decide) (by decide),
      hmT2 0, hmT2 1, hmT2 2, hmS1, hmS2]
    rw [show t2P5_B3 0 = .P1 from rfl, show t2P5_B3 1 = .P2 from rfl, show t2P5_B3 2 = .P3 from rfl]
    unfold p5H1_343 p5Base343 p5Tiny343 p5Off343 p5W343; ring
  rw [← hcomb_eq]; congr 2
  dsimp only [ev, p, f2QPS, f2P0PS, fA2, LsecPS] at hlog_comb ⊢
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    rlineWDiv_two, rlineWDiv_three, add_zero, zero_add, Fin.sum_univ_three, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  rw [show baseAltQ7 (t2P5_B3 0) = baseAltQ7 .P1 from rfl, show baseAltQ7 (t2P5_B3 1) = baseAltQ7 .P2 from rfl,
    show baseAltQ7 (t2P5_B3 2) = baseAltQ7 .P3 from rfl]
  linear_combination -hlog_comb


private lemma p5_c0_zero
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P5_B3 j)) = 0)
    (hm0_2 : ∀ j : Fin 3, m0_2 j = 0)
    (hfA20_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA2) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P5_fA0Q)
    (hfA30_rat : Stage2.mapV 3 (algebraMap ℤ_[7] ℚ_[7]) (Stage2.mapV 3 PowerSeries.constantCoeff fA3) = Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P5_fA0Q)
    (q2Q qG5 qF4 qXmZ : PowerSeries ℤ_[7])
    (hq2Q_c0 : ((PowerSeries.constantCoeff q2Q : ℤ_[7]) : ℚ_[7]) = (p5_f2Q_Q2.coeff ⟨1, by omega⟩ : ℚ_[7]))
    (hqG5_c0 : ((PowerSeries.constantCoeff qG5 : ℤ_[7]) : ℚ_[7]) = (p5_g5_Q2.coeff ⟨1, by omega⟩ : ℚ_[7]))
    (hqF4_c0 : ((PowerSeries.constantCoeff qF4 : ℤ_[7]) : ℚ_[7]) = (p5_f4_Q2.coeff ⟨1, by omega⟩ : ℚ_[7]))
    (hqXmZ_c0 : ((PowerSeries.constantCoeff qXmZ : ℤ_[7]) : ℚ_[7]) = (p5_xmz_Q2.coeff ⟨1, by omega⟩ : ℚ_[7])) :
    let f2P0PS := Stage2.evalV 3 fA2 1 0 0
    let f3QPS := Stage2.evalV 3 fA3 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS
    let f3P0PS := Stage2.evalV 3 fA3 1 0 0
    let xmyzPS := (diskSpec .P5).xPS - (diskSpec .P5).yPS - (diskSpec .P5).zPS
    let pU2 := -(f3P0PS * q2Q * qG5 * xmyzPS)
    let qU2 := f3QPS * f2P0PS * qF4 * qXmZ * (diskSpec .P5).zPS
    (6 : ℤ_[7]) * (
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P5 0))) +
      log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) +
      h7LocQ7 (baseDiv0Q7 .P5) baseOffsetQ7 -
      h7LocQ7 (baseDiv0Q7 .P5) (WBasisQ7 0) +
      h7LocQ7 (baseDiv0Q7 .P5) (WBasisQ7 1) +
      h7LocQ7 (baseDiv0Q7 .P5) (WBasisQ7 2) -
      2 * h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .P2) +
      2 * h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .P4) +
      h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .V0) +
      h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .V1) +
      h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .V3) +
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P5) ⟨tinyDiv [(t3P5_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P5) ⟨tinyDiv [(t2P5_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) = 0 := by
  intro f2P0PS f3QPS f3P0PS xmyzPS pU2 qU2
  have ht2z : ∀ j : Fin 3, (⟨tinyDiv [(t2P5_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 := fun j =>
    Subtype.ext (by rw [hm0_2 j]; change tinyDiv _ = 0; simp [tinyDiv])
  simp only [ht2z, h7LocQ7_zero_right, Finset.sum_const_zero, sub_zero]
  have h30_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P5_fA0Q ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨(3, 0, 0), by decide⟩; simp [Stage2.mapV, t3P5_fA0Q, mkV3] at h
  have h20_ne : Stage2.mapV 3 (Rat.castHom ℚ_[7]) t2P5_fA0Q ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨(3, 0, 0), by decide⟩; simp [Stage2.mapV, t2P5_fA0Q, mkV3] at h
  have hA_ne : Stage2.mapV 2 (Rat.castHom ℚ_[7]) (Stage2.mapV 2 (Int.castRingHom ℚ) p5_A_V2Z) ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨(2, 0, 0), by decide⟩; simp [Stage2.mapV, p5_A_V2Z] at h
  have hZ_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineZ_V1 ≠ 0 := fun h0 => by
    have h := Stage2.mapV_evalV 1 (Rat.castHom ℚ_[7]) certLineZ_V1 0 0 1
    rw [h0, Stage2.evalV_zero, show Stage2.evalV 1 certLineZ_V1 0 0 1 = 1 by decide +kernel, map_one] at h; exact one_ne_zero h
  have hY2_ne : Stage2.mapV 2 (Rat.castHom ℚ_[7]) certConicY2mXZ_V2 ≠ 0 := fun h0 => by
    have h := Stage2.mapV_evalV 2 (Rat.castHom ℚ_[7]) certConicY2mXZ_V2 0 1 0
    rw [h0, Stage2.evalV_zero, show Stage2.evalV 2 certConicY2mXZ_V2 0 1 0 = 1 by decide +kernel, map_one] at h; exact one_ne_zero h
  have hXmZ_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 ≠ 0 := fun h0 => by
    have h := Stage2.mapV_evalV 1 (Rat.castHom ℚ_[7]) certLineXmZ_V1 1 0 0
    rw [h0, Stage2.evalV_zero, show Stage2.evalV 1 certLineXmZ_V1 1 0 0 = 1 by decide +kernel, map_one] at h; exact one_ne_zero h
  have hXmYmZ_ne : Stage2.mapV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1 ≠ 0 := fun h0 => by
    have h := Stage2.mapV_evalV 1 (Rat.castHom ℚ_[7]) certLineXmYmZ_V1 1 0 0
    rw [h0, Stage2.evalV_zero, show Stage2.evalV 1 certLineXmYmZ_V1 1 0 0 = 1 by decide +kernel, map_one] at h; exact one_ne_zero h
  have hdiv20 := p5_fA20_divHom h20_ne
  have hdiv30A := p5_fA30_sub_2AP5_divHom fA3 m0_3 h0_3 hfA30_rat h30_ne hA_ne
  let u :=
    (Stage2.toFuncFieldUnit 3 _ h30_ne) ^ (6 : ℤ) *
    (Stage2.toFuncFieldUnit 2 _ hA_ne) ^ (-12 : ℤ) *
    (Stage2.toFuncFieldUnit 3 _ h20_ne) ^ (-6 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hZ_ne) ^ (-3 : ℤ) *
    (Stage2.toFuncFieldUnit 2 _ hY2_ne) ^ (2 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hXmZ_ne) ^ (16 : ℤ) *
    (Stage2.toFuncFieldUnit 1 _ hXmYmZ_ne) ^ (7 : ℤ)
  have hdiv_u : Stage2.divFunc u =
      ((-23 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P3) + (-6 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P6) + (-1 : ℤ) • (baseAltQ7 .P2 - baseAltQ7 .P6)) +
      (6 : ℤ) • baseOffsetQ7 - (6 : ℤ) • WBasisQ7 0 + (6 : ℤ) • WBasisQ7 1 + (6 : ℤ) • WBasisQ7 2 -
      (12 : ℤ) • baseAltQ7 .P2 + (12 : ℤ) • baseAltQ7 .P4 +
      (6 : ℤ) • baseAltQ7 .V0 + (6 : ℤ) • baseAltQ7 .V1 + (6 : ℤ) • baseAltQ7 .V3 +
      (6 : ℤ) • ∑ j : Fin 3, ⟨tinyDiv [(t3P5_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ := by
    apply Subtype.ext; change Stage2.divFuncRaw u = _
    simp only [u, Stage2.divFuncRaw_mul, divFuncRaw_zpow, divFuncRaw_toFuncFieldUnit_eq, Nat.cast_ofNat]
    have hR1_eq : RLineF ℚ_[7] 1 = (3 : ℤ) • D0_altQ7 - baseOffsetQ7.1 - (WBasisQ7 0).1 := by
      simpa [rlineWDiv] using RLineF_eq_rlineWDiv 1
    have hR2_eq : RLineF ℚ_[7] 2 = (3 : ℤ) • D0_altQ7 - baseOffsetQ7.1 - (WBasisQ7 1).1 := by
      simpa [rlineWDiv] using RLineF_eq_rlineWDiv 2
    have hR3_eq : RLineF ℚ_[7] 3 = (3 : ℤ) • D0_altQ7 - baseOffsetQ7.1 - (WBasisQ7 2).1 := by
      simpa [rlineWDiv] using RLineF_eq_rlineWDiv 3
    have hcomb30 : (6 : ℤ) • Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P5_fA0Q) h30_ne +
        (-12 : ℤ) • Stage2.divHom 2 (Stage2.mapV 2 (Rat.castHom ℚ_[7]) (Stage2.mapV 2 (Int.castRingHom ℚ) p5_A_V2Z)) hA_ne =
        (6 : ℤ) • (Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P5_fA0Q) h30_ne -
          (2 : ℤ) • Stage2.divHom 2 (Stage2.mapV 2 (Rat.castHom ℚ_[7]) (Stage2.mapV 2 (Int.castRingHom ℚ) p5_A_V2Z)) hA_ne) := by
      ext pl; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    have h30_sub : (6 : ℤ) • (Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P5_fA0Q) h30_ne - (3 : ℤ) • Stage2.H_Z ℚ_[7]) +
        (-12 : ℤ) • (Stage2.divHom 2 (Stage2.mapV 2 (Rat.castHom ℚ_[7]) (Stage2.mapV 2 (Int.castRingHom ℚ) p5_A_V2Z)) hA_ne - (2 : ℤ) • Stage2.H_Z ℚ_[7]) =
        (6 : ℤ) • (Stage2.divHom 3 (Stage2.mapV 3 (Rat.castHom ℚ_[7]) t3P5_fA0Q) h30_ne -
          (2 : ℤ) • Stage2.divHom 2 (Stage2.mapV 2 (Rat.castHom ℚ_[7]) (Stage2.mapV 2 (Int.castRingHom ℚ) p5_A_V2Z)) hA_ne) +
        (6 : ℤ) • Stage2.H_Z ℚ_[7] := by
      ext pl; simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    rw [h30_sub, hdiv30A, hdiv20, divHom_Z_Q7_occ hZ_ne, divHom_Y2mXZ_Q7_occ hY2_ne, divHom_XmZ_Q7_occ hXmZ_ne, divHom_XmYmZ_Q7_occ hXmYmZ_ne,
      hR1_eq, hR2_eq, hR3_eq]
    ext pl
    simp only [Fin.sum_univ_three, AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul,
      baseAltQ7, baseOffsetQ7, tinyDiv, t3P5_B3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, add_zero]
    ring
  have hlead := (p5_uConst_lead h30_ne hA_ne h20_ne hZ_ne hY2_ne hXmZ_ne hXmYmZ_ne).2
  have hloc_u : h7LocQ7 (baseDiv0Q7 .P5) (Stage2.divFunc u) =
      -6 * trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P5 0))) +
      6 * h7LocQ7 (baseDiv0Q7 .P5) baseOffsetQ7 -
      6 * h7LocQ7 (baseDiv0Q7 .P5) (WBasisQ7 0) +
      6 * h7LocQ7 (baseDiv0Q7 .P5) (WBasisQ7 1) +
      6 * h7LocQ7 (baseDiv0Q7 .P5) (WBasisQ7 2) -
      12 * h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .P2) +
      12 * h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .P4) +
      6 * h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .V0) +
      6 * h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .V1) +
      6 * h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .V3) +
      6 * ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P5) ⟨tinyDiv [(t3P5_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ := by
    have hdB : ∀ (B : Disk11), B ≠ .P5 → B ≠ .P0 → Disjoint (baseDiv0Q7 .P5).1.support (baseAltQ7 B).1.support :=
      fun B h5 h0 => disjoint_ptDiv0Q7_baseAltQ7 .P5 B h5.symm h0 0
    have hdT : ∀ (B : Disk11) (x : ℤ_[7]), B ≠ .P5 → B ≠ .P0 → Disjoint (baseDiv0Q7 .P5).1.support (tinyDiv [(B, x, 0)]).support :=
      fun B x h5 h0 => disjoint_ptDiv0Q7_tinyDiv1 .P5 B h5 h0 0 x
    have hdO : Disjoint (baseDiv0Q7 .P5).1.support baseOffsetQ7.1.support := disjoint_ptDiv0Q7_baseOffsetQ7 .P5 0
    have hdW : ∀ k : Fin 3, Disjoint (baseDiv0Q7 .P5).1.support (WBasisQ7 k).1.support := fun k => disjoint_baseDiv0Q7_WBasisQ7 .P5 k
    have hd_EP5 : Disjoint (baseDiv0Q7 .P5).1.support
        ((-23 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P3) + (-6 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P6) + (-1 : ℤ) • (baseAltQ7 .P2 - baseAltQ7 .P6)).1.support :=
      disjoint_support_add (disjoint_support_add
        (Disjoint.mono_right (support_zsmul_subset (-23 : ℤ) _) (disjoint_support_sub (hdB .P1 (by decide) (by decide)) (hdB .P3 (by decide) (by decide))))
        (Disjoint.mono_right (support_zsmul_subset (-6 : ℤ) _) (disjoint_support_sub (hdB .P1 (by decide) (by decide)) (hdB .P6 (by decide) (by decide)))))
        (Disjoint.mono_right (support_zsmul_subset (-1 : ℤ) _) (disjoint_support_sub (hdB .P2 (by decide) (by decide)) (hdB .P6 (by decide) (by decide))))
    have hd_t3 : Disjoint (baseDiv0Q7 .P5).1.support (∑ j : Fin 3, (⟨tinyDiv [(t3P5_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7])).1.support := by
      rw [Fin.sum_univ_three]
      exact disjoint_support_add (disjoint_support_add (hdT (t3P5_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P5_B3 1) (m0_3 1) (by decide) (by decide))) (hdT (t3P5_B3 2) (m0_3 2) (by decide) (by decide))
    rw [hdiv_u]
    have h1 := disjoint_support_add hd_EP5 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) hdO)
    have h2 := disjoint_support_sub h1 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdW 0))
    have h3 := disjoint_support_add h2 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdW 1))
    have h4 := disjoint_support_add h3 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdW 2))
    have h5 := disjoint_support_sub h4 (Disjoint.mono_right (support_zsmul_subset (12 : ℤ) _) (hdB .P2 (by decide) (by decide)))
    have h6 := disjoint_support_add h5 (Disjoint.mono_right (support_zsmul_subset (12 : ℤ) _) (hdB .P4 (by decide) (by decide)))
    have h7 := disjoint_support_add h6 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdB .V0 (by decide) (by decide)))
    have h8 := disjoint_support_add h7 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdB .V1 (by decide) (by decide)))
    have h9 := disjoint_support_add h8 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdB .V3 (by decide) (by decide)))
    rw [h7LocQ7_add_right h9 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) hd_t3),
      h7LocQ7_add_right h8 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdB .V3 (by decide) (by decide))),
      h7LocQ7_add_right h7 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdB .V1 (by decide) (by decide))),
      h7LocQ7_add_right h6 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdB .V0 (by decide) (by decide))),
      h7LocQ7_add_right h5 (Disjoint.mono_right (support_zsmul_subset (12 : ℤ) _) (hdB .P4 (by decide) (by decide))),
      h7LocQ7_sub_right h4 (Disjoint.mono_right (support_zsmul_subset (12 : ℤ) _) (hdB .P2 (by decide) (by decide))),
      h7LocQ7_add_right h3 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdW 2)),
      h7LocQ7_add_right h2 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdW 1)),
      h7LocQ7_sub_right h1 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) (hdW 0)),
      h7LocQ7_add_right hd_EP5 (Disjoint.mono_right (support_zsmul_subset (6 : ℤ) _) hdO),
      h7LocQ7_zsmul_right 6 hd_t3, h7LocQ7_zsmul_right 6 (hdB .V3 (by decide) (by decide)),
      h7LocQ7_zsmul_right 6 (hdB .V1 (by decide) (by decide)), h7LocQ7_zsmul_right 6 (hdB .V0 (by decide) (by decide)),
      h7LocQ7_zsmul_right 12 (hdB .P4 (by decide) (by decide)), h7LocQ7_zsmul_right 12 (hdB .P2 (by decide) (by decide)),
      h7LocQ7_zsmul_right 6 (hdW 2), h7LocQ7_zsmul_right 6 (hdW 1), h7LocQ7_zsmul_right 6 (hdW 0), h7LocQ7_zsmul_right 6 hdO]
    have hG2 := trueGlobalQ2_P5_eq
    have hEP5_eq : (-23 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P3) + (-6 : ℤ) • (baseAltQ7 .P1 - baseAltQ7 .P6) + (-1 : ℤ) • (baseAltQ7 .P2 - baseAltQ7 .P6) =
        (-23 : ℤ) • (baseDiv0Q7 .P1 - baseDiv0Q7 .P3) + (-6 : ℤ) • (baseDiv0Q7 .P1 - baseDiv0Q7 .P6) + (-1 : ℤ) • (baseDiv0Q7 .P2 - baseDiv0Q7 .P6) := by
      apply Subtype.ext; ext v
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, baseAltQ7, baseDiv0Q7,
        Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    have hsum3 : h7LocQ7 (baseDiv0Q7 .P5) (∑ j : Fin 3, ⟨tinyDiv [(t3P5_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) =
        ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P5) ⟨tinyDiv [(t3P5_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three,
        h7LocQ7_add_right (disjoint_support_add (hdT (t3P5_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P5_B3 1) (m0_3 1) (by decide) (by decide))) (hdT (t3P5_B3 2) (m0_3 2) (by decide) (by decide)),
        h7LocQ7_add_right (hdT (t3P5_B3 0) (m0_3 0) (by decide) (by decide)) (hdT (t3P5_B3 1) (m0_3 1) (by decide) (by decide))]
    rw [hEP5_eq, hsum3]; push_cast; linear_combination hG2
  have hpq0 : ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) = (-23 : ℚ_[7]) / 24 := by
    have hev0 : ∀ p : PowerSeries ℤ_[7], evalPS 0 (dvd_zero 7) p = PowerSeries.constantCoeff p := fun p => evalPSFun_zero_arg p
    rw [hev0 pU2, hev0 qU2]
    have hP5c0 : algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P5).xPS) = 1 ∧
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P5).yPS) = -1 ∧
        algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P5).zPS) = 1 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P5).coeff0_coords.1]; simp [diskSpec]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P5).coeff0_coords.2.1]; simp [diskSpec]
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P5).coeff0_coords.2.2]; simp [diskSpec]
    have hf3P0_0 : ((PowerSeries.constantCoeff f3P0PS : ℤ_[7]) : ℚ_[7]) = (-69 : ℚ_[7]) / 47 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA3 1 0 0)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA30_rat, map_one, map_zero, map_one, map_zero,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t3P5_fA0Q 1 0 0 = (-69 : ℚ) / 47)
    have hf2P0_0 : ((PowerSeries.constantCoeff f2P0PS : ℤ_[7]) : ℚ_[7]) = -2 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA2 1 0 0)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA20_rat, map_one, map_zero, map_one, map_zero,
        ← map_one (Rat.castHom ℚ_[7]), ← map_zero (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t2P5_fA0Q 1 0 0 = -2)
    have hf3Q_0 : ((PowerSeries.constantCoeff f3QPS : ℤ_[7]) : ℚ_[7]) = (-486 : ℚ_[7]) / 47 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (Stage2.evalV 3 fA3 _ _ _)) = _
      rw [Stage2.mapV_evalV, Stage2.mapV_evalV, hfA30_rat, hP5c0.1, hP5c0.2.1, hP5c0.2.2,
        ← map_one (Rat.castHom ℚ_[7]), ← map_neg (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
      simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t3P5_fA0Q 1 (-1) 1 = (-486 : ℚ) / 47)
    have hxmyz_0 : ((PowerSeries.constantCoeff xmyzPS : ℤ_[7]) : ℚ_[7]) = 1 := by
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff xmyzPS) = 1
      simp only [xmyzPS, map_sub, hP5c0.1, hP5c0.2.1, hP5c0.2.2]; norm_num
    have hz_0 : ((PowerSeries.constantCoeff (diskSpec .P5).zPS : ℤ_[7]) : ℚ_[7]) = 1 := hP5c0.2.2
    simp only [pU2, qU2, map_neg, map_mul, PadicInt.coe_neg, PadicInt.coe_mul, hf3P0_0, hq2Q_c0, hqG5_c0, hxmyz_0,
      hf3Q_0, hf2P0_0, hqF4_c0, hqXmZ_c0, hz_0]
    norm_num [p5_f2Q_Q2, p5_g5_Q2, p5_f4_Q2, p5_xmz_Q2]
  have hlog_sum : log7 ((191102976 : ℚ_[7]) / 148035889) + 6 * log7 ((-23 : ℚ_[7]) / 24) = 0 := by
    have h6 : (6 : ℤ_[7]) * log7 ((-23 : ℚ_[7]) / 24) = log7 (((-23 : ℚ_[7]) / 24) ^ (6 : ℕ)) := by
      simpa using (log7_pow (by norm_num : ((-23 : ℚ_[7]) / 24) ≠ 0) 6).symm
    rw [h6, ← log7_mul (by norm_num) (by norm_num),
      show ((191102976 : ℚ_[7]) / 148035889) * (((-23 : ℚ_[7]) / 24) ^ (6 : ℕ)) = 1 by norm_num, log7_one]
  rw [hpq0]; linear_combination hloc_u.symm + hlead + hlog_sum

private lemma p5_H2_zero
    (m : ℤ_[7]) (hm : m ≠ 0) (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2))
    (h2 : qcH2 .P5 m T2_div T3_div hT2.deg hT3.deg = 0)
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P5_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P5_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P5_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P5_B3 j)))) ≠ 0)
    (hf2P0_5 : toModSer5 (Stage2.evalV 3 fA2 1 0 0) = p5_f2P0_5)
    (hf3Q_5 : toModSer5 (Stage2.evalV 3 fA3 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) = p5_f3Q_5)
    (hf3P0_5 : toModSer5 (Stage2.evalV 3 fA3 1 0 0) = p5_f3P0_5)
    (hxmyz_5 : toModSer5 ((diskSpec .P5).xPS - (diskSpec .P5).yPS - (diskSpec .P5).zPS) = p5_xmyz_5)
    (hz_5 : toModSer5 (diskSpec .P5).zPS = p5_z_5)
    (hT2_all :
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) : ℚ_[7]) ≠ 0 →
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 1 0 0) : ℚ_[7]) ≠ 0 →
      let mB : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P5_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t2P5_m4 j) (t2P5_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .P5 m).1.support (subD0Q7 3 T2_div hT2.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .P5 m) (subD0Q7 3 T2_div hT2.deg) =
        log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) : ℚ_[7]) /
          (((diskParam .P5 m).1 : ℚ_[7]) + (diskParam .P5 m).2.1 + (diskParam .P5 m).2.2) ^ 3) /
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 1 0 0) : ℚ_[7])) +
        (([2, 3].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P5 m) baseOffsetQ7 +
        ([2, 3].map (fun l => h7LocQ7 (ptDiv0Q7 .P5 m) (rlineWDiv l))).sum -
        (([] : List (Disk11 × ℤ)).map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 (t2P5_B3 j)) + h7LocQ7 (ptDiv0Q7 .P5 m) ⟨tinyDiv [(t2P5_B3 j, mB j, 0)], degDiv_tinyDiv _⟩))
    (hT3_all :
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) : ℚ_[7]) ≠ 0 →
      (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 1 0 0) : ℚ_[7]) ≠ 0 →
      let mB : Fin 3 → ℤ_[7] := fun j => m0_3 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA3 (t3P5_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
      (∀ j : Fin 3, mod5To4 (PadicInt.toZModPow 5 (mB j)) = mod5To4 (henselM5 (t3P5_m4 j) (t3P5_s5 j) (PadicInt.toZModPow 5 m))) ∧
      Disjoint (ptDiv0Q7 .P5 m).1.support (subD0Q7 4 T3_div hT3.deg).1.support ∧
      h7LocQ7 (ptDiv0Q7 .P5 m) (subD0Q7 4 T3_div hT3.deg) =
        log7 (((evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) : ℚ_[7]) /
          (((diskParam .P5 m).1 : ℚ_[7]) + (diskParam .P5 m).2.1 + (diskParam .P5 m).2.2) ^ 3) /
          (evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA3 1 0 0) : ℚ_[7])) +
        (([1].length : ℤ) - 3) * h7LocQ7 (ptDiv0Q7 .P5 m) baseOffsetQ7 +
        ([1].map (fun l => h7LocQ7 (ptDiv0Q7 .P5 m) (rlineWDiv l))).sum -
        ([(.P2, (1 : ℤ)), (.P3, 1)].map (fun (bk : Disk11 × ℤ) => (bk.2 : ℤ_[7]) * h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 bk.1))).sum -
        ∑ j : Fin 3, (h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 (t3P5_B3 j)) + h7LocQ7 (ptDiv0Q7 .P5 m) ⟨tinyDiv [(t3P5_B3 j, mB j, 0)], degDiv_tinyDiv _⟩))
    (q2Q qG5 qF4 qXmZ : PowerSeries ℤ_[7])
    (hq2Q_u : PadicInt.toZMod (PowerSeries.constantCoeff q2Q) ≠ 0)
    (hqG5_u : PadicInt.toZMod (PowerSeries.constantCoeff qG5) ≠ 0)
    (hqF4_u : PadicInt.toZMod (PowerSeries.constantCoeff qF4) ≠ 0)
    (hqXmZ_u : PadicInt.toZMod (PowerSeries.constantCoeff qXmZ) ≠ 0)
    (h2Q_ev : evalPS (7 * m) (dvd_mul_right 7 m) (Stage2.evalV 3 fA2 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) = (7 * m) ^ 1 * evalPS (7 * m) (dvd_mul_right 7 m) q2Q)
    (hg5_ev : evalPS (7 * m) (dvd_mul_right 7 m) (qcG5Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) = (7 * m) ^ 1 * evalPS (7 * m) (dvd_mul_right 7 m) qG5)
    (hf4_ev : evalPS (7 * m) (dvd_mul_right 7 m) (qcF4Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) = (7 * m) ^ 1 * evalPS (7 * m) (dvd_mul_right 7 m) qF4)
    (hxmz_ev : evalPS (7 * m) (dvd_mul_right 7 m) ((diskSpec .P5).xPS - (diskSpec .P5).zPS) = (7 * m) ^ 1 * evalPS (7 * m) (dvd_mul_right 7 m) qXmZ) :
    let f2P0PS := Stage2.evalV 3 fA2 1 0 0
    let f3QPS := Stage2.evalV 3 fA3 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS
    let f3P0PS := Stage2.evalV 3 fA3 1 0 0
    let xmyzPS := (diskSpec .P5).xPS - (diskSpec .P5).yPS - (diskSpec .P5).zPS
    let pU2 := -(f3P0PS * q2Q * qG5 * xmyzPS)
    let qU2 := f3QPS * f2P0PS * qF4 * qXmZ * (diskSpec .P5).zPS
    let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA2 (t2P5_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : Fin 3 → ℤ_[7] := fun j => m0_3 j + m * evalPS (7 * m) (dvd_mul_right 7 m) (henselRootPSFromTilde 3 fA3 (t3P5_B3 j) (m0_3 j) (h0_3 j) (h1_3 j));
    (-trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P5 m)))) +
    log7 ((evalPS (7 * m) (dvd_mul_right 7 m) pU2 : ℚ_[7]) / (evalPS (7 * m) (dvd_mul_right 7 m) qU2 : ℚ_[7])) +
    h7LocQ7 (ptDiv0Q7 .P5 m) baseOffsetQ7 -
    h7LocQ7 (ptDiv0Q7 .P5 m) (WBasisQ7 0) +
    h7LocQ7 (ptDiv0Q7 .P5 m) (WBasisQ7 1) +
    h7LocQ7 (ptDiv0Q7 .P5 m) (WBasisQ7 2) -
    2 * h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 .P2) +
    2 * h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 .P4) +
    h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 .V0) +
    h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 .V1) +
    h7LocQ7 (ptDiv0Q7 .P5 m) (baseAltQ7 .V3) +
    (∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P5 m) ⟨tinyDiv [(t3P5_B3 j, mB3 j, 0)], degDiv_tinyDiv _⟩) -
    (∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P5 m) ⟨tinyDiv [(t2P5_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩) = 0 := by
  intro f2P0PS f3QPS f3P0PS xmyzPS pU2 qU2 mB2 mB3
  let ev := evalPS (7 * m) (dvd_mul_right 7 m)
  let p := diskParam .P5 m
  have h7m_ne : ((7 * m : ℤ_[7]) : ℚ_[7]) ≠ 0 := PadicInt.coe_ne_zero.mpr (mul_ne_zero (by norm_num) hm)
  have hne_u : ∀ (q : PowerSeries ℤ_[7]), PadicInt.toZMod (PowerSeries.constantCoeff q) ≠ 0 →
      (ev q : ℚ_[7]) ≠ 0 := fun q hq h0 =>
    hq (by rw [← toZMod_evalPS (dvd_mul_right 7 m) q, PadicInt.coe_eq_zero.mp h0, map_zero])
  have hf2P0_u : PadicInt.toZMod (PowerSeries.constantCoeff f2P0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f2P0PS).c0 ≠ 0; rw [hf2P0_5]; decide
  have hf3Q_u : PadicInt.toZMod (PowerSeries.constantCoeff f3QPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f3QPS).c0 ≠ 0; rw [hf3Q_5]; decide
  have hf3P0_u : PadicInt.toZMod (PowerSeries.constantCoeff f3P0PS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 f3P0PS).c0 ≠ 0; rw [hf3P0_5]; decide
  have hxmyz_u : PadicInt.toZMod (PowerSeries.constantCoeff xmyzPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 xmyzPS).c0 ≠ 0; rw [hxmyz_5]; decide
  have hz_u : PadicInt.toZMod (PowerSeries.constantCoeff (diskSpec .P5).zPS) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]; change mod5To7 (toModSer5 (diskSpec .P5).zPS).c0 ≠ 0; rw [hz_5]; decide
  have hf2Q_ne : (ev (Stage2.evalV 3 fA2 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) : ℚ_[7]) ≠ 0 := by
    rw [show ev (Stage2.evalV 3 fA2 _ _ _) = (7 * m) ^ 1 * ev q2Q from h2Q_ev, PadicInt.coe_mul, PadicInt.coe_pow]
    exact mul_ne_zero (pow_ne_zero 1 h7m_ne) (hne_u q2Q hq2Q_u)
  rcases hT2_all hf2Q_ne (hne_u f2P0PS hf2P0_u) with ⟨_, hd_T2, hv_T2⟩
  rcases hT3_all (hne_u f3QPS hf3Q_u) (hne_u f3P0PS hf3P0_u) with ⟨_, hd_T3, hv_T3⟩
  have hd_P1 := disjoint_ptDiv0Q7_baseAltQ7 .P5 .P1 (by decide) (by decide) m
  have hd_P2 := disjoint_ptDiv0Q7_baseAltQ7 .P5 .P2 (by decide) (by decide) m
  have hd_P4 := disjoint_ptDiv0Q7_baseAltQ7 .P5 .P4 (by decide) (by decide) m
  have hd_2P2 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P2
  have hd_2P4 := Disjoint.mono_right (support_zsmul_subset (2 : ℤ) _) hd_P4
  have hd_a := disjoint_support_sub hd_T3 hd_T2
  have hd_b := disjoint_support_sub hd_a hd_P1
  have hd_c := disjoint_support_add hd_b hd_2P2
  have h2' := h2; unfold qcH2 at h2'
  rw [Eclean2Q7_eq, h7LocQ7_sub_right hd_c hd_2P4, h7LocQ7_add_right hd_b hd_2P2,
    h7LocQ7_sub_right hd_a hd_P1, h7LocQ7_sub_right hd_T3 hd_T2,
    h7LocQ7_zsmul_right 2 hd_P2, h7LocQ7_zsmul_right 2 hd_P4, hv_T3, hv_T2] at h2'
  have hlog_comb :
      -log7 (((ev f3QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7])) +
      log7 (((ev (Stage2.evalV 3 fA2 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) : ℚ_[7]) /
        ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7])) +
      log7 (qcPsi2Q7 .P5 m) =
      log7 ((ev pU2 : ℚ_[7]) / (ev qU2 : ℚ_[7])) := by
    have hl1_ne : ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ≠ 0 := diskParam_L1_Q7_ne_occ .P5 m
    have hf2P0_ne := hne_u f2P0PS hf2P0_u; have hf3Q_ne := hne_u f3QPS hf3Q_u; have hf3P0_ne := hne_u f3P0PS hf3P0_u
    have hxmyz_ne := hne_u xmyzPS hxmyz_u; have hz_ne := hne_u (diskSpec .P5).zPS hz_u
    have hq2Q_ne := hne_u q2Q hq2Q_u; have hqG5_ne := hne_u qG5 hqG5_u; have hqF4_ne := hne_u qF4 hqF4_u; have hqXmZ_ne := hne_u qXmZ hqXmZ_u
    have hp2N : ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        -((ev (qcG5Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) : ℚ_[7]) * (ev xmyzPS : ℚ_[7])) := by
      have h : qcPsi2Num p.1 p.2.1 p.2.2 = -(ev (qcG5Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) * ev xmyzPS) := by
        simp only [ev, p, qcPsi2Num, qcG5Prim, xmyzPS, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_neg, PadicInt.coe_mul]
    have hp2D : ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) =
        (ev (qcF4Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) : ℚ_[7]) *
        (ev ((diskSpec .P5).xPS - (diskSpec .P5).zPS) : ℚ_[7]) * (ev (diskSpec .P5).zPS : ℚ_[7]) := by
      have h : qcPsi2Den p.1 p.2.1 p.2.2 =
          ev (qcF4Prim (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) *
          ev ((diskSpec .P5).xPS - (diskSpec .P5).zPS) * ev (diskSpec .P5).zPS := by
        simp only [ev, p, qcPsi2Den, qcF4Prim, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
      rw [h, PadicInt.coe_mul, PadicInt.coe_mul]
    have hA_ne : ((ev f3QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf3Q_ne (pow_ne_zero 3 hl1_ne)) hf3P0_ne
    have hB_ne : ((ev (Stage2.evalV 3 fA2 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) : ℚ_[7]) /
        ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f2P0PS : ℚ_[7]) ≠ 0 :=
      div_ne_zero (div_ne_zero hf2Q_ne (pow_ne_zero 3 hl1_ne)) hf2P0_ne
    have hD_ne : qcPsi2Q7 .P5 m ≠ 0 := by
      unfold qcPsi2Q7; dsimp only; change ((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) ≠ 0
      rw [hp2N, hp2D, show ev (qcG5Prim _ _ _) = (7 * m) ^ 1 * ev qG5 from hg5_ev,
        show ev (qcF4Prim _ _ _) = (7 * m) ^ 1 * ev qF4 from hf4_ev,
        show ev ((diskSpec .P5).xPS - (diskSpec .P5).zPS) = (7 * m) ^ 1 * ev qXmZ from hxmz_ev]
      simp only [PadicInt.coe_mul, PadicInt.coe_pow]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqG5_ne) hxmyz_ne))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqF4_ne) (mul_ne_zero (pow_ne_zero 1 h7m_ne) hqXmZ_ne)) hz_ne)
    rw [← log7_inv, ← log7_mul (inv_ne_zero hA_ne) hB_ne, ← log7_mul (mul_ne_zero (inv_ne_zero hA_ne) hB_ne) hD_ne]
    congr 1; unfold qcPsi2Q7; dsimp only
    change (((ev f3QPS : ℚ_[7]) / ((p.1 : ℚ_[7]) + p.2.1 + p.2.2) ^ 3) / (ev f3P0PS : ℚ_[7]))⁻¹ * _ *
      (((qcPsi2Num p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7]) / ((qcPsi2Den p.1 p.2.1 p.2.2 : ℤ_[7]) : ℚ_[7])) = _
    rw [hp2N, hp2D, show ev (Stage2.evalV 3 fA2 _ _ _) = (7 * m) ^ 1 * ev q2Q from h2Q_ev,
      show ev (qcG5Prim _ _ _) = (7 * m) ^ 1 * ev qG5 from hg5_ev,
      show ev (qcF4Prim _ _ _) = (7 * m) ^ 1 * ev qF4 from hf4_ev,
      show ev ((diskSpec .P5).xPS - (diskSpec .P5).zPS) = (7 * m) ^ 1 * ev qXmZ from hxmz_ev]
    simp only [pU2, qU2, map_neg, map_mul, PadicInt.coe_neg, PadicInt.coe_mul, PadicInt.coe_pow]
    exact (by
      intro v7m vl1 vq2Q vf2P0 vf3Q vf3P0 vxmyz vz vqG5 vqF4 vqXmZ
        (h1 : v7m ≠ 0) (h2 : vl1 ≠ 0) (h3 : vq2Q ≠ 0) (h4 : vf2P0 ≠ 0) (h5 : vf3Q ≠ 0) (h6 : vf3P0 ≠ 0)
        (h7 : vxmyz ≠ 0) (h8 : vz ≠ 0) (h9 : vqG5 ≠ 0) (h10 : vqF4 ≠ 0) (h11 : vqXmZ ≠ 0)
      field_simp :
      ∀ (v7m vl1 vq2Q vf2P0 vf3Q vf3P0 vxmyz vz vqG5 vqF4 vqXmZ : ℚ_[7]),
        v7m ≠ 0 → vl1 ≠ 0 → vq2Q ≠ 0 → vf2P0 ≠ 0 → vf3Q ≠ 0 → vf3P0 ≠ 0 → vxmyz ≠ 0 → vz ≠ 0 → vqG5 ≠ 0 → vqF4 ≠ 0 → vqXmZ ≠ 0 →
        ((vf3Q / vl1 ^ 3 / vf3P0)⁻¹) * ((v7m ^ 1 * vq2Q) / vl1 ^ 3 / vf2P0) *
        ((-(v7m ^ 1 * vqG5 * vxmyz)) / (v7m ^ 1 * vqF4 * (v7m ^ 1 * vqXmZ) * vz)) =
        (-(vf3P0 * vq2Q * vqG5 * vxmyz)) / (vf3Q * vf2P0 * vqF4 * vqXmZ * vz))
      _ _ _ _ _ _ _ _ _ _ _ h7m_ne hl1_ne hq2Q_ne hf2P0_ne hf3Q_ne hf3P0_ne hxmyz_ne hz_ne hqG5_ne hqF4_ne hqXmZ_ne
  dsimp only [ev, p, f2P0PS, f3QPS, f3P0PS, mB2, mB3] at hlog_comb h2' ⊢
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    rlineWDiv_one, rlineWDiv_two, rlineWDiv_three, add_zero, zero_add, Fin.sum_univ_three,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero, Int.cast_one, one_mul] at h2' ⊢
  rw [show baseAltQ7 (t3P5_B3 0) = baseAltQ7 .V0 from rfl, show baseAltQ7 (t3P5_B3 1) = baseAltQ7 .V1 from rfl,
    show baseAltQ7 (t3P5_B3 2) = baseAltQ7 .V3 from rfl, show baseAltQ7 (t2P5_B3 0) = baseAltQ7 .P1 from rfl,
    show baseAltQ7 (t2P5_B3 1) = baseAltQ7 .P2 from rfl, show baseAltQ7 (t2P5_B3 2) = baseAltQ7 .P3 from rfl] at h2'
  linear_combination h2' - hlog_comb

private lemma p5_g2_mod343
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P5_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P5_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P5_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P5_B3 j)))) ≠ 0)
    (hm4_2 : ∀ j, PadicInt.toZModPow 4 (m0_2 j) = (t2P5_m4 j : ZMod (7 ^ 4)))
    (hs5_2 : ∀ j, toModSer5 (henselRootPSFrom 3 fA2 (t2P5_B3 j) (m0_2 j) (h0_2 j) (h1_2 j)) = t2P5_s5 j)
    (hm4_3 : ∀ j, PadicInt.toZModPow 4 (m0_3 j) = (t3P5_m4 j : ZMod (7 ^ 4)))
    (hs5_3 : ∀ j, toModSer5 (henselRootPSFrom 3 fA3 (t3P5_B3 j) (m0_3 j) (h0_3 j) (h1_3 j)) = t3P5_s5 j)
    (pU2 qU2 : PowerSeries ℤ_[7])
    (hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0)
    (hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0)
    (hpU2_M3 : toModSerN 3 pU2 = p5_pU2_3) (hqU2_M3 : toModSerN 3 qU2 = p5_qU2_3) (mm : ℤ_[7]) :
    let mB2 : Fin 3 → ℤ_[7] := fun j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P5_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : Fin 3 → ℤ_[7] := fun j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P5_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
    mod5To343 (PadicInt.toZModPow 5 ((6 : ℤ_[7]) * (
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P5 mm))) +
      log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) +
      h7LocQ7 (ptDiv0Q7 .P5 mm) baseOffsetQ7 -
      h7LocQ7 (ptDiv0Q7 .P5 mm) (WBasisQ7 0) +
      h7LocQ7 (ptDiv0Q7 .P5 mm) (WBasisQ7 1) +
      h7LocQ7 (ptDiv0Q7 .P5 mm) (WBasisQ7 2) -
      2 * h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .P2) +
      2 * h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .P4) +
      h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .V0) +
      h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .V1) +
      h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .V3) +
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P5 mm) ⟨tinyDiv [(t3P5_B3 j, mB3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P5 mm) ⟨tinyDiv [(t2P5_B3 j, mB2 j, 0)], degDiv_tinyDiv _⟩))) =
    6 * p5H2_343 (mod5To343 (PadicInt.toZModPow 5 mm)) := by
  intro mB2 mB3
  have hm3 : ∀ j : Fin 3, mod5To343 (PadicInt.toZModPow 5 (mB3 j)) =
      henselM343 (t3P5_m4 j) (t3P5_s5 j) (mod5To343 (PadicInt.toZModPow 5 mm)) := fun j =>
    mod5To343_hensel_root 3 (t3P5_B3 j) fA3 (m0_3 j) (h0_3 j) (h1_3 j) (t3P5_m4 j) (t3P5_s5 j) (hm4_3 j) (hs5_3 j) mm
  have hm2 : ∀ j : Fin 3, mod5To343 (PadicInt.toZModPow 5 (mB2 j)) =
      henselM343 (t2P5_m4 j) (t2P5_s5 j) (mod5To343 (PadicInt.toZModPow 5 mm)) := fun j =>
    mod5To343_hensel_root 3 (t2P5_B3 j) fA2 (m0_2 j) (h0_2 j) (h1_2 j) (t2P5_m4 j) (t2P5_s5 j) (hm4_2 j) (hs5_2 j) mm
  simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, Fin.sum_univ_three,
    toZModPow5_trueGlobalQ2_disk, mod5To343_globalQ2Disk5,
    mod5To343_log7_unit_div_N3 hpU2_u hqU2_u hpU2_M3 hqU2_M3,
    toZModPow5_h7LocQ7_ptDiv0_baseOffset, mod5To343_h7TinyBaseOffset5,
    toZModPow5_h7LocQ7_ptDiv0_WBasis, mod5To343_h7TinyW5,
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P5 .P2 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P5 .P4 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P5 .V0 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P5 .V1 (by decide) (by decide),
    toZModPow5_h7LocQ7_ptDiv0_baseAlt .P5 .V3 (by decide) (by decide),
    mod5To343_h7TinyBaseAlt5]
  rw [mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P5 (t3P5_B3 0) (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P5 (t3P5_B3 1) (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P5 (t3P5_B3 2) (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P5 (t2P5_B3 0) (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P5 (t2P5_B3 1) (by decide) (by decide),
    mod5To343_h7LocQ7_ptDiv0_tinyDiv1 .P5 (t2P5_B3 2) (by decide) (by decide),
    hm3 0, hm3 1, hm3 2, hm2 0, hm2 1, hm2 2]
  rw [show t3P5_B3 0 = .V0 from rfl, show t3P5_B3 1 = .V1 from rfl, show t3P5_B3 2 = .V3 from rfl,
    show t2P5_B3 0 = .P1 from rfl, show t2P5_B3 1 = .P2 from rfl, show t2P5_B3 2 = .P3 from rfl]
  unfold p5H2_343 p5Base343 p5Tiny343 p5Off343 p5W343; ring

private lemma p5_S2_series
    (fA2 fA3 : Stage2.V 3 (PowerSeries ℤ_[7])) (m0_2 m0_3 : Fin 3 → ℤ_[7])
    (h0_2 : ∀ j, evalPS (7 * m0_2 j) (dvd_mul_right 7 (m0_2 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P5_B3 j)) = 0)
    (h1_2 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_2 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P5_B3 j)))) ≠ 0)
    (h0_3 : ∀ j, evalPS (7 * m0_3 j) (dvd_mul_right 7 (m0_3 j)) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P5_B3 j)) = 0)
    (h1_3 : ∀ j, PadicInt.toZMod (PowerSeries.coeff 1 (shiftPS (m0_3 j) (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA3) (t3P5_B3 j)))) ≠ 0)
    (pU2 qU2 : PowerSeries ℤ_[7])
    (hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0)
    (hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0) :
    let mB2 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P5_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
    let mB3 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P5_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
    let g2 : ℤ_[7] → ℤ_[7] := fun mm =>
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P5 mm))) +
      log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) +
      h7LocQ7 (ptDiv0Q7 .P5 mm) baseOffsetQ7 -
      h7LocQ7 (ptDiv0Q7 .P5 mm) (WBasisQ7 0) +
      h7LocQ7 (ptDiv0Q7 .P5 mm) (WBasisQ7 1) +
      h7LocQ7 (ptDiv0Q7 .P5 mm) (WBasisQ7 2) -
      2 * h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .P2) +
      2 * h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .P4) +
      h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .V0) +
      h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .V1) +
      h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .V3) +
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P5 mm) ⟨tinyDiv [(t3P5_B3 j, mB3 mm j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P5 mm) ⟨tinyDiv [(t2P5_B3 j, mB2 mm j, 0)], degDiv_tinyDiv _⟩
    let C2_0 : ℤ_[7] :=
      -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P5 0))) +
      log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])) +
      h7LocQ7 (baseDiv0Q7 .P5) baseOffsetQ7 -
      h7LocQ7 (baseDiv0Q7 .P5) (WBasisQ7 0) +
      h7LocQ7 (baseDiv0Q7 .P5) (WBasisQ7 1) +
      h7LocQ7 (baseDiv0Q7 .P5) (WBasisQ7 2) -
      2 * h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .P2) +
      2 * h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .P4) +
      h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .V0) +
      h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .V1) +
      h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 .V3) +
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P5) ⟨tinyDiv [(t3P5_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩ -
      ∑ j : Fin 3, h7LocQ7 (baseDiv0Q7 .P5) ⟨tinyDiv [(t2P5_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩
    Nonempty { S2 : QcSeries g2 // S2.c 0 = C2_0 } := by
  intro mB2 mB3 g2 C2_0
  let S_t3 : (j : Fin 3) → QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P5 mm) ⟨tinyDiv [(t3P5_B3 j, mB3 mm j, m0_3 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 ⟨tinyDiv [(.P5, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(t3P5_B3 j, m0_3 j, 0)], degDiv_tinyDiv _⟩) := fun j =>
    (qcSeries_ptDiv0_tinyDiv1_shifted .P5 (t3P5_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) (m0_3 j)
      (henselRootPSFrom 3 fA3 (t3P5_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tiny_tinyDiv1_const .P5 (t3P5_B3 j) (by fin_cases j <;> decide) (m0_3 j))
  let S_t2 : (j : Fin 3) → QcSeries (fun mm =>
      h7LocQ7 (ptDiv0Q7 .P5 mm) ⟨tinyDiv [(t2P5_B3 j, mB2 mm j, m0_2 j)], degDiv_tinyDiv _⟩ +
      h7LocQ7 ⟨tinyDiv [(.P5, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(t2P5_B3 j, m0_2 j, 0)], degDiv_tinyDiv _⟩) := fun j =>
    (qcSeries_ptDiv0_tinyDiv1_shifted .P5 (t2P5_B3 j) (by fin_cases j <;> decide) (by fin_cases j <;> decide) (m0_2 j)
      (henselRootPSFrom 3 fA2 (t2P5_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
      (constantCoeff_henselRootPSFrom ..)).add
      (qcSeries_tiny_tinyDiv1_const .P5 (t2P5_B3 j) (by fin_cases j <;> decide) (m0_2 j))
  let S2_var :=
    ((((((((((((qcSeries_trueGlobalQ2_sub_base .P5).neg.add
      ((QcSeries.ofLog7UnitDiv pU2 qU2 hpU2_u hqU2_u).sub (QcSeries.const (log7 ((evalPS 0 (dvd_zero 7) pU2 : ℚ_[7]) / (evalPS 0 (dvd_zero 7) qU2 : ℚ_[7])))))).add
      (qcSeries_tiny_baseOffset_zero .P5)).sub
      (qcSeries_tiny_WBasis 0 .P5)).add
      (qcSeries_tiny_WBasis 1 .P5)).add
      (qcSeries_tiny_WBasis 2 .P5)).sub
      ((qcSeries_tiny_baseAlt_zero .P5 .P2 (by decide)).zsmul 2)).add
      ((qcSeries_tiny_baseAlt_zero .P5 .P4 (by decide)).zsmul 2)).add
      (qcSeries_tiny_baseAlt_zero .P5 .V0 (by decide))).add
      (qcSeries_tiny_baseAlt_zero .P5 .V1 (by decide))).add
      (qcSeries_tiny_baseAlt_zero .P5 .V3 (by decide))).add
      (QcSeries.fin3Sum _ S_t3)).sub (QcSeries.fin3Sum _ S_t2)
  let S2 : QcSeries g2 := ((QcSeries.const C2_0).add S2_var).cast (by
    funext mm; dsimp only [g2, C2_0]
    have hsO := h7LocQ7_ptDiv0_split_base_tiny .P5 mm baseOffsetQ7 (disjoint_ptDiv0Q7_baseOffsetQ7 .P5 0)
      (disjoint_tinyDiv1_baseOffsetQ7 .P5 mm 0)
    have hsW : ∀ k : Fin 3, h7LocQ7 (ptDiv0Q7 .P5 mm) (WBasisQ7 k) =
        h7LocQ7 (baseDiv0Q7 .P5) (WBasisQ7 k) + h7LocQ7 ⟨tinyDiv [(.P5, mm, 0)], degDiv_tinyDiv _⟩ (WBasisQ7 k) := fun k =>
      h7LocQ7_ptDiv0_split_base_tiny .P5 mm (WBasisQ7 k) (disjoint_baseDiv0Q7_WBasisQ7 .P5 k) (disjoint_tinyDiv1_WBasisQ7 .P5 mm k)
    have hsB : ∀ (B : Disk11) (hB5 : B ≠ .P5) (hB0 : B ≠ .P0),
        h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 B) = h7LocQ7 (baseDiv0Q7 .P5) (baseAltQ7 B) +
        h7LocQ7 ⟨tinyDiv [(.P5, mm, 0)], degDiv_tinyDiv _⟩ (baseAltQ7 B) := fun B hB5 hB0 =>
      h7LocQ7_ptDiv0_split_base_tiny .P5 mm (baseAltQ7 B) (disjoint_ptDiv0Q7_baseAltQ7 .P5 B hB5.symm hB0 0)
        (disjoint_tinyDiv1_baseAltQ7 .P5 B hB5.symm mm 0)
    have hsT : ∀ (B : Disk11) (hB5 : B ≠ .P5) (hB0 : B ≠ .P0) (mB m0 : ℤ_[7]),
        h7LocQ7 (ptDiv0Q7 .P5 mm) ⟨tinyDiv [(B, mB, 0)], degDiv_tinyDiv _⟩ =
        h7LocQ7 (ptDiv0Q7 .P5 mm) ⟨tinyDiv [(B, mB, m0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 (baseDiv0Q7 .P5) ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ +
        h7LocQ7 ⟨tinyDiv [(.P5, mm, 0)], degDiv_tinyDiv _⟩ ⟨tinyDiv [(B, m0, 0)], degDiv_tinyDiv _⟩ := fun B hB5 hB0 mB m0 =>
      h7LocQ7_ptDiv0_tiny_split_m0 .P5 B hB5 hB0 mm mB m0
    simp only [hsO, hsW 0, hsW 1, hsW 2,
      hsB .P2 (by decide) (by decide), hsB .P4 (by decide) (by decide),
      hsB .V0 (by decide) (by decide), hsB .V1 (by decide) (by decide), hsB .V3 (by decide) (by decide),
      Fin.sum_univ_three,
      hsT (t3P5_B3 0) (by decide) (by decide) (mB3 mm 0) (m0_3 0),
      hsT (t3P5_B3 1) (by decide) (by decide) (mB3 mm 1) (m0_3 1),
      hsT (t3P5_B3 2) (by decide) (by decide) (mB3 mm 2) (m0_3 2),
      hsT (t2P5_B3 0) (by decide) (by decide) (mB2 mm 0) (m0_2 0),
      hsT (t2P5_B3 1) (by decide) (by decide) (mB2 mm 1) (m0_2 1),
      hsT (t2P5_B3 2) (by decide) (by decide) (mB2 mm 2) (m0_2 2)]
    ring)
  refine ⟨⟨S2, ?_⟩⟩
  change C2_0 + S2_var.c 0 = C2_0
  have hvar0 : S2_var.c 0 = 0 := by
    rw [QcSeries.c0_eq_eval_zero]
    have htz : (⟨tinyDiv [(.P5, (0 : ℤ_[7]), 0)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 :=
      Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
    have htzB : ∀ (B : Disk11) (x : ℤ_[7]),
        (⟨tinyDiv [(B, x, x)], degDiv_tinyDiv _⟩ : Stage2.Div0 ℚ_[7]) = 0 := fun B x =>
      Subtype.ext (by change tinyDiv _ = 0; simp [tinyDiv])
    simp only [htz, h7LocQ7_zero_left, sub_self, neg_zero, add_zero, zero_mul, mul_zero,
      Fin.sum_univ_three, htzB, h7LocQ7_zero_right, mB2, mB3]
  rw [hvar0, add_zero]

theorem disk_P5_elim (m : ℤ_[7]) (hm : m ≠ 0) (T2_div T3_div : Stage2.Div ℚ_[7])
    (hT2 : IsChowWDiv 3 T2_div (t2DenW (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2)
      (fun a b c => qcT2ChowW a b c (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2))
    (hT3 : IsChowWDiv 4 T3_div (qcT3DenW (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2)
      (fun a b c => qcT3ChowW a b c (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2))
    (hHess : qcHessPrim (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 ≠ 0)
    (h1 : qcH1 .P5 m T2_div hT2.deg = 0)
    (h2 : qcH2 .P5 m T2_div T3_div hT2.deg hT3.deg = 0) : False := by
  classical
  rcases t2P5_cert with ⟨vA2, hM2, m0_2, h0_2, h1_2, hfA2_5, hm4_2, hs5_2, hfA2_Q2, hfA20_rat, hT2_all⟩
  rcases t3P5_cert with ⟨vA3, hM3, m0_3, h0_3, h1_3, hfA3_5, hm4_3, hs5_3, _, hfA30_rat, hT3_all⟩
  let fA2 := chowMovingF 1 (t2PwPS .P5 1) vA2 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t2P5_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t2P5_b s)) hM2
  let fA3 := chowMovingF 0 (t3PwPS .P5 0) vA3 (Stage2.mapV 3 (Int.castRingHom ℤ_[7]) t3P5_e0)
    (fun s => Stage2.mapV 3 (Int.castRingHom ℤ_[7]) (t3P5_b s)) hM3
  rcases toModSer5_coords .P5 with ⟨hx5, hy5, hz5⟩
  have hm0_2 : ∀ j : Fin 3, m0_2 j = 0 := fun j => by
    apply eq_zero_of_evalPS_seven_mul_eq_zero _ (m0_2 j) _ _ (h0_2 j)
    · apply PadicInt.coe_eq_zero.mp
      change algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P5_B3 j))) = 0
      unfold evalV_PS; rw [Stage2.mapV_evalV]
      have hC : Stage2.mapV 3 PowerSeries.constantCoeff (Stage2.mapV 3 PowerSeries.C (Stage2.mapV 3 PowerSeries.constantCoeff fA2)) =
          Stage2.mapV 3 PowerSeries.constantCoeff fA2 := by funext e; simp [Stage2.mapV]
      rw [hC, Stage2.mapV_evalV, hfA20_rat]
      fin_cases j
      · dsimp only
        have hc : algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P1).xPS) = 0 ∧
            algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P1).yPS) = 1 ∧
            algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P1).zPS) = 0 :=
          ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P1).coeff0_coords.1]; simp [diskSpec],
           by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P1).coeff0_coords.2.1]; simp [diskSpec],
           by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P1).coeff0_coords.2.2]; simp [diskSpec]⟩
        rw [show t2P5_B3 ⟨0, by decide⟩ = .P1 from rfl, hc.1, hc.2.1, hc.2.2, ← map_zero (Rat.castHom ℚ_[7]), ← map_one (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
        simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t2P5_fA0Q 0 1 0 = 0)
      · dsimp only
        have hc : algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P2).xPS) = 1 ∧
            algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P2).yPS) = 1 ∧
            algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P2).zPS) = 0 :=
          ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P2).coeff0_coords.1]; simp [diskSpec],
           by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P2).coeff0_coords.2.1]; simp [diskSpec],
           by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P2).coeff0_coords.2.2]; simp [diskSpec]⟩
        rw [show t2P5_B3 ⟨1, by decide⟩ = .P2 from rfl, hc.1, hc.2.1, hc.2.2, ← map_zero (Rat.castHom ℚ_[7]), ← map_one (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
        simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t2P5_fA0Q 1 1 0 = 0)
      · dsimp only
        have hc : algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P3).xPS) = 1 ∧
            algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P3).yPS) = 0 ∧
            algebraMap ℤ_[7] ℚ_[7] (PowerSeries.constantCoeff (diskSpec .P3).zPS) = 1 :=
          ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P3).coeff0_coords.1]; simp [diskSpec],
           by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P3).coeff0_coords.2.1]; simp [diskSpec],
           by rw [← PowerSeries.coeff_zero_eq_constantCoeff, (diskSpec .P3).coeff0_coords.2.2]; simp [diskSpec]⟩
        rw [show t2P5_B3 ⟨2, by decide⟩ = .P3 from rfl, hc.1, hc.2.1, hc.2.2, ← map_zero (Rat.castHom ℚ_[7]), ← map_one (Rat.castHom ℚ_[7]), ← Stage2.mapV_evalV]
        simpa using congrArg (Rat.castHom ℚ_[7]) (by decide +kernel : Stage2.evalV 3 t2P5_fA0Q 1 0 1 = 0)
    · rw [← toZMod_comp_toZModPow 5 (by omega)]
      have h5 : toModSer5 (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P5_B3 j)) =
          Stage2.evalV 3 (Stage2.mapV 3 modSer5ConstHom t2P5_fA5) (diskX5 (t2P5_B3 j)) (diskY5 (t2P5_B3 j)) (diskZ5 (t2P5_B3 j)) := by
        unfold evalV_PS; rw [Stage2.mapV_evalV, (toModSer5_coords _).1, (toModSer5_coords _).2.1, (toModSer5_coords _).2.2]
        congr 1; funext e
        change toModSer5 (PowerSeries.C (PowerSeries.constantCoeff (fA2 e))) = modSer5ConstHom (t2P5_fA5 e)
        rw [← hfA2_5 e]; apply ModSer5.ext <;> simp [toModSer5, modSer5ConstHom, PowerSeries.coeff_zero_eq_constantCoeff, fA2]
      change mod5To7 (toModSer5 (evalV_PS 3 (Stage2.mapV 3 PowerSeries.constantCoeff fA2) (t2P5_B3 j))).c1 ≠ 0
      rw [h5]; fin_cases j <;> decide +kernel
  have hf2Q_Q2 : toTruncSerQ7Hom 2 (Stage2.evalV 3 fA2 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) = truncSerQToQ7 2 p5_f2Q_Q2 := by
    have hx := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.1
    have hy := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.2.1
    have hz := toTruncSerQ7_trunc (by decide : 2 ≤ 3) _ _ toTruncSerQ7_P5_3.2.2
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 (toTruncSerQ7Hom 2) fA2 = Stage2.mapV 3 (truncSerQToQ7 2) t2P5_fAQ from funext hfA2_Q2,
      hx, hy, hz, ← Stage2.mapV_evalV]; congr 1; apply truncSerQ_eq_of_coeff; decide +kernel
  have hf2Q_M5 : toModSerN 5 (Stage2.evalV 3 fA2 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) = p5_f2Q_M5 := by
    have h5 : toModSer5 (Stage2.evalV 3 fA2 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) =
        Stage2.evalV 3 t2P5_fA5 (diskX5 .P5) (diskY5 .P5) (diskZ5 .P5) := by
      rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P5_fA5 from funext hfA2_5, hx5, hy5, hz5]
    rw [toModSerN5_of_toModSer5 h5]; apply modSerN_eq_of_coeff; decide +kernel
  have hf2P0_5 : toModSer5 (Stage2.evalV 3 fA2 1 0 0) = p5_f2P0_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA2 = t2P5_fA5 from funext hfA2_5, map_one, map_zero]; decide +kernel
  have hf3Q_5 : toModSer5 (Stage2.evalV 3 fA3 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS) = p5_f3Q_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA3 = t3P5_fA5 from funext hfA3_5, hx5, hy5, hz5]; decide +kernel
  have hf3P0_5 : toModSer5 (Stage2.evalV 3 fA3 1 0 0) = p5_f3P0_5 := by
    rw [Stage2.mapV_evalV, show Stage2.mapV 3 toModSer5 fA3 = t3P5_fA5 from funext hfA3_5, map_one, map_zero]; decide +kernel
  have hxmyz_5 : toModSer5 ((diskSpec .P5).xPS - (diskSpec .P5).yPS - (diskSpec .P5).zPS) = p5_xmyz_5 := by simp only [map_sub, hx5, hy5, hz5]; decide +kernel
  have hz_5 : toModSer5 (diskSpec .P5).zPS = p5_z_5 := by rw [hz5]; decide +kernel
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p5_f2Q_Q2 hf2Q_Q2 (by decide) p5_f2Q_M5 hf2Q_M5 (by decide) with
    ⟨h2Q_lt, hq2Q_u, hq2Q_M4, hq2Q_c0, h2Q_ev⟩
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p5_g5_Q2 p5_g5_Q2_eq (by decide) p5_g5_M5 p5_g5_M5_eq (by decide) with
    ⟨hg5_lt, hqG5_u, hqG5_M4, hqG5_c0, hg5_ev⟩
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p5_f4_Q2 p5_f4_Q2_eq (by decide) p5_f4_M5 p5_f4_M5_eq (by decide) with
    ⟨hf4_lt, hqF4_u, hqF4_M4, hqF4_c0, hf4_ev⟩
  rcases certify_divXPowPS_N (k := 1) (M := 4) (by omega) (by omega) _ p5_xmz_Q2 p5_xmz_Q2_eq (by decide) p5_xmz_M5 p5_xmz_M5_eq (by decide) with
    ⟨hxmz_lt, hqXmZ_u, hqXmZ_M4, hqXmZ_c0, hxmz_ev⟩
  let q2Q := divXPowPS 1 _ h2Q_lt
  let qG5 := divXPowPS 1 _ hg5_lt
  let qF4 := divXPowPS 1 _ hf4_lt
  let qXmZ := divXPowPS 1 _ hxmz_lt
  let f2P0PS := Stage2.evalV 3 fA2 1 0 0
  let f3QPS := Stage2.evalV 3 fA3 (diskSpec .P5).xPS (diskSpec .P5).yPS (diskSpec .P5).zPS
  let f3P0PS := Stage2.evalV 3 fA3 1 0 0
  let xmyzPS := (diskSpec .P5).xPS - (diskSpec .P5).yPS - (diskSpec .P5).zPS
  let pU2 := -(f3P0PS * q2Q * qG5 * xmyzPS)
  let qU2 := f3QPS * f2P0PS * qF4 * qXmZ * (diskSpec .P5).zPS
  have hpU2_M3 : toModSerN 3 pU2 = p5_pU2_3 := by
    dsimp only [pU2, f3P0PS, q2Q, qG5, xmyzPS]
    simp only [map_neg, map_mul, toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hf3P0_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 4) hq2Q_M4, toModSerN_trunc_occ (by decide : 3 ≤ 4) hqG5_M4,
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hxmyz_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hqU2_M3 : toModSerN 3 qU2 = p5_qU2_3 := by
    dsimp only [qU2, f3QPS, f2P0PS, qF4, qXmZ]
    simp only [map_mul, toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hf3Q_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hf2P0_5),
      toModSerN_trunc_occ (by decide : 3 ≤ 4) hqF4_M4, toModSerN_trunc_occ (by decide : 3 ≤ 4) hqXmZ_M4,
      toModSerN_trunc_occ (by decide : 3 ≤ 5) (toModSerN5_of_toModSer5 hz_5)]
    apply modSerN_eq_of_coeff; decide +kernel
  have hpU2_u : PadicInt.toZMod (PowerSeries.constantCoeff pU2) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 pU2) = p5_pU2_3.coeff 0 := congrArg (fun s : ModSerN 3 => s.coeff 0) hpU2_M3
    rw [hc]; decide
  have hqU2_u : PadicInt.toZMod (PowerSeries.constantCoeff qU2) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← toZMod_comp_toZModPow 5 (by omega)]
    have hc : PadicInt.toZModPow 5 (PowerSeries.coeff 0 qU2) = p5_qU2_3.coeff 0 := congrArg (fun s : ModSerN 3 => s.coeff 0) hqU2_M3
    rw [hc]; decide
  let mB2 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_2 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA2 (t2P5_B3 j) (m0_2 j) (h0_2 j) (h1_2 j))
  let mB3 : ℤ_[7] → Fin 3 → ℤ_[7] := fun mm j => m0_3 j + mm * evalPS (7 * mm) (dvd_mul_right 7 mm) (henselRootPSFromTilde 3 fA3 (t3P5_B3 j) (m0_3 j) (h0_3 j) (h1_3 j))
  let g2 : ℤ_[7] → ℤ_[7] := fun mm =>
    -trueGlobalQ2 (aCoordsQ7 (Stage2.jEmb (diskParamPt .P5 mm))) +
    log7 ((evalPS (7 * mm) (dvd_mul_right 7 mm) pU2 : ℚ_[7]) / (evalPS (7 * mm) (dvd_mul_right 7 mm) qU2 : ℚ_[7])) +
    h7LocQ7 (ptDiv0Q7 .P5 mm) baseOffsetQ7 -
    h7LocQ7 (ptDiv0Q7 .P5 mm) (WBasisQ7 0) +
    h7LocQ7 (ptDiv0Q7 .P5 mm) (WBasisQ7 1) +
    h7LocQ7 (ptDiv0Q7 .P5 mm) (WBasisQ7 2) -
    2 * h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .P2) +
    2 * h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .P4) +
    h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .V0) +
    h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .V1) +
    h7LocQ7 (ptDiv0Q7 .P5 mm) (baseAltQ7 .V3) +
    ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P5 mm) ⟨tinyDiv [(t3P5_B3 j, mB3 mm j, 0)], degDiv_tinyDiv _⟩ -
    ∑ j : Fin 3, h7LocQ7 (ptDiv0Q7 .P5 mm) ⟨tinyDiv [(t2P5_B3 j, mB2 mm j, 0)], degDiv_tinyDiv _⟩
  let g : ℤ_[7] → ℤ_[7] := fun mm => 6 * g2 mm
  rcases p5_S2_series fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3 pU2 qU2 hpU2_u hqU2_u with ⟨⟨S2, hS2_0⟩⟩
  let S : QcSeries g := (S2.zsmul 6).cast (by funext mm; change (6 : ℤ) • g2 mm = (6 : ℤ_[7]) * g2 mm; simp [zsmul_eq_mul])
  have hc0 : S.c 0 = 0 := by
    have hS0 : S.c 0 = (6 : ℤ_[7]) * S2.c 0 := by change (6 : ℤ) • S2.c 0 = _; simp [zsmul_eq_mul]
    rw [hS0, hS2_0]
    exact p5_c0_zero fA2 fA3 m0_2 m0_3 h0_3 hm0_2 hfA20_rat hfA30_rat q2Q qG5 qF4 qXmZ hq2Q_c0 hqG5_c0 hqF4_c0 hqXmZ_c0
  have hmod343 : ∀ mm : ℤ_[7], mod5To343 (PadicInt.toZModPow 5 (g mm)) = 6 * p5H2_343 (mod5To343 (PadicInt.toZModPow 5 mm)) := fun mm =>
    p5_g2_mod343 fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3 hm4_2 hs5_2 hm4_3 hs5_3 pU2 qU2 hpU2_u hqU2_u hpU2_M3 hqU2_M3 mm
  have hg_m : g m = 0 := by
    have hg2_m : g2 m = 0 :=
      p5_H2_zero m hm T2_div T3_div hT2 hT3 h2 fA2 fA3 m0_2 m0_3 h0_2 h1_2 h0_3 h1_3
        hf2P0_5 hf3Q_5 hf3P0_5 hxmyz_5 hz_5 (hT2_all m hm T2_div hT2) (hT3_all m hm T3_div hT3)
        q2Q qG5 qF4 qXmZ hq2Q_u hqG5_u hqF4_u hqXmZ_u (h2Q_ev m) (hg5_ev m) (hf4_ev m) (hxmz_ev m)
    change 6 * g2 m = 0; rw [hg2_m, mul_zero]
  have hH2_343_m : 6 * p5H2_343 (mod5To343 (PadicInt.toZModPow 5 m)) = 0 := by
    rw [← hmod343 m, hg_m, map_zero, map_zero]
  have hDx : qfDx (diskParam .P5 m).1 (diskParam .P5 m).2.1 (diskParam .P5 m).2.2 ≠ 0 :=
    p5_dx_ne_of_H2 m hH2_343_m
  have hH1_343 := p5_H1_zero m hm T2_div hT2 hHess hDx h1
  have hgdiff : PadicInt.toZModPow 2 (g 1) - PadicInt.toZModPow 2 (g (-1)) = 7 * (2 * (1 : ZMod (7 ^ 2))) := by
    rw [← mod343To49_toZModPow3 (g 1), ← mod343To49_toZModPow3 (g (-1)),
      ← mod5To343_toZModPow5 (g 1), ← mod5To343_toZModPow5 (g (-1)), hmod343 1, hmod343 (-1),
      p5H2_343_eq_fast, p5H2_343_eq_fast]
    have h1 : mod5To343 (PadicInt.toZModPow 5 (1 : ℤ_[7])) = 1 := by rw [map_one, map_one]
    have hm1 : mod5To343 (PadicInt.toZModPow 5 (-1 : ℤ_[7])) = -1 := by rw [map_neg, map_one, map_neg, map_one]
    rw [h1, hm1]; exact p5_g1_mod49
  let f1 : ℤ_[7] → ℤ_[7] := fun mm => if mm = m then 0 else 1
  exact occupied_elim_direct_mod343 f1 g g S hc0 (fun _ _ h => h.2) p5H1_343 (fun y => 6 * p5H2_343 y)
    (fun mm _ h0 => by
      have heq : mm = m := by by_contra hne; simp [f1, hne] at h0
      subst heq; exact hH1_343)
    (fun mm _ h0 => by rw [← hmod343 mm, h0, map_zero, map_zero])
    p5_uniq_mod343 1 (by decide) hgdiff m hm ⟨by simp [f1], hg_m⟩

end BdmtvSplitCartan13.Stage4
