import Mathlib
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Defs
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.DBBound

/-!
  Neighbor claims, charge nonnegativity, `price_eq_tsum_chargeC`, `exists_cap_del`,
  `ds_bddBelow`, `sigma_lt_042`, cap bounds, and `bad_edge_pos`.
-/

namespace GeoHardJunction

open Filter Topology

/-! ### Neighbor claim bound and `chargeC_nonneg` -/

private lemma not_pure_double_after_short {g a b c h : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g < 1 / 2) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hsep1 : 1 ≤ g ^ 2 + (a + b) ^ 2)
    (hneg : (3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2 ≤ 0)
    (hskip : rr (a - c) ≤ g + h)
    (hh : h = 1 / 2) (hb : b = hVal) (hc : c = hVal) : False := by
  subst hh hb hc
  set v := 1 / 2 - g
  have hv0 : 0 < v := by dsimp [v]; linarith
  have hv1 : v ≤ 1 / 2 := by dsimp [v]; linarith
  have h1 : 1 - g ^ 2 = 4 * hVal ^ 2 + v * (1 - v) := by rw [hVal_sq]; dsimp [v]; ring
  have h2 : a ^ 2 ≤ hVal ^ 2 + (3 / 4) * v := by
    have : hVal ^ 2 = 3 / 16 := hVal_sq
    dsimp [v]; linarith
  have h3 : (a + hVal) ^ 2 ≥ 4 * hVal ^ 2 + v * (1 - v) := by linarith
  have h4 : 2 * hVal * (a - hVal) + (a - hVal) ^ 2 = a ^ 2 - hVal ^ 2 := by ring
  have h5 : 0 < a - hVal := by
    by_contra hle; push Not at hle
    have : (a + hVal) ^ 2 ≤ 4 * hVal ^ 2 := by nlinarith only [hle, ha0, hVal_pos]
    nlinarith only [this, h3, hv0, hv1]
  have hd_ub : a - hVal ≤ (3 / 4) * v / (2 * hVal) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hVal_pos)]
    nlinarith only [h2, h4, sq_nonneg (a - hVal)]
  have hd2_ub : (a - hVal) ^ 2 ≤ (3 / 4) * v ^ 2 := by
    have hs := pow_le_pow_left₀ h5.le hd_ub 2
    have hval : ((3 / 4) * v / (2 * hVal)) ^ 2 = (3 / 4) * v ^ 2 := by
      field_simp [hVal_pos.ne']; rw [hVal_sq]; ring
    linarith
  have hd_abs : |a - hVal| ≤ 1 := by
    have : a - hVal ≤ v := by
      nlinarith only [hd2_ub, h5, hv0]
    rw [abs_of_pos h5]; linarith
  have hsk_sq : 1 - (a - hVal) ^ 2 ≤ (g + 1 / 2) ^ 2 := by
    have := pow_le_pow_left₀ (rr_nonneg (a - hVal)) hskip 2
    rwa [rr_sq hd_abs] at this
  have hd2_lb : 2 * v - v ^ 2 ≤ (a - hVal) ^ 2 := by dsimp [v]; nlinarith only [hsk_sq]
  nlinarith only [hd2_lb, hd2_ub, hv0, hv1]

private lemma short_g2_neighbor_bound {g1 g2 a b c : ℝ}
    (hg10 : 0 ≤ g1) (hg11 : g1 < 1 / 2)
    (hg20 : 0 ≤ g2) (hg21 : g2 < 1 / 2)
    (ha0 : 3183 / 10000 ≤ a) (ha1 : a ≤ 6124 / 10000)
    (hb0 : 3183 / 10000 ≤ b) (hb1 : b ≤ 6124 / 10000)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 6124 / 10000)
    (hsep1 : 1 ≤ g1 ^ 2 + (a + b) ^ 2)
    (hneg : (3 : ℝ) / 8 * (g1 - 1) + (a ^ 2 + b ^ 2) / 2 ≤ 0)
    (hsep2 : 1 ≤ g2 ^ 2 + (b + c) ^ 2)
    (hskip : rr (a - c) ≤ g1 + g2) :
    2 * (share a b * (-(3 : ℝ) / 8 * (g1 - 1) - (a ^ 2 + b ^ 2) / 2)) <
      (3 : ℝ) / 8 * (g2 - 1) + (b ^ 2 + c ^ 2) / 2 + (23 / 40) * (g2 - 1 / 2) * (b - c) ∧
    share a b * (-(3 : ℝ) / 8 * (g1 - 1) - (a ^ 2 + b ^ 2) / 2) <
      (3 : ℝ) / 8 * (g2 - 1) + (b ^ 2 + c ^ 2) / 2 := by
  have hrr_g1 : rr g1 ≤ a + b := by
    rw [rr, ← Real.sqrt_sq (by linarith : 0 ≤ a + b)]; exact Real.sqrt_le_sqrt (by linarith)
  have hrr_g2 : rr g2 ≤ b + c := by
    rw [rr, ← Real.sqrt_sq (by linarith : 0 ≤ b + c)]; exact Real.sqrt_le_sqrt (by linarith)
  have hrr_sum : rr (g1 + g2) ≤ |a - c| := by
    have hac : |a - c| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hsq : 1 - (g1 + g2) ^ 2 ≤ (a - c) ^ 2 := by
      have := pow_le_pow_left₀ (rr_nonneg (a - c)) hskip 2
      rw [rr_sq hac] at this; linarith
    rw [rr, ← Real.sqrt_sq (abs_nonneg (a - c)), sq_abs]; exact Real.sqrt_le_sqrt hsq
  have hrr_half : (866 : ℝ) / 1000 ≤ rr (1 / 2) := by
    have h := rr_sq (show |(1 / 2 : ℝ)| ≤ 1 by norm_num)
    nlinarith only [rr_nonneg (1 / 2), h]
  have hrr_g1_lb : (866 : ℝ) / 1000 ≤ rr g1 := by
    have h1 := rr_sq (by rw [abs_of_nonneg hg10]; linarith)
    nlinarith only [rr_nonneg g1, h1, hg10, hg11]
  have hrr_g2_lb : (866 : ℝ) / 1000 ≤ rr g2 := by
    have h1 := rr_sq (by rw [abs_of_nonneg hg20]; linarith)
    nlinarith only [rr_nonneg g2, h1, hg20, hg21]
  have hsum_rr : rr (1 / 2) + rr (g1 + g2) ≤ 1226 / 1000 := by
    rcases le_or_gt c a with hca | hac
    · rw [abs_of_nonneg (by linarith only [hca] : 0 ≤ a - c)] at hrr_sum
      have h1 : rr (1 / 2) ≤ rr g2 := Real.sqrt_le_sqrt (by nlinarith only [hg20, hg21])
      linarith only [hrr_sum, h1, hrr_g2, ha1, hb1]
    · rw [abs_of_neg (by linarith only [hac] : a - c < 0)] at hrr_sum
      have h1 : rr (1 / 2) ≤ rr g1 := Real.sqrt_le_sqrt (by nlinarith only [hg10, hg11])
      linarith only [hrr_sum, h1, hrr_g1, hb1, hc1]
  have hrr_sum_ub : rr (g1 + g2) ≤ 360 / 1000 := by linarith only [hsum_rr, hrr_half]
  have hrr_sum_sq : rr (g1 + g2) ^ 2 = 1 - (g1 + g2) ^ 2 :=
    rr_sq (by rw [abs_of_nonneg (by linarith only [hg10, hg20])]; linarith only [hg11, hg21])
  have hgs_lb : 932 / 1000 ≤ g1 + g2 := by
    nlinarith only [rr_nonneg (g1 + g2), hrr_sum_ub, hrr_sum_sq, hg10, hg20]
  have hg1_lb : 432 / 1000 < g1 := by linarith only [hgs_lb, hg21]
  have hg2_lb : 432 / 1000 < g2 := by linarith only [hgs_lb, hg11]
  set u := 1 / 2 - g1
  set v := 1 / 2 - g2
  have hu0 : 0 < u := by dsimp [u]; linarith only [hg11]
  have hv0 : 0 < v := by dsimp [v]; linarith only [hg21]
  have huv_hi : u + v ≤ 68 / 1000 := by dsimp [u, v]; linarith only [hgs_lb]
  have hrr_s_ge : 193 / 100 * (u + v) ≤ rr (g1 + g2) ^ 2 := by
    have hs_eq : 1 - (g1 + g2) ^ 2 = (u + v) * (2 - (u + v)) := by dsimp [u, v]; ring
    rw [hrr_sum_sq, hs_eq]; nlinarith only [hu0, hv0, huv_hi]
  have hca_lt : a < c := by
    by_contra hle; push Not at hle
    rw [abs_of_nonneg (by linarith only [hle] : 0 ≤ a - c)] at hrr_sum
    have hab_ge : rr g2 + rr (g1 + g2) ≤ a + b := by linarith only [hrr_g2, hrr_sum]
    have hab_ub : (a + b) ^ 2 ≤ (3 / 2) * (1 - g1) := by nlinarith only [hneg, sq_nonneg (a - b)]
    have hab_lb : rr g2 ^ 2 + rr (g1 + g2) ^ 2 + 2 * rr g2 * rr (g1 + g2) ≤ (a + b) ^ 2 := by
      have h0 : 0 ≤ rr g2 + rr (g1 + g2) := add_nonneg (rr_nonneg _) (rr_nonneg _)
      nlinarith only [hab_ge, h0]
    have hrg2_sq : rr g2 ^ 2 = 1 - g2 ^ 2 := rr_sq (by rw [abs_of_nonneg hg20]; linarith only [hg21])
    have hprod_nn : 0 ≤ 2 * rr g2 * rr (g1 + g2) :=
      mul_nonneg (mul_nonneg (by norm_num) (rr_nonneg _)) (rr_nonneg _)
    have hg2_rel : 1 - g2 ^ 2 = 3 / 4 + v * (1 - v) := by dsimp [v]; ring
    have hg1_rel : (3 / 2) * (1 - g1) = 3 / 4 + (3 / 2) * u := by dsimp [u]; ring
    nlinarith only [hab_ub, hab_lb, hrg2_sq, hrr_s_ge, hprod_nn, hg2_rel, hg1_rel, hu0, hv0, huv_hi]
  rw [abs_of_neg (by linarith only [hca_lt] : a - c < 0)] at hrr_sum
  have hbc_ge : rr g1 + rr (g1 + g2) ≤ b + c := by linarith only [hrr_g1, hrr_sum]
  have hrg1_sq : rr g1 ^ 2 = 1 - g1 ^ 2 := rr_sq (by rw [abs_of_nonneg hg10]; linarith only [hg11])
  have hbc_sq : (1 - g1 ^ 2) + rr (g1 + g2) ^ 2 + 2 * rr g1 * rr (g1 + g2) ≤ (b + c) ^ 2 := by
    have h0 : 0 ≤ rr g1 + rr (g1 + g2) := add_nonneg (rr_nonneg _) (rr_nonneg _)
    nlinarith only [hbc_ge, h0, hrg1_sq]
  have h4R2 : (b + c) ^ 2 - (1 - g2 ^ 2) - v * (1 / 2 + v) ≤
      4 * ((3 : ℝ) / 8 * (g2 - 1) + (b ^ 2 + c ^ 2) / 2) := by
    dsimp [v]; nlinarith only [sq_nonneg (b - c)]
  have hg21_sq : 932 / 1000 * u - v ≤ g2 ^ 2 - g1 ^ 2 := by
    have hf : g2 ^ 2 - g1 ^ 2 = (u - v) * (g1 + g2) := by dsimp [u, v]; ring
    rw [hf, sub_mul]
    have h1 : 932 / 1000 * u ≤ u * (g1 + g2) := by linarith only [mul_le_mul_of_nonneg_left hgs_lb hu0.le]
    have h2 : v * (g1 + g2) ≤ v := by
      have := mul_le_mul_of_nonneg_left (show g1 + g2 ≤ 1 by linarith only [hg11, hg21]) hv0.le
      linarith only [this]
    linarith only [h1, h2]
  have hsh_le1 : share a b ≤ 1 := by unfold share; linarith only [ha0, hb1]
  have hsh_nn : 0 ≤ share a b := by unfold share; linarith only [ha1, hb0]
  have hD_nn : 0 ≤ -(3 : ℝ) / 8 * (g1 - 1) - (a ^ 2 + b ^ 2) / 2 := by linarith only [hneg]
  have h8nu : 8 * (share a b * (-(3 : ℝ) / 8 * (g1 - 1) - (a ^ 2 + b ^ 2) / 2)) ≤
      2 * u * (1 / 2 + u) := by
    have hD_ub : 4 * (-(3 : ℝ) / 8 * (g1 - 1) - (a ^ 2 + b ^ 2) / 2) ≤ u * (1 / 2 + u) := by
      dsimp [u]; nlinarith only [hsep1, sq_nonneg (a - b)]
    nlinarith only [hsh_le1, hsh_nn, hD_nn, hD_ub]
  have hrr_5v : 5 * v ≤ rr (g1 + g2) := by
    nlinarith only [rr_nonneg (g1 + g2), hrr_s_ge, hu0, hv0, huv_hi]
  have h4R2_lb : 932 / 1000 * u - v + 193 / 100 * (u + v) + 866 / 100 * v - v * (1 / 2 + v) ≤
      4 * ((3 : ℝ) / 8 * (g2 - 1) + (b ^ 2 + c ^ 2) / 2) := by
    have hpr : 866 / 100 * v ≤ 2 * rr g1 * rr (g1 + g2) := by
      nlinarith only [hrr_g1_lb, hrr_5v, hv0]
    linarith only [hbc_sq, h4R2, hg21_sq, hrr_s_ge, hpr]
  have hkap_lb : -(142 / 100) * v ≤ (23 / 10) * (g2 - 1 / 2) * (b - c) := by
    have hg2v : g2 - 1 / 2 = -v := by dsimp [v]; ring
    rw [hg2v]; nlinarith only [hb1, hc0, hv0]
  have hu_hi : u ≤ 68 / 1000 := by linarith only [hv0, huv_hi]
  have hv_hi : v ≤ 68 / 1000 := by linarith only [hu0, huv_hi]
  have hu_sq : u ^ 2 ≤ 68 / 1000 * u := by nlinarith only [hu0, hu_hi]
  have hv_sq : v ^ 2 ≤ 68 / 1000 * v := by nlinarith only [hv0, hv_hi]
  constructor
  · linarith only [h8nu, h4R2_lb, hkap_lb, hu_sq, hv_sq, hu0, hv0]
  · linarith only [h8nu, h4R2_lb, hu_sq, hv_sq, hu0, hv0, hsh_nn, hD_nn]

lemma neighbor_claim_lt {x u : ℤ → ℝ} (hh : Hard x u)
    (hcap : ∀ k, |u k| ≤ Real.sqrt (3 / 8)) (i : ℤ) (hdef : edgeR x u i ≤ 0) (hshort : gap x i < 1 / 2) :
    0 < edgeR x u (i + 1) ∧
    (edgeR x u (i + 2) ≤ 0 ∧ gap x (i + 2) < 1 / 2 →
      2 * nuR x u i < edgeR x u (i + 1) + (23 / 40) * (gap x (i + 1) - 1 / 2) * (|u (i + 1)| - |u (i + 2)|)) ∧
    (¬(edgeR x u (i + 2) ≤ 0 ∧ gap x (i + 2) < 1 / 2) →
      nuR x u i < edgeR x u (i + 1)) := by
  have hp1 := edgeR_nonpos_short_props (hh.1 i) hshort (hcap i) (hcap (i + 1)) (hard_adj hh i) hdef
  have ha0 := hp1.2.1; have ha1 := u_abs_le_6124 (hcap i)
  have hb0 := hp1.2.2.1; have hb1 := u_abs_le_6124 (hcap (i + 1))
  have hc1 := u_abs_le_6124 (hcap (i + 2))
  have ha1' := u_abs_le_613 (hcap i)
  have hb1' := u_abs_le_613 (hcap (i + 1))
  have hc1' := u_abs_le_613 (hcap (i + 2))
  have hdef_eq : deficit x u i = -(3 : ℝ) / 8 * (gap x i - 1) - (|u i| ^ 2 + |u (i + 1)| ^ 2) / 2 := by
    have hr : -edgeR x u i ≥ 0 := by linarith
    unfold deficit; rw [max_eq_left hr]; unfold edgeR; rw [sq_abs, sq_abs]; ring
  have hsep1 : 1 ≤ gap x i ^ 2 + (|u i| + |u (i + 1)|) ^ 2 := by
    have hprod := hp1.1
    have heq : (|u i| + |u (i + 1)|) ^ 2 = (u i + u (i + 1)) ^ 2 := by
      rcases lt_or_gt_of_ne (show u i ≠ 0 by intro h; rw [h, zero_mul] at hprod; exact lt_irrefl 0 hprod) with hnu | hpu
      · rw [abs_of_neg hnu, abs_of_neg (by nlinarith only [hnu, hprod] : u (i + 1) < 0)]; ring
      · rw [abs_of_pos hpu, abs_of_pos (by nlinarith only [hpu, hprod] : 0 < u (i + 1))]
    linarith [hard_adj hh i]
  have hR_abs : edgeR x u (i + 1) = (3 : ℝ) / 8 * (gap x (i + 1) - 1) + (|u (i + 1)| ^ 2 + |u (i + 2)| ^ 2) / 2 := by
    unfold edgeR; rw [sq_abs, sq_abs, show i + 1 + 1 = i + 2 by omega]
  have hneg_abs : (3 : ℝ) / 8 * (gap x i - 1) + (|u i| ^ 2 + |u (i + 1)| ^ 2) / 2 ≤ 0 := by
    unfold edgeR at hdef; rwa [sq_abs, sq_abs]
  have hnu_eq : nuR x u i =
      share |u i| |u (i + 1)| * (-(3 : ℝ) / 8 * (gap x i - 1) - (|u i| ^ 2 + |u (i + 1)| ^ 2) / 2) := by
    unfold nuR; rw [hdef_eq]
  have hnu_nn : 0 ≤ nuR x u i := by
    rw [hnu_eq]; exact mul_nonneg hp1.2.2.2.2.1 (by linarith)
  by_cases hopp : u (i + 1) * u (i + 2) ≤ 0
  · have hsp : 1 ≤ gap x (i + 1) ^ 2 + (|u (i + 1)| - |u (i + 2)|) ^ 2 := by
      have ha1' := hard_adj hh (i + 1)
      rw [show i + 1 + 1 = i + 2 by omega] at ha1'
      have heq : (|u (i + 1)| - |u (i + 2)|) ^ 2 = (u (i + 1) + u (i + 2)) ^ 2 := by
        rcases le_or_gt (u (i + 1)) 0 with hn | hp
        · have h2 : 0 ≤ u (i + 2) ∨ u (i + 1) = 0 := by
            rcases eq_or_lt_of_le hn with hz | hlt
            · right; exact hz
            · left; nlinarith only [hlt, hopp]
          rcases h2 with h2 | h2
          · rw [abs_of_nonpos hn, abs_of_nonneg h2]; ring
          · rw [h2] at hb0; simp at hb0; linarith
        · rw [abs_of_pos hp, abs_of_nonpos (by nlinarith only [hp, hopp] : u (i + 2) ≤ 0)]; ring
      linarith
    have hR29 : 29 / 100 * (|u (i + 1)| ^ 2 + |u (i + 2)| ^ 2) ≤ edgeR x u (i + 1) := by
      rw [hR_abs]; exact edgeR_opp_sign_ge_29 (hh.1 (i + 1)) (abs_nonneg _) (abs_nonneg _) hb1' hc1' hsp
    have hnu28 : nuR x u i ≤ 28 / 100 * |u (i + 1)| ^ 2 := by
      rw [hnu_eq]; exact share_deficit_le_28 (hh.1 i) hshort ha0 ha1 hb0 hb1 hsep1 hneg_abs
    have hlt1 : nuR x u i < edgeR x u (i + 1) := by
      nlinarith only [hR29, hnu28, hb0, sq_nonneg |u (i + 2)|]
    refine ⟨lt_of_le_of_lt hnu_nn hlt1, ?_, fun _ => hlt1⟩
    rintro ⟨hd2, hs2⟩
    have hcap3 : |u (i + 2 + 1)| ≤ Real.sqrt (3 / 8) := hcap (i + 2 + 1)
    have hp2 := edgeR_nonpos_short_props (hh.1 (i + 2)) hs2 (hcap (i + 2)) hcap3 (hard_adj hh (i + 2)) hd2
    have hbc_le : |(|u (i + 1)| - |u (i + 2)|)| ≤ 2941 / 10000 := by
      rw [abs_le]; constructor <;> linarith [hp2.2.1]
    have hg_lb : 955 / 1000 ≤ gap x (i + 1) := by
      have : (|u (i + 1)| - |u (i + 2)|) ^ 2 ≤ (2941 / 10000 : ℝ) ^ 2 := by
        nlinarith only [hbc_le, sq_abs (|u (i + 1)| - |u (i + 2)|), abs_nonneg (|u (i + 1)| - |u (i + 2)|)]
      nlinarith only [hh.1 (i + 1), hsp, this]
    have hslope : 0 ≤ (3 : ℝ) / 8 + (23 / 40) * (|u (i + 1)| - |u (i + 2)|) := by
      rw [abs_le] at hbc_le; linarith
    have hlow : (3 : ℝ) / 8 * (955 / 1000 - 1) + (|u (i + 1)| ^ 2 + |u (i + 2)| ^ 2) / 2 +
        (23 / 40) * (955 / 1000 - 1 / 2) * (|u (i + 1)| - |u (i + 2)|) ≤
        edgeR x u (i + 1) + (23 / 40) * (gap x (i + 1) - 1 / 2) * (|u (i + 1)| - |u (i + 2)|) := by
      rw [hR_abs]
      have := mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hg_lb)
      linarith
    have hfin : (56 / 100 : ℝ) * |u (i + 1)| ^ 2 <
        (3 : ℝ) / 8 * (955 / 1000 - 1) + (|u (i + 1)| ^ 2 + |u (i + 2)| ^ 2) / 2 +
        (23 / 40) * (955 / 1000 - 1 / 2) * (|u (i + 1)| - |u (i + 2)|) := by
      set bb := |u (i + 1)|
      set cc := |u (i + 2)|
      have hcc0 : 3183 / 10000 ≤ cc := hp2.2.1
      have hbb_sq : bb ^ 2 ≤ (6124 / 10000 : ℝ) ^ 2 := by nlinarith only [hb0, hb1]
      have hcc_q : (cc - 261625 / 1000000) ^ 2 ≥ (3183 / 10000 - 261625 / 1000000) ^ 2 := by
        nlinarith only [hcc0]
      have hbb_q : 0 ≤ (6124 / 10000 - bb) * (bb - 3183 / 10000) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [hcc_q, hbb_q, hb0, hb1, hcc0, hc1]
    linarith
  · push Not at hopp
    have hsame12 : 0 < u i * u (i + 2) := by
      have h1 := hp1.1
      have hne : u (i + 1) ^ 2 > 0 := by nlinarith only [hb0, sq_abs (u (i + 1))]
      nlinarith only [h1, hopp, hne]
    have hsep2 : 1 ≤ gap x (i + 1) ^ 2 + (|u (i + 1)| + |u (i + 2)|) ^ 2 := by
      have ha1' := hard_adj hh (i + 1)
      rw [show i + 1 + 1 = i + 2 by omega] at ha1'
      have heq : (|u (i + 1)| + |u (i + 2)|) ^ 2 = (u (i + 1) + u (i + 2)) ^ 2 := by
        rcases lt_or_gt_of_ne (show u (i + 1) ≠ 0 by intro h; rw [h, zero_mul] at hopp; exact lt_irrefl 0 hopp) with hn | hp
        · rw [abs_of_neg hn, abs_of_neg (by nlinarith only [hn, hopp] : u (i + 2) < 0)]; ring
        · rw [abs_of_pos hp, abs_of_pos (by nlinarith only [hp, hopp] : 0 < u (i + 2))]
      linarith
    have hskip : rr (|u i| - |u (i + 2)|) ≤ gap x i + gap x (i + 1) := by
      have h1 := hh.2.2 i (i + 2) (by omega)
      have heq_x : (x i - x (i + 2)) ^ 2 = (gap x i + gap x (i + 1)) ^ 2 := by
        unfold gap; rw [show i + 1 + 1 = i + 2 by omega]; ring
      have heq_u : ((-1 : ℝ) ^ i * u i - (-1 : ℝ) ^ (i + 2) * u (i + 2)) ^ 2 =
          (|u i| - |u (i + 2)|) ^ 2 := by
        have hp2 : (-1 : ℝ) ^ (i + 2) = (-1 : ℝ) ^ i := by
          rw [zpow_add₀ (by norm_num)]; norm_num
        rw [hp2]
        have hs : ((-1 : ℝ) ^ i) ^ 2 = 1 := zpow_neg_one_sq i
        have hsq1 : ((-1 : ℝ) ^ i * u i - (-1 : ℝ) ^ i * u (i + 2)) ^ 2 = (u i - u (i + 2)) ^ 2 := by
          calc ((-1 : ℝ) ^ i * u i - (-1 : ℝ) ^ i * u (i + 2)) ^ 2
              = ((-1 : ℝ) ^ i) ^ 2 * (u i - u (i + 2)) ^ 2 := by ring
            _ = (u i - u (i + 2)) ^ 2 := by rw [hs, one_mul]
        rw [hsq1]
        rcases lt_or_gt_of_ne (show u i ≠ 0 by intro h; rw [h, zero_mul] at hsame12; exact lt_irrefl 0 hsame12) with hn | hp
        · rw [abs_of_neg hn, abs_of_neg (by nlinarith only [hn, hsame12] : u (i + 2) < 0)]; ring
        · rw [abs_of_pos hp, abs_of_pos (by nlinarith only [hp, hsame12] : 0 < u (i + 2))]
      rw [heq_x, heq_u] at h1
      rw [rr, ← Real.sqrt_sq (add_nonneg (hh.1 i) (hh.1 (i + 1)))]
      exact Real.sqrt_le_sqrt (by linarith)
    by_cases hh_short : gap x (i + 1) < 1 / 2
    · have hb_res := short_g2_neighbor_bound (hh.1 i) hshort (hh.1 (i + 1)) hh_short
        ha0 ha1 hb0 hb1 (abs_nonneg _) hc1 hsep1 hneg_abs hsep2 hskip
      rw [hnu_eq, hR_abs]
      exact ⟨lt_of_le_of_lt (by rw [← hnu_eq]; exact hnu_nn) hb_res.2, fun _ => hb_res.1, fun _ => hb_res.2⟩
    · push Not at hh_short
      have hsep2_rr : rr (gap x (i + 1)) ≤ |u (i + 1)| + |u (i + 2)| := by
        rw [rr, ← Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact Real.sqrt_le_sqrt (by linarith)
      have hR_pos : 0 < edgeR x u (i + 1) := by
        have hge := edgeR_nonneg_of_gap_ge_half hh_short (fun _ => hsep2)
        have hge' : 0 ≤ (3 : ℝ) / 8 * (gap x (i + 1) - 1) + (|u (i + 1)| ^ 2 + |u (i + 2)| ^ 2) / 2 := hge
        rw [hR_abs]
        refine lt_of_le_of_ne hge' (Ne.symm fun h0 => ?_)
        rcases edgeR_eq_zero_of_gap_ge_half hh_short hsep2 h0 with ⟨_, hbu, _⟩ | ⟨hgh, hbu, hcu, _⟩
        · linarith
        · exact not_pure_double_after_short (hh.1 i) hshort (abs_nonneg _) (abs_nonneg _)
            hsep1 hneg_abs hskip hgh (by simpa only [abs_abs] using hbu) (by simpa only [abs_abs] using hcu)
      refine ⟨hR_pos, ?_, ?_⟩
      · rintro ⟨hd2, hs2⟩
        have hcap3 : |u (i + 2 + 1)| ≤ Real.sqrt (3 / 8) := by
          simpa [show i + 2 + 1 = i + 3 by omega] using hcap (i + 3)
        have hp2 := edgeR_nonpos_short_props (hh.1 (i + 2)) hs2 (hcap (i + 2)) hcap3 (hard_adj hh (i + 2)) hd2
        have hc0 : 31 / 100 ≤ |u (i + 2)| := by linarith [hp2.2.1]
        rw [hnu_eq, hR_abs]
        rcases eq_or_lt_of_le hdef with h0 | hlt
        · have h0' : -(3 : ℝ) / 8 * (gap x i - 1) - (|u i| ^ 2 + |u (i + 1)| ^ 2) / 2 = 0 := by
            unfold edgeR at h0; rw [← sq_abs (u i), ← sq_abs (u (i + 1))] at h0; linarith
          rw [h0', mul_zero, mul_zero]
          refine db2_two_sided_zero (by linarith) hb1' hc0 hc1' hh_short hsep2_rr fun ⟨hgh, hbu, hcu⟩ => ?_
          exact not_pure_double_after_short (hh.1 i) hshort (abs_nonneg _) (abs_nonneg _)
            hsep1 hneg_abs hskip hgh hbu hcu
        · have hlt' : (3 : ℝ) / 8 * (gap x i - 1) + (|u i| ^ 2 + |u (i + 1)| ^ 2) / 2 < 0 := by
            unfold edgeR at hlt; rwa [sq_abs, sq_abs]
          exact db2_two_sided (hh.1 i) hshort ha0 ha1 hb0 hb1 hc0 hc1 hsep1 hlt' hh_short hsep2_rr hskip
      · intro hnot2
        rcases eq_or_lt_of_le hdef with h0 | hlt
        · have h0' : -(3 : ℝ) / 8 * (gap x i - 1) - (|u i| ^ 2 + |u (i + 1)| ^ 2) / 2 = 0 := by
            unfold edgeR at h0; rw [← sq_abs (u i), ← sq_abs (u (i + 1))] at h0; linarith
          rw [hnu_eq, h0', mul_zero]; exact hR_pos
        · have hlt' : (3 : ℝ) / 8 * (gap x i - 1) + (|u i| ^ 2 + |u (i + 1)| ^ 2) / 2 < 0 := by
            unfold edgeR at hlt; rwa [sq_abs, sq_abs]
          by_cases hc31 : |u (i + 2)| ≤ 31 / 100
          · rw [hnu_eq, hR_abs]
            exact db2_one_sided (hh.1 i) hshort ha0 ha1 hb0 hb1 (abs_nonneg _) hc31 hsep1 hlt' hh_short hsep2_rr hskip
          · push Not at hc31
            rw [hnu_eq, hR_abs]
            have h2 := db2_two_sided (hh.1 i) hshort ha0 ha1 hb0 hb1 hc31.le hc1 hsep1 hlt' hh_short hsep2_rr hskip
            by_cases hbc : |u (i + 1)| ≤ |u (i + 2)|
            · have hnu_nn' : 0 ≤ share |u i| |u (i + 1)| *
                  (-(3 : ℝ) / 8 * (gap x i - 1) - (|u i| ^ 2 + |u (i + 1)| ^ 2) / 2) := by
                rwa [← hnu_eq]
              nlinarith only [h2, hnu_nn', hh_short, hbc]
            · push Not at hbc
              have hswap := db2_two_sided_zero hc31.le hc1' (by linarith : 31 / 100 ≤ |u (i + 1)|) hb1'
                hh_short (by linarith only [hsep2_rr]) (fun ⟨hgh, hcu, hbu⟩ => by linarith)
              linarith

lemma neighbor_claim_rt {x u : ℤ → ℝ} (hh : Hard x u)
    (hcap : ∀ k, |u k| ≤ Real.sqrt (3 / 8)) (i : ℤ) (hdef : edgeR x u i ≤ 0) (hshort : gap x i < 1 / 2) :
    0 < edgeR x u (i - 1) ∧
    (edgeR x u (i - 2) ≤ 0 ∧ gap x (i - 2) < 1 / 2 →
      2 * nuL x u i < edgeR x u (i - 1) + (23 / 40) * (gap x (i - 1) - 1 / 2) * (|u i| - |u (i - 1)|)) ∧
    (¬(edgeR x u (i - 2) ≤ 0 ∧ gap x (i - 2) < 1 / 2) →
      nuL x u i < edgeR x u (i - 1)) := by
  let x' : ℤ → ℝ := fun j => -x (i + 1 - j)
  let u' : ℤ → ℝ := fun j => u (i + 1 - j)
  have hh' : Hard x' u' := hard_rev hh (i + 1)
  have hcap' : ∀ k, |u' k| ≤ Real.sqrt (3 / 8) := fun k => hcap (i + 1 - k)
  have hg' : ∀ j, gap x' j = gap x (i - j) := by
    intro j; dsimp only [gap, x']
    have h1 : i + 1 - (j + 1) = i - j := by omega
    have h2 : i + 1 - j = i - j + 1 := by omega
    rw [h1, h2]; ring
  have hR' : ∀ j, edgeR x' u' j = edgeR x u (i - j) := by
    intro j; have h := edgeR_rev x u (i + 1) j
    have he : i + 1 - j - 1 = i - j := by omega
    rwa [he] at h
  have hnu' : nuR x' u' 0 = nuL x u i := by
    dsimp only [nuR, nuL, deficit, u']
    rw [hR' 0]
    simp only [sub_zero, zero_add, show i + 1 - 1 = i by omega]
  have hres := neighbor_claim_lt hh' hcap' 0 (by rwa [hR' 0, sub_zero]) (by rwa [hg' 0, sub_zero])
  have he1 : (0 : ℤ) + 1 = 1 := rfl
  have he2 : (0 : ℤ) + 2 = 2 := rfl
  rw [he1, he2, hR' 1, hR' 2, hg' 1, hg' 2, hnu'] at hres
  have hu1 : u' 1 = u i := by dsimp [u']; congr 1; omega
  have hu2 : u' 2 = u (i - 1) := by dsimp [u']; congr 1; omega
  rw [hu1, hu2] at hres
  exact hres

lemma chargeC_nonneg {x u : ℤ → ℝ} (hh : Hard x u) (hcap : ∀ k, |u k| ≤ Real.sqrt (3 / 8)) (i : ℤ) :
    0 ≤ chargeC x u i := by
  have hnu_zero : ∀ j, ¬(edgeR x u j ≤ 0 ∧ gap x j < 1 / 2) → nuR x u j = 0 ∧ nuL x u j = 0 := by
    intro j hnot
    have hge : 0 ≤ edgeR x u j := by
      by_contra hlt; push Not at hlt
      have hg : gap x j < 1 / 2 := by
        by_contra hge; push Not at hge
        have := edgeR_nonneg_of_gap_ge_half hge (fun _ => hard_adj hh j)
        unfold edgeR at hlt; linarith
      exact hnot ⟨hlt.le, hg⟩
    have hd : deficit x u j = 0 := by unfold deficit; rw [max_eq_right (by linarith)]
    exact ⟨by unfold nuR; rw [hd, mul_zero], by unfold nuL; rw [hd, mul_zero]⟩
  by_cases hR : edgeR x u i ≤ 0
  · have hnoL : ¬(edgeR x u (i - 1) ≤ 0 ∧ gap x (i - 1) < 1 / 2) := by
      rintro ⟨hd, hs⟩
      have := (neighbor_claim_lt hh hcap (i - 1) hd hs).1
      rw [show i - 1 + 1 = i by omega] at this; linarith
    have hnoR : ¬(edgeR x u (i + 1) ≤ 0 ∧ gap x (i + 1) < 1 / 2) := by
      rintro ⟨hd, hs⟩
      have := (neighbor_claim_rt hh hcap (i + 1) hd hs).1
      rw [show i + 1 - 1 = i by omega] at this; linarith
    have hL0 := (hnu_zero (i - 1) hnoL).1
    have hR0 := (hnu_zero (i + 1) hnoR).2
    have hsum0 : edgeR x u i + deficit x u i = 0 := by
      unfold deficit; rw [max_eq_left (by linarith)]; ring
    unfold chargeC; linarith
  · push Not at hR
    have hd0 : deficit x u i = 0 := by unfold deficit; rw [max_eq_right (by linarith)]
    unfold chargeC; rw [hd0, add_zero]
    by_cases hL : edgeR x u (i - 1) ≤ 0 ∧ gap x (i - 1) < 1 / 2
    · by_cases hRt : edgeR x u (i + 1) ≤ 0 ∧ gap x (i + 1) < 1 / 2
      · have h1 := (neighbor_claim_lt hh hcap (i - 1) hL.1 hL.2).2.1
          (by simpa [show i - 1 + 2 = i + 1 by omega] using hRt)
        have h2 := (neighbor_claim_rt hh hcap (i + 1) hRt.1 hRt.2).2.1
          (by simpa [show i + 1 - 2 = i - 1 by omega] using hL)
        rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at h1
        rw [show i + 1 - 1 = i by omega] at h2
        linarith
      · have h1 := (neighbor_claim_lt hh hcap (i - 1) hL.1 hL.2).2.2
          (by simpa [show i - 1 + 2 = i + 1 by omega] using hRt)
        rw [show i - 1 + 1 = i by omega] at h1
        rw [(hnu_zero (i + 1) hRt).2]; linarith
    · by_cases hRt : edgeR x u (i + 1) ≤ 0 ∧ gap x (i + 1) < 1 / 2
      · have h2 := (neighbor_claim_rt hh hcap (i + 1) hRt.1 hRt.2).2.2
          (by simpa [show i + 1 - 2 = i - 1 by omega] using hL)
        rw [show i + 1 - 1 = i by omega] at h2
        rw [(hnu_zero (i - 1) hL).1]; linarith
      · rw [(hnu_zero (i - 1) hL).1, (hnu_zero (i + 1) hRt).2]; linarith

lemma chargeC_pos_of_pos_edge {x u : ℤ → ℝ} (hh : Hard x u) (hcap : ∀ k, |u k| ≤ Real.sqrt (3 / 8))
    {i : ℤ} (hR : 0 < edgeR x u i) : 0 < chargeC x u i := by
  have hnu_zero : ∀ j, ¬(edgeR x u j ≤ 0 ∧ gap x j < 1 / 2) → nuR x u j = 0 ∧ nuL x u j = 0 := by
    intro j hnot
    have hge : 0 ≤ edgeR x u j := by
      by_contra hlt; push Not at hlt
      have hg : gap x j < 1 / 2 := by
        by_contra hge; push Not at hge
        have := edgeR_nonneg_of_gap_ge_half hge (fun _ => hard_adj hh j)
        unfold edgeR at hlt; linarith
      exact hnot ⟨hlt.le, hg⟩
    have hd : deficit x u j = 0 := by unfold deficit; rw [max_eq_right (by linarith)]
    exact ⟨by unfold nuR; rw [hd, mul_zero], by unfold nuL; rw [hd, mul_zero]⟩
  have hd0 : deficit x u i = 0 := by unfold deficit; rw [max_eq_right (by linarith)]
  unfold chargeC; rw [hd0, add_zero]
  by_cases hL : edgeR x u (i - 1) ≤ 0 ∧ gap x (i - 1) < 1 / 2
  · by_cases hRt : edgeR x u (i + 1) ≤ 0 ∧ gap x (i + 1) < 1 / 2
    · have h1 := (neighbor_claim_lt hh hcap (i - 1) hL.1 hL.2).2.1
        (by simpa [show i - 1 + 2 = i + 1 by omega] using hRt)
      have h2 := (neighbor_claim_rt hh hcap (i + 1) hRt.1 hRt.2).2.1
        (by simpa [show i + 1 - 2 = i - 1 by omega] using hL)
      rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at h1
      rw [show i + 1 - 1 = i by omega] at h2
      linarith
    · have h1 := (neighbor_claim_lt hh hcap (i - 1) hL.1 hL.2).2.2
        (by simpa [show i - 1 + 2 = i + 1 by omega] using hRt)
      rw [show i - 1 + 1 = i by omega] at h1
      rw [(hnu_zero (i + 1) hRt).2]; linarith
  · by_cases hRt : edgeR x u (i + 1) ≤ 0 ∧ gap x (i + 1) < 1 / 2
    · have h2 := (neighbor_claim_rt hh hcap (i + 1) hRt.1 hRt.2).2.2
        (by simpa [show i + 1 - 2 = i - 1 by omega] using hL)
      rw [show i + 1 - 1 = i by omega] at h2
      rw [(hnu_zero (i - 1) hL).1]; linarith
    · rw [(hnu_zero (i - 1) hL).1, (hnu_zero (i + 1) hRt).2]; linarith

lemma chargeC_zero_imp_pure {x u : ℤ → ℝ} (hh : Hard x u) (hcap : ∀ k, |u k| ≤ Real.sqrt (3 / 8))
    {i : ℤ} (h0 : chargeC x u i = 0) (h1 : chargeC x u (i + 1) = 0) :
    (gap x i = 1 ∧ u i = 0 ∧ u (i + 1) = 0) ∨
      (gap x i = 1 / 2 ∧ |u i| = hVal ∧ |u (i + 1)| = hVal ∧ 0 < u i * u (i + 1)) := by
  have hle : edgeR x u i ≤ 0 := by
    by_contra hgt; push Not at hgt
    exact absurd h0 (chargeC_pos_of_pos_edge hh hcap hgt).ne'
  have hg : 1 / 2 ≤ gap x i := by
    by_contra hlt; push Not at hlt
    have hp := (neighbor_claim_lt hh hcap i hle hlt).1
    exact absurd h1 (chargeC_pos_of_pos_edge hh hcap hp).ne'
  have heq : edgeR x u i = 0 :=
    le_antisymm hle (edgeR_nonneg_of_gap_ge_half hg (fun _ => hard_adj hh i))
  exact edgeR_eq_zero_of_gap_ge_half hg (hard_adj hh i) heq

/-! ### Deletion of `|u k| > √(3/8)`, `price_nonneg_of_tail`, `sigma < 42/1000`, `cap` bounds -/

lemma chargeJ_tendsto_zero {x u : ℤ → ℝ} (hh : Hard x u) (hcap : ∀ k, |u k| ≤ Real.sqrt (3 / 8))
    {a b c d : ℝ} (ht : Tail x u a b c d)
    (hL : (a = 1 ∧ b = 0) ∨ (a = 1 / 2 ∧ |b| = hVal))
    (hR : (c = 1 ∧ d = 0) ∨ (c = 1 / 2 ∧ |d| = hVal)) :
    Tendsto (fun n : ℕ => chargeJ x u (-(n : ℤ) - 1)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => chargeJ x u (n : ℤ)) atTop (nhds 0) := by
  have hdef_bnd : ∀ i : ℤ, |chargeJ x u i| ≤ deficit x u i + deficit x u (i + 1) := by
    intro i
    have hsh : ∀ j, 0 ≤ nuR x u j ∧ nuR x u j ≤ deficit x u j ∧
        0 ≤ nuL x u j ∧ nuL x u j ≤ deficit x u j := by
      intro j
      have hd0 : 0 ≤ deficit x u j := le_max_right _ _
      by_cases hneg : edgeR x u j ≤ 0
      · by_cases hgt : 1 / 2 ≤ gap x j
        · have he0 := edgeR_nonneg_of_gap_ge_half hgt (fun _ => hard_adj hh j)
          have hdj : deficit x u j = 0 := by unfold deficit edgeR at *; rw [max_eq_right (by linarith)]
          rw [hdj]; simp [nuR, nuL, hdj]
        · push Not at hgt
          have hp := edgeR_nonpos_short_props (hh.1 j) hgt (hcap j) (hcap (j + 1)) (hard_adj hh j) hneg
          have hsum := nu_add_eq_deficit x u j
          have hsr : 0 ≤ nuR x u j := mul_nonneg hp.2.2.2.2.1 hd0
          have hsl : 0 ≤ nuL x u j := by
            have : nuL x u j = share |u (j + 1)| |u j| * deficit x u j := rfl
            rw [this]
            have hdif := abs_le.mp hp.2.2.2.1
            exact mul_nonneg (by unfold share; linarith) hd0
          exact ⟨hsr, by linarith, hsl, by linarith⟩
      · push Not at hneg
        have hdj : deficit x u j = 0 := by unfold deficit; rw [max_eq_right (by linarith)]
        rw [hdj]; simp [nuR, nuL, hdj]
    have h1 := hsh i; have h2 := hsh (i + 1)
    unfold chargeJ; rw [abs_le]; constructor <;> linarith
  have hdef_R_zero : ∀ f : ℕ → ℤ, ∀ p q : ℝ,
      ((p = 1 ∧ q = 0) ∨ (p = 1 / 2 ∧ |q| = hVal)) →
      Tendsto (fun n => gap x (f n)) atTop (nhds p) →
      Tendsto (fun n => u (f n)) atTop (nhds q) →
      Tendsto (fun n => u (f n + 1)) atTop (nhds q) →
      Tendsto (fun n => deficit x u (f n)) atTop (nhds 0) := by
    intro f p q hpq hg hu1 hu2
    have hR0 : (3 : ℝ) / 8 * (p - 1) + (q ^ 2 + q ^ 2) / 2 = 0 := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, hq⟩
      · norm_num
      · have hq2 : q ^ 2 = 3 / 16 := by rw [← sq_abs, hq, hVal_sq]
        rw [hq2]; norm_num
    have hlim : Tendsto (fun n => edgeR x u (f n)) atTop (nhds 0) := by
      rw [← hR0]; unfold edgeR
      exact (((hg.sub_const 1).const_mul (3 / 8)).add (((hu1.pow 2).add (hu2.pow 2)).div_const 2))
    have h1 := (hlim.neg).max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa [deficit] using h1
  obtain ⟨hgL, huL⟩ := tail_left_tendsto ht
  obtain ⟨hgR, huR⟩ := tail_right_tendsto ht
  have hdL : Tendsto (fun n : ℕ => deficit x u (-(n : ℤ) - 1)) atTop (nhds 0) :=
    hdef_R_zero (fun n => -(n : ℤ) - 1) a b hL hgL huL
      (by
        have hf : Tendsto (fun n : ℕ => n - 1) atTop atTop := by
          rw [tendsto_atTop]; intro m; exact Filter.eventually_atTop.mpr ⟨m + 1, fun n hn => by omega⟩
        refine (huL.comp hf).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        dsimp only [Function.comp_def]; congr 1; omega)
  have hdL1 : Tendsto (fun n : ℕ => deficit x u (-(n : ℤ) - 1 + 1)) atTop (nhds 0) := by
    have hf : Tendsto (fun n : ℕ => n - 1) atTop atTop := by
      rw [tendsto_atTop]; intro m; exact Filter.eventually_atTop.mpr ⟨m + 1, fun n hn => by omega⟩
    refine (hdL.comp hf).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_def]; congr 1; omega
  have hdR : Tendsto (fun n : ℕ => deficit x u (n : ℤ)) atTop (nhds 0) :=
    hdef_R_zero (fun n => (n : ℤ)) c d hR hgR huR
      (by
        have := huR.comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n => ?_
        dsimp only [Function.comp_def]; push_cast; rfl)
  have hdR1 : Tendsto (fun n : ℕ => deficit x u ((n : ℤ) + 1)) atTop (nhds 0) := by
    refine (hdR.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    dsimp only [Function.comp_def]; push_cast; rfl
  constructor
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by simpa [Real.norm_eq_abs] using hdef_bnd (-(n : ℤ) - 1)) (by simpa using hdL.add hdL1))
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by simpa [Real.norm_eq_abs] using hdef_bnd (n : ℤ)) (by simpa using hdR.add hdR1))

lemma price_eq_tsum_chargeC {x u : ℤ → ℝ} {e a b c d : ℝ}
    (hp : Price x u e) (hcap : ∀ k, |u k| ≤ Real.sqrt (3 / 8))
    (ht : Tail x u a b c d)
    (hL : (a = 1 ∧ b = 0) ∨ (a = 1 / 2 ∧ |b| = hVal))
    (hR : (c = 1 ∧ d = 0) ∨ (c = 1 / 2 ∧ |d| = hVal)) :
    Tendsto (fun p : ℕ × ℕ => ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) (p.2 : ℤ), chargeC x u i)
      atTop (nhds e) ∧ 0 ≤ e := by
  obtain ⟨hjL, hjR⟩ := chargeJ_tendsto_zero hp.1 hcap ht hL hR
  have hfst : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
    rw [tendsto_atTop]; intro m; exact Filter.eventually_atTop.mpr ⟨(m, 0), fun p hp => hp.1⟩
  have hsnd : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
    rw [tendsto_atTop]; intro m; exact Filter.eventually_atTop.mpr ⟨(0, m), fun p hp => hp.2⟩
  have hJ1 : Tendsto (fun p : ℕ × ℕ => chargeJ x u ((p.2 : ℤ) - 1)) atTop (nhds 0) := by
    have hf : Tendsto (fun p : ℕ × ℕ => p.2 - 1) atTop atTop := by
      rw [tendsto_atTop]; intro m; exact Filter.eventually_atTop.mpr ⟨(0, m + 1), fun p hp => by have := hp.2; omega⟩
    refine (hjR.comp hf).congr' ?_
    filter_upwards [eventually_ge_atTop (0, 1)] with p hp
    dsimp only [Function.comp_def]; congr 1; have := hp.2; omega
  have hJ0 : Tendsto (fun p : ℕ × ℕ => chargeJ x u (-(p.1 : ℤ) - 1)) atTop (nhds 0) :=
    hjL.comp hfst
  have htend : Tendsto (fun p : ℕ × ℕ => ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) (p.2 : ℤ), chargeC x u i)
      atTop (nhds e) := by
    have hlim := (hp.2.add hJ1).sub hJ0
    simp only [add_zero, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0, 0)] with p _
    exact (sum_chargeC_eq x u (by omega : -(p.1 : ℤ) ≤ (p.2 : ℤ))).symm
  have hnn : 0 ≤ e := ge_of_tendsto htend (Filter.Eventually.of_forall fun p =>
    Finset.sum_nonneg fun i _ => chargeC_nonneg hp.1 hcap i)
  exact ⟨htend, hnn⟩

lemma exists_cap_del {x u : ℤ → ℝ} {e a b c d : ℝ}
    (hp : Price x u e) (ht : Tail x u a b c d)
    (hb : |b| < Real.sqrt (3 / 8)) (hd : |d| < Real.sqrt (3 / 8)) :
    ∃ x' u' e' d', Price x' u' e' ∧ Tail x' u' a b c d' ∧ |d'| = |d| ∧
      (∀ k, |u' k| ≤ Real.sqrt (3 / 8)) ∧ e' ≤ e ∧
      (∀ k, Real.sqrt (3 / 8) < |u k| → e' ≤ e - (u k ^ 2 - 3 / 8)) := by
  have hfin : ∀ (x u : ℤ → ℝ) (a b c d : ℝ), Tail x u a b c d →
      |b| < Real.sqrt (3 / 8) → |d| < Real.sqrt (3 / 8) →
      ∃ N : ℕ, ∀ k : ℤ, Real.sqrt (3 / 8) < |u k| → k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ) := by
    intro x u a b c d ht hb hd
    obtain ⟨_, huL⟩ := tail_left_tendsto ht
    obtain ⟨_, huR⟩ := tail_right_tendsto ht
    have hε : 0 < min (Real.sqrt (3 / 8) - |b|) (Real.sqrt (3 / 8) - |d|) := by
      exact lt_min (by linarith) (by linarith)
    rw [Metric.tendsto_atTop] at huL huR
    obtain ⟨N1, hN1⟩ := huL _ hε
    obtain ⟨N2, hN2⟩ := huR _ hε
    refine ⟨max N1 N2 + 1, fun k hk => ?_⟩
    rw [Finset.mem_Ico]
    by_contra hnot
    by_cases hkn : k < 0
    · have hm : ((-k - 1).toNat) ≥ N1 := by omega
      have hh1 := hN1 (-k - 1).toNat hm
      rw [show -(((-k - 1).toNat : ℤ)) - 1 = k by omega, Real.dist_eq] at hh1
      have htri : |u k| - |b| ≤ |u k - b| := abs_sub_abs_le_abs_sub _ _
      linarith [min_le_left (Real.sqrt (3 / 8) - |b|) (Real.sqrt (3 / 8) - |d|)]
    · have hm : k.toNat ≥ N2 := by omega
      have hh1 := hN2 k.toNat hm
      rw [show (k.toNat : ℤ) = k by omega, Real.dist_eq] at hh1
      have htri : |u k| - |d| ≤ |u k - d| := abs_sub_abs_le_abs_sub _ _
      linarith [min_le_right (Real.sqrt (3 / 8) - |b|) (Real.sqrt (3 / 8) - |d|)]
  have haux : ∀ n : ℕ, ∀ (x u : ℤ → ℝ) (e d : ℝ),
      Price x u e → Tail x u a b c d → |d| < Real.sqrt (3 / 8) →
      ∀ S : Finset ℤ, S.card ≤ n → (∀ k, Real.sqrt (3 / 8) < |u k| → k ∈ S) →
      ∃ x' u' e' d', Price x' u' e' ∧ Tail x' u' a b c d' ∧ |d'| = |d| ∧
        (∀ k, |u' k| ≤ Real.sqrt (3 / 8)) ∧ e' ≤ e ∧
        (∀ k, Real.sqrt (3 / 8) < |u k| → e' ≤ e - (u k ^ 2 - 3 / 8)) := by
    intro n
    induction n with
    | zero =>
      intro x u e d hp ht hd S hcard hS
      have hcap : ∀ k, |u k| ≤ Real.sqrt (3 / 8) := by
        intro k; by_contra hgt; push Not at hgt
        have := Finset.card_pos.mpr ⟨k, hS k hgt⟩; omega
      exact ⟨x, u, e, d, hp, ht, rfl, hcap, le_rfl, fun k hk => absurd hk (not_lt.mpr (hcap k))⟩
    | succ n ih =>
      intro x u e d hp ht hd S hcard hS
      by_cases hex : ∃ k, Real.sqrt (3 / 8) < |u k|
      · obtain ⟨k0, hk0⟩ := hex
        have hk0S : k0 ∈ S := hS k0 hk0
        have hp' := price_del hp k0
        have ht' := tail_del ht k0
        let S' : Finset ℤ := (S.erase k0).image (fun j => if j < k0 then j else j - 1)
        have hS'_card : S'.card ≤ n := by
          have h1 : S'.card ≤ (S.erase k0).card := Finset.card_image_le
          have h2 : (S.erase k0).card = S.card - 1 := Finset.card_erase_of_mem hk0S
          have h3 : 0 < S.card := Finset.card_pos.mpr ⟨k0, hk0S⟩
          omega
        have hS'_cov : ∀ j, Real.sqrt (3 / 8) < |delU u k0 j| → j ∈ S' := by
          intro j hj
          unfold delU at hj
          by_cases hjk : j < k0
          · simp only [hjk, ↓reduceIte] at hj
            exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨by omega, hS j hj⟩, by simp [hjk]⟩
          · simp only [hjk, ↓reduceIte, abs_neg] at hj
            exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_erase.mpr ⟨by omega, hS (j + 1) hj⟩,
              by simp [show ¬(j + 1 < k0) by omega]⟩
        obtain ⟨x', u', e', d', hp1, ht1, hd1, hcap1, he1, hdel1⟩ :=
          ih (delX x k0) (delU u k0) (e - (u k0 ^ 2 - 3 / 8)) (-d) hp' ht' (by simpa using hd) S' hS'_card hS'_cov
        have hu0_pos : 0 < u k0 ^ 2 - 3 / 8 := by
          have := pow_lt_pow_left₀ hk0 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rw [sq_abs, Real.sq_sqrt (by norm_num)] at this; linarith
        refine ⟨x', u', e', d', hp1, ht1, by rwa [abs_neg] at hd1, hcap1, by linarith, ?_⟩
        intro k hk
        by_cases heq : k = k0
        · subst heq; exact he1
        · let k' : ℤ := if k < k0 then k else k - 1
          have huk' : |delU u k0 k'| = |u k| := by
            dsimp only [delU, k']
            by_cases hlt : k < k0
            · simp [hlt]
            · have hlt2 : ¬(k - 1 < k0) := by omega
              simp [hlt, hlt2, show k - 1 + 1 = k by omega]
          have hgt' : Real.sqrt (3 / 8) < |delU u k0 k'| := by rwa [huk']
          have hsub := hdel1 k' hgt'
          have hsq' : delU u k0 k' ^ 2 = u k ^ 2 := by rw [← sq_abs, huk', sq_abs]
          rw [hsq'] at hsub; linarith
      · push Not at hex
        exact ⟨x, u, e, d, hp, ht, rfl, hex, le_rfl, fun k hk => absurd hk (not_lt.mpr (hex k))⟩
  obtain ⟨N, hN⟩ := hfin x u a b c d ht hb hd
  exact haux (Finset.Ico (-(N : ℤ)) (N : ℤ)).card x u e d hp ht hd _ le_rfl hN

lemma price_nonneg_of_tail {x u : ℤ → ℝ} {e a b c d : ℝ}
    (hp : Price x u e) (ht : Tail x u a b c d)
    (hL : (a = 1 ∧ b = 0) ∨ (a = 1 / 2 ∧ |b| = hVal))
    (hR : (c = 1 ∧ d = 0) ∨ (c = 1 / 2 ∧ |d| = hVal)) : 0 ≤ e := by
  have hhlt : hVal < Real.sqrt (3 / 8) := by
    have : hVal ^ 2 < Real.sqrt (3 / 8) ^ 2 := by rw [hVal_sq, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hVal_pos, Real.sqrt_nonneg (3 / 8), this]
  have hb : |b| < Real.sqrt (3 / 8) := by
    rcases hL with ⟨_, rfl⟩ | ⟨_, h⟩
    · simp only [abs_zero]; exact Real.sqrt_pos.mpr (by norm_num)
    · rwa [h]
  have hd : |d| < Real.sqrt (3 / 8) := by
    rcases hR with ⟨_, rfl⟩ | ⟨_, h⟩
    · simp only [abs_zero]; exact Real.sqrt_pos.mpr (by norm_num)
    · rwa [h]
  obtain ⟨x', u', e', d', hp', ht', hd', hcap', he', _⟩ := exists_cap_del hp ht hb hd
  have hR' : (c = 1 ∧ d' = 0) ∨ (c = 1 / 2 ∧ |d'| = hVal) := by
    rcases hR with ⟨hc, rfl⟩ | ⟨hc, h⟩
    · left; exact ⟨hc, by simpa using hd'⟩
    · right; exact ⟨hc, by rwa [hd']⟩
  exact le_trans (price_eq_tsum_chargeC hp' hcap' ht' hL hR').2 he'

lemma ds_bddBelow : BddBelow ds :=
  ⟨0, fun _ ⟨_, _, hp, ht⟩ =>
    price_nonneg_of_tail hp ht (Or.inr ⟨rfl, abs_of_pos hVal_pos⟩) (Or.inl ⟨rfl, rfl⟩)⟩

lemma sigma_lt_042 : sigma < 42 / 1000 := by
  let g : ℤ → ℝ := fun i =>
    if i < 0 then 1 / 2
    else if i = 0 then rr (hVal + 18 / 100)
    else if i = 1 then rr (18 / 100)
    else 1
  let u : ℤ → ℝ := fun i =>
    if i ≤ 0 then hVal
    else if i = 1 then 18 / 100
    else 0
  let x : ℤ → ℝ := fun i =>
    if i ≤ 0 then (i : ℝ) / 2
    else if i = 1 then rr (hVal + 18 / 100)
    else rr (hVal + 18 / 100) + rr (18 / 100) + ((i : ℝ) - 2)
  have hgap : ∀ i, gap x i = g i := by
    intro i; dsimp only [gap, x, g]
    by_cases h1 : i < 0
    · have h2 : i + 1 ≤ 0 := by omega
      have h3 : i ≤ 0 := by omega
      simp [h1, h2, h3]; ring
    · by_cases h2 : i = 0
      · subst h2; simp
      · by_cases h3 : i = 1
        · subst h3; simp
        · have h4 : ¬(i + 1 ≤ 0) := by omega
          have h5 : ¬(i + 1 = 1) := by omega
          have h6 : ¬(i ≤ 0) := by omega
          simp [h1, h2, h3, h4, h5, h6]
  have hh_lo : 433 / 1000 ≤ hVal := by
    have := hVal_sq; nlinarith only [hVal_pos, this]
  have hh_hi : hVal ≤ 4331 / 10000 := by
    have := hVal_sq; nlinarith only [hVal_pos, this]
  have hg0_lo : 789 / 1000 ≤ rr (hVal + 18 / 100) := by
    have hsq := rr_sq (show |hVal + 18 / 100| ≤ 1 by rw [abs_of_pos (by linarith)]; linarith)
    nlinarith only [rr_nonneg (hVal + 18 / 100), hsq, hh_hi, hVal_pos]
  have hg0_hi : rr (hVal + 18 / 100) ≤ 791 / 1000 := by
    have hsq := rr_sq (show |hVal + 18 / 100| ≤ 1 by rw [abs_of_pos (by linarith)]; linarith)
    nlinarith only [rr_nonneg (hVal + 18 / 100), hsq, hh_lo, hVal_pos]
  have hg1_lo : 983 / 1000 ≤ rr (18 / 100) := by
    have hsq := rr_sq (show |(18 / 100 : ℝ)| ≤ 1 by norm_num)
    nlinarith only [rr_nonneg (18 / 100), hsq]
  have hg1_hi : rr (18 / 100) ≤ 984 / 1000 := by
    have hsq := rr_sq (show |(18 / 100 : ℝ)| ≤ 1 by norm_num)
    nlinarith only [rr_nonneg (18 / 100), hsq]
  have hgnn : ∀ i, 0 ≤ g i := by
    intro i; dsimp [g]; split_ifs <;> linarith [rr_nonneg (hVal + 18 / 100), rr_nonneg (18 / 100)]
  have hh : Hard x u := by
    refine ⟨fun i => by rw [hgap]; exact hgnn i, ⟨1, fun i => by dsimp [u]; split_ifs <;> (rw [abs_of_nonneg (by linarith)]; linarith)⟩, ?_⟩
    intro i j hij
    wlog hlt : i < j generalizing i j
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
      have := this j i hij.symm hgt; linarith
    have hmono : ∀ a b : ℤ, a ≤ b → x a ≤ x b := by
      intro a b hab
      have hs := hard_sum_gap (x := x) hab
      have hsnn : 0 ≤ ∑ k ∈ Finset.Ico a b, gap x k := Finset.sum_nonneg fun k _ => by rw [hgap]; exact hgnn k
      linarith
    by_cases h1 : j ≤ 0
    · by_cases hd : j - i = 1
      · have hj : j = i + 1 := by omega
        subst hj
        have hxi : x (i + 1) - x i = 1 / 2 := by have := hgap i; unfold gap at this; simp [g, show i < 0 by omega] at this; linarith
        have hu1 : u i = hVal := by dsimp [u]; simp [show i ≤ 0 by omega]
        have hu2 : u (i + 1) = hVal := by dsimp [u]; simp [h1]
        rw [hu1, hu2, zpow_neg_one_succ]
        have hsq : ((-1 : ℝ) ^ i * hVal - -(-1 : ℝ) ^ i * hVal) ^ 2 = 4 * hVal ^ 2 := by
          calc ((-1 : ℝ) ^ i * hVal - -(-1 : ℝ) ^ i * hVal) ^ 2
              = ((-1 : ℝ) ^ i) ^ 2 * (2 * hVal) ^ 2 := by ring
            _ = 4 * hVal ^ 2 := by rw [zpow_neg_one_sq]; ring
        rw [hsq, hVal_sq]; nlinarith only [hxi]
      · have h2 : x j - x i ≥ 1 := by
          dsimp [x]; simp [show i ≤ 0 by omega, h1]; have : (j : ℝ) - (i : ℝ) ≥ 2 := by exact_mod_cast (show j - i ≥ 2 by omega)
          linarith
        nlinarith only [h2, sq_nonneg ((-1 : ℝ) ^ i * u i - (-1 : ℝ) ^ j * u j)]
    · push Not at h1
      by_cases h2 : i = 0 ∧ j = 1
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [x, u, le_refl, ↓reduceIte, Int.cast_zero, zero_div, show ¬((1 : ℤ) ≤ 0) by omega,
          zpow_zero, one_mul, zpow_one]
        have hsq := rr_sq (show |hVal + 18 / 100| ≤ 1 by rw [abs_of_pos (by linarith)]; linarith)
        nlinarith only [hsq]
      · by_cases h3 : i = 1 ∧ j = 2
        · rcases h3 with ⟨rfl, rfl⟩
          simp only [x, u, show ¬((1 : ℤ) ≤ 0) by omega, ↓reduceIte, show ¬((2 : ℤ) ≤ 0) by omega,
            show ¬((2 : ℤ) = 1) by omega, Int.cast_ofNat, sub_self, add_zero, zpow_one, mul_zero, sub_zero]
          have hsq := rr_sq (show |(18 / 100 : ℝ)| ≤ 1 by norm_num)
          nlinarith only [hsq]
        · have hge1 : 1 ≤ x j - x i := by
            by_cases hi : i ≤ -1
            · have := hmono 1 j (by omega)
              have hx1 : x 1 = rr (hVal + 18 / 100) := by simp [x]
              have hxi : x i ≤ -(1 / 2) := by
                dsimp [x]; simp only [show i ≤ 0 by omega, ↓reduceIte]
                have hiR : (i : ℝ) ≤ -1 := by exact_mod_cast hi
                linarith
              linarith
            · by_cases hi0 : i = 0
              · subst hi0
                have := hmono 2 j (by omega)
                have hx0 : x 0 = 0 := by simp [x]
                have hx2 : x 2 = rr (hVal + 18 / 100) + rr (18 / 100) := by simp [x]
                linarith
              · by_cases hi1 : i = 1
                · subst hi1
                  have := hmono 3 j (by omega)
                  have hx1 : x 1 = rr (hVal + 18 / 100) := by simp [x]
                  have hx3 : x 3 = rr (hVal + 18 / 100) + rr (18 / 100) + 1 := by simp [x]; norm_num
                  linarith
                · have hj2 : 2 ≤ i := by omega
                  dsimp [x]; simp [show ¬(i ≤ 0) by omega, show ¬(i = 1) by omega,
                    show ¬(j ≤ 0) by omega, show ¬(j = 1) by omega]
                  have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i + 1 ≤ j by omega)
                  linarith
          nlinarith only [hge1, sq_nonneg ((-1 : ℝ) ^ i * u i - (-1 : ℝ) ^ j * u j)]
  have hR_val : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → edgeR x u i = 0 := by
    intro i h0 h1; unfold edgeR; rw [hgap]
    by_cases hn : i < 0
    · dsimp [g, u]; simp [hn, show i ≤ 0 by omega, show i + 1 ≤ 0 by omega]
      rw [hVal_sq]; norm_num
    · have hge : 2 ≤ i := by omega
      dsimp [g, u]; simp [hn, h0, h1, show ¬(i ≤ 0) by omega, show ¬(i + 1 ≤ 0) by omega,
        show ¬(i + 1 = 1) by omega]
  set e := edgeR x u 0 + edgeR x u 1
  have hp : Price x u e := by
    refine ⟨hh, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (1, 2)] with p hp
    have h1 : (-(p.1 : ℤ)) ≤ 0 := by have := hp.1; omega
    have h2 : (2 : ℤ) ≤ (p.2 : ℤ) := by have := hp.2; omega
    have s1 := (sum_Ico_int_consecutive (f := edgeR x u) h1 (by omega : (0 : ℤ) ≤ 2)).symm
    have s2 := (sum_Ico_int_consecutive (f := edgeR x u) (by omega : -(p.1 : ℤ) ≤ 2) h2).symm
    have hz1 : ∑ i ∈ Finset.Ico (-(p.1 : ℤ)) 0, edgeR x u i = 0 :=
      Finset.sum_eq_zero fun i hi => hR_val i (by simp only [Finset.mem_Ico] at hi; omega)
        (by simp only [Finset.mem_Ico] at hi; omega)
    have hz2 : ∑ i ∈ Finset.Ico 2 (p.2 : ℤ), edgeR x u i = 0 :=
      Finset.sum_eq_zero fun i hi => hR_val i (by simp only [Finset.mem_Ico] at hi; omega)
        (by simp only [Finset.mem_Ico] at hi; omega)
    have hm : ∑ i ∈ Finset.Ico (0 : ℤ) 2, edgeR x u i = e := by
      rw [show (2 : ℤ) = (1 : ℤ) + 1 by omega, sum_Ico_int_succ_top (by omega),
        show (1 : ℤ) = (0 : ℤ) + 1 by omega, sum_Ico_int_succ_top (by omega)]; simp [e]
    linarith
  have ht : Tail x u (1 / 2) hVal 1 0 := by
    constructor
    · refine summable_of_ne_finset_zero (s := ∅) fun n _ => ?_
      rw [hgap]; dsimp [g, u]
      have h1 : -(n : ℤ) - 1 < 0 := by omega
      have h2 : -(n : ℤ) - 1 ≤ 0 := by omega
      simp [h1, h2]
    · refine summable_of_ne_finset_zero (s := Finset.range 2) fun n hn => ?_
      simp only [Finset.mem_range, not_lt] at hn
      rw [hgap]; dsimp [g, u]
      have h1 : ¬((n : ℤ) < 0) := by omega
      have h2 : ¬((n : ℤ) = 0) := by omega
      have h3 : ¬((n : ℤ) = 1) := by omega
      have h4 : ¬((n : ℤ) ≤ 0) := by omega
      have hn0 : n ≠ 0 := by omega
      simp [h1, h3, hn0]
  have he_lt : e < 42 / 1000 := by
    dsimp [e]; unfold edgeR; rw [hgap, hgap]
    simp only [g, u, lt_self_iff_false, ↓reduceIte, le_refl, zero_add, show ¬((1 : ℤ) < 0) by omega,
      show ¬((1 : ℤ) = 0) by omega, show ¬((1 : ℤ) ≤ 0) by omega, show ¬(((1 : ℤ) + 1) ≤ 0) by omega,
      show ¬(((1 : ℤ) + 1) = 1) by omega]
    rw [hVal_sq]; nlinarith only [hg0_hi, hg1_hi]
  have hle : sigma ≤ e := csInf_le ds_bddBelow ⟨x, u, hp, ht⟩
  linarith

lemma cap_of_le_sigma_add_tau {x u : ℤ → ℝ} {e : ℝ}
    (hp : Price x u e) (ht : Tail x u (1 / 2) hVal 1 0) (he : e ≤ sigma + 1 / 1000) :
    cap u := by
  intro k
  by_contra hgt; push Not at hgt
  have hgt_sq : Real.sqrt (3 / 8) < |u k| := by
    refine lt_of_lt_of_le ?_ hgt.le
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdrop : 1 / 1000 < u k ^ 2 - 3 / 8 := by
    have : (614 / 1000 : ℝ) ^ 2 < u k ^ 2 := by
      have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 2 ≠ 0)
      rwa [sq_abs] at this
    linarith
  have hp' := price_del hp k
  have ht' : Tail (delX x k) (delU u k) (1 / 2) hVal 1 0 := by
    simpa only [neg_zero] using tail_del ht k
  have hsig : sigma ≤ e - (u k ^ 2 - 3 / 8) :=
    csInf_le ds_bddBelow ⟨delX x k, delU u k, hp', ht'⟩
  linarith

lemma cap_of_odd_le_2sigma_add_tau {x u : ℤ → ℝ} {e b d : ℝ}
    (hp : Price x u e) (ht : Tail x u (1 / 2) b (1 / 2) d)
    (hb : |b| = hVal) (hd : |d| = hVal) (he : e ≤ 2 * sigma + 1 / 1000) :
    ∀ k, |u k| ≤ 68 / 100 := by
  intro k
  by_contra hgt; push Not at hgt
  have hp' := price_del hp k
  have ht' := tail_del ht k
  have hnn : 0 ≤ e - (u k ^ 2 - 3 / 8) :=
    price_nonneg_of_tail hp' ht' (Or.inr ⟨rfl, hb⟩) (Or.inr ⟨rfl, by simpa using hd⟩)
  have hu2 : (68 / 100 : ℝ) ^ 2 < u k ^ 2 := by
    have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 2 ≠ 0)
    rwa [sq_abs] at this
  have hsig := sigma_lt_042
  linarith

/-! ### Compactness-based bad-edge lower bound (`B3`) -/

lemma bad_edge_pos (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x u : ℤ → ℝ), Hard x u → (∀ k, |u k| ≤ Real.sqrt (3 / 8)) →
      ∀ i : ℤ,
        ¬(gap x i = 1 ∧ u i = 0 ∧ u (i + 1) = 0) →
        ¬(gap x i = 1 / 2 ∧ |u i| = hVal ∧ |u (i + 1)| = hVal ∧ 0 < u i * u (i + 1)) →
        (η ≤ |gap x i - 1| ∨ η ≤ |u i| ∨ η ≤ |u (i + 1)|) →
        (η ≤ |gap x i - 1 / 2| ∨ η ≤ abs (|u i| - hVal) ∨ η ≤ abs (|u (i + 1)| - hVal) ∨ u i * u (i + 1) ≤ 0) →
        c ≤ chargeC x u (i - 1) + chargeC x u i + chargeC x u (i + 1) := by
  -- 10-variable compact domain: (g0,g1,g2,g3,g4, u0,u1,u2,u3,u4,u5)
  -- indexed by Fin 5 → ℝ (gaps g_k = x_{i-2+k+1}-x_{i-2+k}) and Fin 6 → ℝ (heights u_k = u_{i-2+k})
  -- Actually even simpler: bound `g_k ≤ 2` since if ANY `gap x j ≥ 2` for `j ∈ {i-2,...,i+2}`,
  -- wait: `chargeC (i-1) + chargeC i + chargeC (i+1) ≥ chargeC j`? No, if `gap x j ≥ 2`, `edgeR j ≥ 3/8`!
  -- Wait: if `gap x (i-1) ≥ 2`, `edgeR (i-1) ≥ 3/8`, and `chargeC (i-1) ≥ edgeR (i-1) - 2*(0.28*0.375)`?
  -- Better: clamp `g_k ∈ [0, 3]` and prove directly if `∃ j ∈ {i-1, i, i+1}, 3 ≤ gap x j`, then
  -- `chargeC x u j ≥ 1 / 10`! And if `3 ≤ gap x (i-2)`, `nuR (i-2) = 0`; if `3 ≤ gap x (i+2)`, `nuL (i+2) = 0`!
  have hbig : ∀ (x u : ℤ → ℝ), Hard x u → (∀ k, |u k| ≤ Real.sqrt (3 / 8)) →
      ∀ j : ℤ, 3 ≤ gap x j → 1 / 10 ≤ chargeC x u j := by
    intro x u hh hcap j hj
    have hRj : 3 / 4 ≤ edgeR x u j := by
      unfold edgeR; nlinarith only [hj, sq_nonneg (u j), sq_nonneg (u (j + 1))]
    have hnu_ub : ∀ m : ℤ, nuR x u m ≤ 11 / 100 ∧ nuL x u m ≤ 11 / 100 := by
      intro m
      by_cases hneg : edgeR x u m ≤ 0
      · by_cases hlt : gap x m < 1 / 2
        · have hp := edgeR_nonpos_short_props (hh.1 m) hlt (hcap m) (hcap (m + 1)) (hard_adj hh m) hneg
          have hsep_m : 1 ≤ gap x m ^ 2 + (|u m| + |u (m + 1)|) ^ 2 := by
            have hprod := hp.1
            have heq : (|u m| + |u (m + 1)|) ^ 2 = (u m + u (m + 1)) ^ 2 := by
              rcases lt_or_gt_of_ne (show u m ≠ 0 by intro h; rw [h, zero_mul] at hprod; exact lt_irrefl 0 hprod) with hn | hpu
              · rw [abs_of_neg hn, abs_of_neg (by nlinarith only [hn, hprod] : u (m + 1) < 0)]; ring
              · rw [abs_of_pos hpu, abs_of_pos (by nlinarith only [hpu, hprod] : 0 < u (m + 1))]
            linarith [hard_adj hh m]
          have h1 := share_deficit_le_28 (hh.1 m) hlt hp.2.1 (u_abs_le_6124 (hcap m))
            hp.2.2.1 (u_abs_le_6124 (hcap (m + 1))) hsep_m (by unfold edgeR at hneg; rwa [sq_abs, sq_abs])
          have h2 := share_deficit_le_28 (hh.1 m) hlt hp.2.2.1 (u_abs_le_6124 (hcap (m + 1)))
            hp.2.1 (u_abs_le_6124 (hcap m)) (by linarith [add_comm |u m| |u (m + 1)|])
            (by unfold edgeR at hneg; rw [← sq_abs (u m), ← sq_abs (u (m + 1))] at hneg; linarith)
          have hd_eq : deficit x u m = -(3 : ℝ) / 8 * (gap x m - 1) - (|u m| ^ 2 + |u (m + 1)| ^ 2) / 2 := by
            have hr : -edgeR x u m ≥ 0 := by linarith
            unfold deficit; rw [max_eq_left hr]; unfold edgeR; rw [sq_abs, sq_abs]; ring
          have hu1 := u_sq_le_three_eighths (hcap m)
          have hu2 := u_sq_le_three_eighths (hcap (m + 1))
          constructor
          · unfold nuR; rw [hd_eq]; rw [← sq_abs (u (m + 1))] at hu2; linarith only [h1, hu2]
          · unfold nuL; rw [hd_eq]; rw [← sq_abs (u m)] at hu1; linarith only [h2, hu1]
        · push Not at hlt
          have hge := edgeR_nonneg_of_gap_ge_half hlt (fun _ => hard_adj hh m)
          have h0 : deficit x u m = 0 := by unfold deficit; rw [max_eq_right (by unfold edgeR; linarith)]
          constructor <;> (simp [nuR, nuL, h0]; norm_num)
      · push Not at hneg
        have h0 : deficit x u m = 0 := by unfold deficit; rw [max_eq_right (by linarith)]
        constructor <;> (simp [nuR, nuL, h0]; norm_num)
    have hd0 : deficit x u j = 0 := by unfold deficit; rw [max_eq_right (by linarith)]
    unfold chargeC; rw [hd0, add_zero]
    linarith [(hnu_ub (j - 1)).1, (hnu_ub (j + 1)).2]
  let mkG : (Fin 5 → ℝ) → ℤ → ℝ := fun g k =>
    if h : 0 ≤ k + 2 ∧ k + 2 < 5 then g ⟨(k + 2).toNat, by omega⟩ else 3
  let mkX : (Fin 5 → ℝ) → ℤ → ℝ := fun g k =>
    if k ≤ -2 then ((k + 2 : ℤ) : ℝ) * 3
    else ∑ j ∈ Finset.Ico (-2 : ℤ) k, mkG g j
  let mkU : (Fin 6 → ℝ) → ℤ → ℝ := fun v k =>
    if h : 0 ≤ k + 2 ∧ k + 2 < 6 then v ⟨(k + 2).toNat, by omega⟩ else 0
  let φ : (Fin 5 → ℝ) × (Fin 6 → ℝ) → ℝ := fun p =>
    chargeC (mkX p.1) (mkU p.2) (-1) + chargeC (mkX p.1) (mkU p.2) 0 + chargeC (mkX p.1) (mkU p.2) 1
  have hmkG : ∀ g k, gap (mkX g) k = mkG g k := by
    intro g k; dsimp only [gap, mkX]
    by_cases h1 : k + 1 ≤ -2
    · have h2 : k ≤ -2 := by omega
      have h3 : ¬(0 ≤ k + 2 ∧ k + 2 < 5) := by omega
      simp [h1, h2, mkG, h3]; ring
    · by_cases h2 : k ≤ -2
      · have hk : k = -2 := by omega
        subst hk
        simp only [le_refl, ↓reduceIte,
          show (-2 : ℤ) + 1 = -1 by omega, show (-2 : ℤ) + 2 = 0 by omega, Int.cast_zero, zero_mul, sub_zero]
        rw [show (-1 : ℤ) = (-2 : ℤ) + 1 by omega, sum_Ico_int_succ_top le_rfl]; simp
      · simp only [h1, h2, ↓reduceIte]
        have := sum_Ico_int_succ_top (f := mkG g) (a := -2) (b := k) (by omega)
        linarith
  let gapSum : (Fin 5 → ℝ) → Fin 6 → Fin 6 → ℝ := fun g a b =>
    ∑ j : Fin 5, if a.val ≤ j.val ∧ j.val < b.val then g j else 0
  let K : Set ((Fin 5 → ℝ) × (Fin 6 → ℝ)) :=
    {p | (∀ k : Fin 5, p.1 k ∈ Set.Icc (0 : ℝ) 3) ∧
      (∀ k : Fin 6, p.2 k ∈ Set.Icc (-Real.sqrt (3 / 8)) (Real.sqrt (3 / 8))) ∧
      (∀ a b : Fin 6, a < b →
        1 ≤ (gapSum p.1 a b) ^ 2 +
            ((-1 : ℝ) ^ (a.val : ℤ) * p.2 a - (-1 : ℝ) ^ (b.val : ℤ) * p.2 b) ^ 2) ∧
      (η ≤ |p.1 2 - 1| ∨ η ≤ |p.2 2| ∨ η ≤ |p.2 3|) ∧
      (η ≤ |p.1 2 - 1 / 2| ∨ η ≤ abs (|p.2 2| - hVal) ∨ η ≤ abs (|p.2 3| - hVal) ∨ p.2 2 * p.2 3 ≤ 0)}
  have hK_comp : IsCompact K := by
    let B : Set ((Fin 5 → ℝ) × (Fin 6 → ℝ)) :=
      (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 3) ×ˢ
      (Set.pi Set.univ fun _ => Set.Icc (-Real.sqrt (3 / 8)) (Real.sqrt (3 / 8)))
    have hB_comp : IsCompact B :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    refine hB_comp.of_isClosed_subset ?_ (fun p hp => ⟨fun k _ => hp.1 k, fun k _ => hp.2.1 k⟩)
    have hc_g : ∀ k : Fin 5, Continuous (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) => p.1 k) :=
      fun k => (continuous_apply k).comp continuous_fst
    have hc_u : ∀ k : Fin 6, Continuous (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) => p.2 k) :=
      fun k => (continuous_apply k).comp continuous_snd
    have hc3 : IsClosed {p : (Fin 5 → ℝ) × (Fin 6 → ℝ) | ∀ a b : Fin 6, a < b →
        1 ≤ (gapSum p.1 a b) ^ 2 +
            ((-1 : ℝ) ^ (a.val : ℤ) * p.2 a - (-1 : ℝ) ^ (b.val : ℤ) * p.2 b) ^ 2} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
      have hc_gs : Continuous (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) => gapSum p.1 a b) := by
        dsimp only [gapSum]
        have hterm : ∀ j : Fin 5, Continuous (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) =>
            if a.val ≤ j.val ∧ j.val < b.val then p.1 j else 0) :=
          fun j => by split_ifs; exact hc_g j; exact continuous_const
        fun_prop
      exact isClosed_le continuous_const ((hc_gs.pow 2).add
        (Continuous.pow ((continuous_const.mul (hc_u a)).sub (continuous_const.mul (hc_u b))) 2))
    have hc4 : IsClosed {p : (Fin 5 → ℝ) × (Fin 6 → ℝ) | η ≤ |p.1 2 - 1| ∨ η ≤ |p.2 2| ∨ η ≤ |p.2 3|} :=
      (isClosed_le continuous_const ((hc_g 2).sub continuous_const).abs).union
        ((isClosed_le continuous_const (hc_u 2).abs).union (isClosed_le continuous_const (hc_u 3).abs))
    have hc5 : IsClosed {p : (Fin 5 → ℝ) × (Fin 6 → ℝ) |
        η ≤ |p.1 2 - 1 / 2| ∨ η ≤ abs (|p.2 2| - hVal) ∨ η ≤ abs (|p.2 3| - hVal) ∨ p.2 2 * p.2 3 ≤ 0} :=
      (isClosed_le continuous_const ((hc_g 2).sub continuous_const).abs).union
        ((isClosed_le continuous_const ((hc_u 2).abs.sub continuous_const).abs).union
          ((isClosed_le continuous_const ((hc_u 3).abs.sub continuous_const).abs).union
            (isClosed_le ((hc_u 2).mul (hc_u 3)) continuous_const)))
    have hc1 : IsClosed {p : (Fin 5 → ℝ) × (Fin 6 → ℝ) | ∀ k : Fin 5, p.1 k ∈ Set.Icc (0 : ℝ) 3} := by
      simp only [Set.ofPred_forall]; exact isClosed_iInter fun k => isClosed_Icc.preimage (hc_g k)
    have hc2 : IsClosed {p : (Fin 5 → ℝ) × (Fin 6 → ℝ) |
        ∀ k : Fin 6, p.2 k ∈ Set.Icc (-Real.sqrt (3 / 8)) (Real.sqrt (3 / 8))} := by
      simp only [Set.ofPred_forall]; exact isClosed_iInter fun k => isClosed_Icc.preimage (hc_u k)
    exact hc1.inter (hc2.inter (hc3.inter (hc4.inter hc5)))
  have hφ_cont : Continuous φ := by
    have hc_g : ∀ k : ℤ, Continuous (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) => gap (mkX p.1) k) := by
      intro k; simp_rw [hmkG]; dsimp only [mkG]
      split_ifs
      · exact (continuous_apply _).comp continuous_fst
      · exact continuous_const
    have hc_u : ∀ k : ℤ, Continuous (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) => mkU p.2 k) := by
      intro k; dsimp only [mkU]
      split_ifs
      · exact (continuous_apply _).comp continuous_snd
      · exact continuous_const
    have hc_R : ∀ k : ℤ, Continuous (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) => edgeR (mkX p.1) (mkU p.2) k) :=
      fun k => (((hc_g k).sub continuous_const).const_mul _).add ((((hc_u k).pow 2).add ((hc_u (k + 1)).pow 2)).div_const 2)
    have hc_d : ∀ k : ℤ, Continuous (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) => deficit (mkX p.1) (mkU p.2) k) :=
      fun k => (hc_R k).neg.max continuous_const
    have hc_nr : ∀ k : ℤ, Continuous (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) => nuR (mkX p.1) (mkU p.2) k) :=
      fun k => (continuous_const.sub (continuous_const.mul ((hc_u k).abs.sub (hc_u (k + 1)).abs))).mul (hc_d k)
    have hc_nl : ∀ k : ℤ, Continuous (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) => nuL (mkX p.1) (mkU p.2) k) :=
      fun k => (continuous_const.sub (continuous_const.mul ((hc_u (k + 1)).abs.sub (hc_u k).abs))).mul (hc_d k)
    have hc_C : ∀ k : ℤ, Continuous (fun p : (Fin 5 → ℝ) × (Fin 6 → ℝ) => chargeC (mkX p.1) (mkU p.2) k) :=
      fun k => (((hc_R k).add (hc_d k)).sub (hc_nr (k - 1))).sub (hc_nl (k + 1))
    exact ((hc_C (-1)).add (hc_C 0)).add (hc_C 1)
  have hmk_hard : ∀ p ∈ K, Hard (mkX p.1) (mkU p.2) := by
    intro p hp
    refine ⟨fun k => by rw [hmkG]; dsimp [mkG]; split_ifs with h; exact (hp.1 _).1; norm_num,
      ⟨Real.sqrt (3 / 8), fun k => by
        dsimp [mkU]; split_ifs with h
        · exact abs_le.mpr (hp.2.1 _)
        · rw [abs_zero]; exact Real.sqrt_nonneg _⟩, ?_⟩
    intro i j hij
    wlog hlt : i < j generalizing i j
    · have := this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)); linarith
    have hdiff : mkX p.1 j - mkX p.1 i = ∑ k ∈ Finset.Ico i j, mkG p.1 k := by
      have := hard_sum_gap (x := mkX p.1) hlt.le
      simp_rw [hmkG] at this; exact this.symm
    by_cases hwin : -2 ≤ i ∧ j ≤ 3
    · have ha : 0 ≤ i + 2 ∧ i + 2 < 6 := by omega
      have hb : 0 ≤ j + 2 ∧ j + 2 < 6 := by omega
      let fa : Fin 6 := ⟨(i + 2).toNat, by omega⟩
      let fb : Fin 6 := ⟨(j + 2).toNat, by omega⟩
      have hsep := hp.2.2.1 fa fb (by show (i + 2).toNat < (j + 2).toNat; omega)
      have hsum_eq : ∑ k ∈ Finset.Ico i j, mkG p.1 k = gapSum p.1 fa fb := by
        dsimp only [gapSum]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ => ⟨(k + 2).toNat, by
          have hk := Finset.mem_Ico.mp (by assumption); omega⟩) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fa, fb]
          simp only [Finset.mem_Ico] at hk; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_Ico] at hk₁ hk₂
          have := congrArg Fin.val heq; dsimp at this; omega
        · intro jf hjf; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fa, fb] at hjf
          refine ⟨(jf.val : ℤ) - 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          ext; dsimp; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk
          dsimp [mkG]; rw [dite_eq_left (by omega)]
      have hu1 : mkU p.2 i = p.2 fa := by dsimp [mkU, fa]; rw [dite_eq_left ha]
      have hu2 : mkU p.2 j = p.2 fb := by dsimp [mkU, fb]; rw [dite_eq_left hb]
      have hp1 : (-1 : ℝ) ^ (fa.val : ℤ) = (-1 : ℝ) ^ i := by
        dsimp [fa]; rw [show ((i + 2).toNat : ℤ) = i + 2 by omega, zpow_add₀ (by norm_num)]; norm_num
      have hp2 : (-1 : ℝ) ^ (fb.val : ℤ) = (-1 : ℝ) ^ j := by
        dsimp [fb]; rw [show ((j + 2).toNat : ℤ) = j + 2 by omega, zpow_add₀ (by norm_num)]; norm_num
      have hsqx : (mkX p.1 i - mkX p.1 j) ^ 2 = (gapSum p.1 fa fb) ^ 2 := by
        rw [← hsum_eq, ← hdiff]; ring
      rw [hsqx, hu1, hu2, ← hp1, ← hp2]; exact hsep
    · have hex : ∃ k ∈ Finset.Ico i j, ¬(0 ≤ k + 2 ∧ k + 2 < 5) := by
        by_cases hi : i < -2
        · exact ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩, by omega⟩
        · exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      obtain ⟨k0, hk0, hko⟩ := hex
      have hge3 : 3 ≤ ∑ k ∈ Finset.Ico i j, mkG p.1 k := by
        calc (3 : ℝ) = mkG p.1 k0 := by dsimp [mkG]; rw [dite_eq_right hko]
          _ ≤ ∑ k ∈ Finset.Ico i j, mkG p.1 k :=
            Finset.single_le_sum (fun k _ => by dsimp [mkG]; split_ifs; exact (hp.1 _).1; norm_num) hk0
      nlinarith only [hdiff, hge3, sq_nonneg ((-1 : ℝ) ^ i * mkU p.2 i - (-1 : ℝ) ^ j * mkU p.2 j)]
  have hφ_pos : ∀ p ∈ K, 0 < φ p := by
    intro p hp
    have hh := hmk_hard p hp
    have hcap : ∀ k, |mkU p.2 k| ≤ Real.sqrt (3 / 8) := fun k => by
      dsimp [mkU]; split_ifs with h
      · exact abs_le.mpr (hp.2.1 _)
      · rw [abs_zero]; exact Real.sqrt_nonneg _
    have hc1 := chargeC_nonneg hh hcap (-1)
    have hc2 := chargeC_nonneg hh hcap 0
    have hc3 := chargeC_nonneg hh hcap 1
    by_contra hle; push Not at hle
    have h0 : chargeC (mkX p.1) (mkU p.2) 0 = 0 := by dsimp [φ] at hle; linarith
    have h1 : chargeC (mkX p.1) (mkU p.2) 1 = 0 := by dsimp [φ] at hle; linarith
    have hpure := chargeC_zero_imp_pure hh hcap h0 h1
    have hg0 : gap (mkX p.1) 0 = p.1 2 := by rw [hmkG]; dsimp [mkG]
    have hu0 : mkU p.2 0 = p.2 2 := by dsimp [mkU]
    have hu1 : mkU p.2 1 = p.2 3 := by dsimp [mkU]
    rw [show (0 : ℤ) + 1 = 1 by rfl, hg0, hu0, hu1] at hpure
    rcases hpure with ⟨hg, ha, hb⟩ | ⟨hg, ha, hb, hs⟩
    · rcases hp.2.2.2.1 with h | h | h
      · rw [hg] at h; simp at h; linarith
      · rw [ha] at h; simp at h; linarith
      · rw [hb] at h; simp at h; linarith
    · rcases hp.2.2.2.2 with h | h | h | h
      · rw [hg] at h; simp at h; linarith
      · rw [ha] at h; simp at h; linarith
      · rw [hb] at h; simp at h; linarith
      · linarith
  have hbuild_mem : ∀ (x u : ℤ → ℝ) (i : ℤ), Hard x u → (∀ k, |u k| ≤ Real.sqrt (3 / 8)) →
      (∀ k : Fin 5, (k.val = 1 ∨ k.val = 2 ∨ k.val = 3) → gap x (i - 2 + k.val) < 3) →
      (η ≤ |gap x i - 1| ∨ η ≤ |u i| ∨ η ≤ |u (i + 1)|) →
      (η ≤ |gap x i - 1 / 2| ∨ η ≤ abs (|u i| - hVal) ∨ η ≤ abs (|u (i + 1)| - hVal) ∨ u i * u (i + 1) ≤ 0) →
      ((fun k : Fin 5 => min 3 (gap x (i - 2 + k.val))), (fun k : Fin 6 => u (i - 2 + k.val))) ∈ K := by
    intro x u i hh hcap hmid hbad1 hbad2
    let pg : Fin 5 → ℝ := fun k => min 3 (gap x (i - 2 + k.val))
    let pu : Fin 6 → ℝ := fun k => u (i - 2 + k.val)
    have hg_def : ∀ k : Fin 5, pg k ∈ Set.Icc (0 : ℝ) 3 :=
      fun k => ⟨le_min (by norm_num) (hh.1 _), min_le_left _ _⟩
    have hpg2 : pg 2 = gap x i := by
      dsimp only [pg]
      have hidx : i - 2 + ((2 : Fin 5).val : ℤ) = i := by change i - 2 + 2 = i; omega
      rw [hidx, min_eq_right (by rw [← hidx]; exact (hmid 2 (Or.inr (Or.inl rfl))).le)]
    refine ⟨hg_def, fun k => abs_le.mp (hcap (i - 2 + k.val)), ?_, ?_, ?_⟩
    · intro a b hab
      by_cases hex3 : ∃ j : Fin 5, a.val ≤ j.val ∧ j.val < b.val ∧ 3 ≤ gap x (i - 2 + j.val)
      · obtain ⟨j, haj, hjb, h3⟩ := hex3
        have hge3 : 3 ≤ gapSum pg a b := by
          dsimp only [gapSum]
          calc (3 : ℝ) = if a.val ≤ j.val ∧ j.val < b.val then pg j else 0 := by
                rw [ite_eq_left ⟨haj, hjb⟩]; dsimp [pg]; exact (min_eq_left h3).symm
            _ ≤ gapSum pg a b := Finset.single_le_sum (f := fun t : Fin 5 => if a.val ≤ t.val ∧ t.val < b.val then pg t else 0)
                (fun t _ => by split_ifs; exact (hg_def t).1; norm_num) (Finset.mem_univ j)
        nlinarith only [hge3, sq_nonneg ((-1 : ℝ) ^ (a.val : ℤ) * pu a - (-1 : ℝ) ^ (b.val : ℤ) * pu b)]
      · push Not at hex3
        have hsum_eq : gapSum pg a b = x (i - 2 + b.val) - x (i - 2 + a.val) := by
          rw [← hard_sum_gap (by omega : i - 2 + a.val ≤ i - 2 + b.val)]
          dsimp only [gapSum]; rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => i - 2 + (j.val : ℤ)) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro j₁ _ j₂ _ h; ext; omega
          · intro s hs; simp only [Finset.mem_Ico] at hs
            refine ⟨⟨(s - (i - 2)).toNat, by omega⟩, ?_, by dsimp; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            dsimp [pg]; exact min_eq_right (hex3 j hj.1 hj.2).le
        have hsep := hh.2.2 (i - 2 + a.val) (i - 2 + b.val) (by omega)
        have hpow : ∀ t : ℤ, (-1 : ℝ) ^ (i - 2 + t) = (-1 : ℝ) ^ (i - 2) * (-1 : ℝ) ^ t :=
          fun t => by rw [zpow_add₀ (by norm_num)]
        have heu : ((-1 : ℝ) ^ (a.val : ℤ) * pu a - (-1 : ℝ) ^ (b.val : ℤ) * pu b) ^ 2 =
            ((-1 : ℝ) ^ (i - 2 + a.val) * u (i - 2 + a.val) - (-1 : ℝ) ^ (i - 2 + b.val) * u (i - 2 + b.val)) ^ 2 := by
          dsimp [pu]; rw [hpow a.val, hpow b.val]
          calc _ = ((-1 : ℝ) ^ (i - 2)) ^ 2 * _ := by rw [zpow_neg_one_sq, one_mul]
            _ = _ := by ring
        have hex : (x (i - 2 + a.val) - x (i - 2 + b.val)) ^ 2 =
            (x (i - 2 + b.val) - x (i - 2 + a.val)) ^ 2 := by ring
        rw [hsum_eq, heu]; linarith
    · change η ≤ |pg 2 - 1| ∨ η ≤ |pu 2| ∨ η ≤ |pu 3|
      rw [hpg2]
      have h2 : pu 2 = u i := by dsimp [pu]; congr 1; change i - 2 + 2 = i; omega
      have h3 : pu 3 = u (i + 1) := by dsimp [pu]; congr 1; change i - 2 + 3 = i + 1; omega
      rw [h2, h3]; exact hbad1
    · change η ≤ |pg 2 - 1 / 2| ∨ η ≤ abs (|pu 2| - hVal) ∨ η ≤ abs (|pu 3| - hVal) ∨ pu 2 * pu 3 ≤ 0
      rw [hpg2]
      have h2 : pu 2 = u i := by dsimp [pu]; congr 1; change i - 2 + 2 = i; omega
      have h3 : pu 3 = u (i + 1) := by dsimp [pu]; congr 1; change i - 2 + 3 = i + 1; omega
      rw [h2, h3]; exact hbad2
  by_cases hKne : K.Nonempty
  · obtain ⟨p0, hp0K, hp0min⟩ := hK_comp.exists_isMinOn hKne hφ_cont.continuousOn
    refine ⟨min (1 / 10) (φ p0), lt_min (by norm_num) (hφ_pos p0 hp0K), ?_⟩
    intro x u hh hcap i _ _ hbad1 hbad2
    by_cases hmid : ∃ k : Fin 5, (k.val = 1 ∨ k.val = 2 ∨ k.val = 3) ∧ 3 ≤ gap x (i - 2 + (k.val : ℤ))
    · obtain ⟨k, hkm, hk⟩ := hmid
      have hge := hbig x u hh hcap (i - 2 + k.val) hk
      have hc1 := chargeC_nonneg hh hcap (i - 1)
      have hc2 := chargeC_nonneg hh hcap i
      have hc3 := chargeC_nonneg hh hcap (i + 1)
      have hcase : chargeC x u (i - 2 + k.val) = chargeC x u (i - 1) ∨
          chargeC x u (i - 2 + k.val) = chargeC x u i ∨
          chargeC x u (i - 2 + k.val) = chargeC x u (i + 1) := by
        rcases hkm with h | h | h
        · left; congr 1; omega
        · right; left; congr 1; omega
        · right; right; congr 1; omega
      rcases hcase with hc | hc | hc <;> exact le_trans (min_le_left _ _) (by linarith)
    · push Not at hmid
      let pg : Fin 5 → ℝ := fun k => min 3 (gap x (i - 2 + k.val))
      let pu : Fin 6 → ℝ := fun k => u (i - 2 + k.val)
      have hpg_mid : ∀ k : Fin 5, (k.val = 1 ∨ k.val = 2 ∨ k.val = 3) → pg k = gap x (i - 2 + k.val) :=
        fun k hk => min_eq_right (hmid k hk).le
      have hmemK : (pg, pu) ∈ K := hbuild_mem x u i hh hcap hmid hbad1 hbad2
      have hmin_le : φ p0 ≤ φ (pg, pu) := hp0min hmemK
      have hu_eq : ∀ k : ℤ, -2 ≤ k → k ≤ 3 → mkU pu k = u (i + k) := by
        intro k h1 h2; dsimp [mkU, pu]; rw [ite_eq_left (by omega)]
        congr 1; omega
      have hg_mid_eq : ∀ k : ℤ, -1 ≤ k → k ≤ 1 → gap (mkX pg) k = gap x (i + k) := by
        intro k h1 h2; rw [hmkG]; dsimp [mkG]; rw [dite_eq_left (by omega)]
        have := hpg_mid ⟨(k + 2).toNat, by omega⟩ (by change (k + 2).toNat = 1 ∨ (k + 2).toNat = 2 ∨ (k + 2).toNat = 3; omega)
        rw [this]; congr 1; dsimp only; omega
      have hR_mid : ∀ k : ℤ, -1 ≤ k → k ≤ 1 → edgeR (mkX pg) (mkU pu) k = edgeR x u (i + k) := by
        intro k h1 h2; unfold edgeR
        rw [hg_mid_eq k h1 h2, hu_eq k (by omega) (by omega), hu_eq (k + 1) (by omega) (by omega),
          show i + (k + 1) = i + k + 1 by omega]
      have hd_mid : ∀ k : ℤ, -1 ≤ k → k ≤ 1 → deficit (mkX pg) (mkU pu) k = deficit x u (i + k) :=
        fun k h1 h2 => by unfold deficit; rw [hR_mid k h1 h2]
      have hd_outer : ∀ k : ℤ, (k = -2 ∨ k = 2) → deficit (mkX pg) (mkU pu) k = deficit x u (i + k) := by
        intro k hk
        by_cases h3 : 3 ≤ gap x (i + k)
        · have hgk : gap (mkX pg) k = 3 := by
            rw [hmkG]; dsimp [mkG]; rw [dite_eq_left (by rcases hk with rfl | rfl <;> omega)]
            dsimp [pg]
            have hidx : i - 2 + ((k + 2).toNat : ℤ) = i + k := by rcases hk with rfl | rfl <;> omega
            rw [hidx, min_eq_left h3]
          have h1 : 0 ≤ edgeR (mkX pg) (mkU pu) k := by
            unfold edgeR; rw [hgk]; nlinarith only [sq_nonneg (mkU pu k), sq_nonneg (mkU pu (k + 1))]
          have h2 : 0 ≤ edgeR x u (i + k) := by
            unfold edgeR; nlinarith only [h3, sq_nonneg (u (i + k)), sq_nonneg (u (i + k + 1))]
          unfold deficit; rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        · push Not at h3
          have hgk : gap (mkX pg) k = gap x (i + k) := by
            rw [hmkG]; dsimp [mkG]; rw [dite_eq_left (by rcases hk with rfl | rfl <;> omega)]
            dsimp [pg]
            have hidx : i - 2 + ((k + 2).toNat : ℤ) = i + k := by rcases hk with rfl | rfl <;> omega
            rw [hidx, min_eq_right h3.le]
          have hRk : edgeR (mkX pg) (mkU pu) k = edgeR x u (i + k) := by
            unfold edgeR; rw [hgk, hu_eq k (by rcases hk with rfl | rfl <;> omega) (by rcases hk with rfl | rfl <;> omega),
              hu_eq (k + 1) (by rcases hk with rfl | rfl <;> omega) (by rcases hk with rfl | rfl <;> omega),
              show i + (k + 1) = i + k + 1 by omega]
          unfold deficit; rw [hRk]
      have hd_all : ∀ k : ℤ, -2 ≤ k → k ≤ 2 → deficit (mkX pg) (mkU pu) k = deficit x u (i + k) := by
        intro k h1 h2
        by_cases hm : -1 ≤ k ∧ k ≤ 1
        · exact hd_mid k hm.1 hm.2
        · exact hd_outer k (by omega)
      have hnr_eq : ∀ k : ℤ, -2 ≤ k → k ≤ 2 → nuR (mkX pg) (mkU pu) k = nuR x u (i + k) :=
        fun k h1 h2 => by unfold nuR; rw [hd_all k h1 h2, hu_eq k h1 (by omega), hu_eq (k + 1) (by omega) (by omega),
          show i + (k + 1) = i + k + 1 by omega]
      have hnl_eq : ∀ k : ℤ, -2 ≤ k → k ≤ 2 → nuL (mkX pg) (mkU pu) k = nuL x u (i + k) :=
        fun k h1 h2 => by unfold nuL; rw [hd_all k h1 h2, hu_eq k h1 (by omega), hu_eq (k + 1) (by omega) (by omega),
          show i + (k + 1) = i + k + 1 by omega]
      have hC_eq : ∀ k : ℤ, -1 ≤ k → k ≤ 1 → chargeC (mkX pg) (mkU pu) k = chargeC x u (i + k) := by
        intro k h1 h2; unfold chargeC
        rw [hR_mid k h1 h2, hd_mid k h1 h2,
          hnr_eq (k - 1) (by omega) (by omega), hnl_eq (k + 1) (by omega) (by omega),
          show i + (k - 1) = i + k - 1 by omega, show i + (k + 1) = i + k + 1 by omega]
      have hφ_eq : φ (pg, pu) = chargeC x u (i - 1) + chargeC x u i + chargeC x u (i + 1) := by
        dsimp [φ]
        rw [hC_eq (-1) (by omega) (by omega), hC_eq 0 (by omega) (by omega), hC_eq 1 (by omega) (by omega)]
        simp [sub_eq_add_neg]
      exact le_trans (min_le_right _ _) (by linarith)
  · refine ⟨1 / 10, by norm_num, fun x u hh hcap i _ _ hbad1 hbad2 => ?_⟩
    by_cases hmid : ∃ k : Fin 5, (k.val = 1 ∨ k.val = 2 ∨ k.val = 3) ∧ 3 ≤ gap x (i - 2 + (k.val : ℤ))
    · obtain ⟨k, hkm, hk⟩ := hmid
      have hge := hbig x u hh hcap (i - 2 + k.val) hk
      have hc1 := chargeC_nonneg hh hcap (i - 1)
      have hc2 := chargeC_nonneg hh hcap i
      have hc3 := chargeC_nonneg hh hcap (i + 1)
      have hcase : chargeC x u (i - 2 + k.val) = chargeC x u (i - 1) ∨
          chargeC x u (i - 2 + k.val) = chargeC x u i ∨
          chargeC x u (i - 2 + k.val) = chargeC x u (i + 1) := by
        rcases hkm with h | h | h
        · left; congr 1; omega
        · right; left; congr 1; omega
        · right; right; congr 1; omega
      rcases hcase with hc | hc | hc <;> linarith
    · push Not at hmid
      exact absurd ⟨_, hbuild_mem x u i hh hcap hmid hbad1 hbad2⟩ hKne

end GeoHardJunction

