import Mathlib
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Defs
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.DBBound
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.DBCharge
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.LemmaQ

/-!
  Cutting a chain to a pure single row (`Q6`), `odd_glb`, `pure_odd_glb`,
  `opt_u_pos`, and `wetting_window`.
-/

namespace GeoHardJunction

open Filter Topology

/-! ### Cutting a chain to a pure single row (`Q6` and `sigma + u_i^2 / 100000 ≤ eL`) -/

lemma ds_ge_sigma_of_left_double {x u : ℤ → ℝ} {e b : ℝ} (hb : |b| = hVal)
    (hp : Price x u e) (ht : Tail x u (1 / 2) b 1 0) : sigma ≤ e := by
  rcases le_or_gt 0 b with hbp | hbn
  · have : b = hVal := by rwa [abs_of_nonneg hbp] at hb
    exact csInf_le ds_bddBelow ⟨x, u, hp, this ▸ ht⟩
  · have : -b = hVal := by rwa [abs_of_neg hbn] at hb
    exact csInf_le ds_bddBelow ⟨x, fun k => -u k, price_neg_u hp,
      by simpa only [this, neg_zero] using tail_neg_u ht⟩

lemma cut_single_lb {x u : ℤ → ℝ} {e b c d : ℝ}
    (hp : Price x u e) (ht : Tail x u (1 / 2) b c d)
    (hL : |b| = hVal) (_hR : (c = 1 ∧ d = 0) ∨ (c = 1 / 2 ∧ |d| = hVal))
    (hcap : ∀ k, |u k| ≤ 68 / 100) (i : ℤ)
    (hmarg : ∀ j : ℤ, j < i → rr (u j) - (x i - x j) ≤ rr (u i) - 1 / 1000) :
    ∃ eL : ℝ,
      Tendsto (fun p : ℕ => ∑ t ∈ Finset.Ico (-(p : ℤ)) i, edgeR x u t) atTop (nhds eL) ∧
      Price (patchRX x i (rr (u i))) (patchRU u i) (eL + (3 : ℝ) / 8 * (rr (u i) - 1) + u i ^ 2 / 2) ∧
      sigma + u i ^ 2 / 100000 ≤ eL + (3 : ℝ) / 8 * (rr (u i) - 1) + u i ^ 2 / 2 := by
  obtain ⟨eL, _, heL, _, _⟩ := exists_left_right_price hp i
  have hrr_sep : ∀ j : ℤ, j < i → 1 ≤ (x i + rr (u i) - x j) ^ 2 + u j ^ 2 := by
    intro j hji
    have hm := hmarg j hji
    have h1 : rr (u j) ≤ x i + rr (u i) - x j := by linarith
    have h2 : rr (u j) ^ 2 ≤ (x i + rr (u i) - x j) ^ 2 := by nlinarith only [rr_nonneg (u j), h1]
    have h3 : |u j| ≤ 1 := (hcap j).trans (by norm_num)
    rw [rr_sq h3] at h2; linarith
  have hp_patch := exists_price_patchRX_eq hp.1 i (rr_nonneg (u i)) hrr_sep le_rfl heL
  refine ⟨eL, heL, hp_patch, ?_⟩
  -- Perturb first new height from `0` to `sgn * δ` (`δ = |u i| / 10000`) and first gap to `rr (|u i| + δ)`!
  set A := |u i|
  set δ := A / 10000
  have hA_hi : A ≤ 68 / 100 := hcap i
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith [abs_nonneg (u i)]
  have hδ_hi : δ ≤ 68 / 1000000 := by dsimp [δ]; linarith
  have hAd_hi : A + δ ≤ 69 / 100 := by linarith
  let sgn : ℝ := if 0 ≤ u i then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_u : sgn * u i = A := by
    dsimp [sgn, A]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  let z : ℤ → ℝ := fun t => if t ≤ i then x t else x i + rr (A + δ) + ((t - i - 1 : ℤ) : ℝ)
  let v : ℤ → ℝ := fun t => if t ≤ i then u t else if t = i + 1 then sgn * δ else 0
  have hgap_z : ∀ t : ℤ, gap z t =
      if t < i then gap x t else if t = i then rr (A + δ) else 1 := by
    intro t; unfold gap; dsimp [z]
    by_cases h1 : t < i
    · simp [h1, show t ≤ i by omega, show t + 1 ≤ i by omega]
    · by_cases h2 : t = i
      · subst h2; simp [show ¬(t + 1 ≤ t) by omega]
      · simp [h1, h2, show ¬(t ≤ i) by omega, show ¬(t + 1 ≤ i) by omega]
  have hrr_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 7 / 10 → rr a - rr b ≤ b - a := by
    intro a b ha hab hb
    have ha1 : |a| ≤ 1 := by rw [abs_of_nonneg ha]; linarith
    have hb1 : |b| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hsum : rr a + rr b ≥ 14 / 10 := by
      have hra : 71 / 100 ≤ rr a := by nlinarith only [rr_nonneg a, rr_sq ha1, ha, hab, hb]
      have hrb : 71 / 100 ≤ rr b := by nlinarith only [rr_nonneg b, rr_sq hb1, ha, hab, hb]
      linarith
    have hdiff : (rr a - rr b) * (rr a + rr b) = (b - a) * (a + b) := by
      nlinarith only [rr_sq ha1, rr_sq hb1]
    nlinarith only [hsum, hdiff, ha, hab, hb]
  have hrr_drop : rr A - rr (A + δ) ≤ δ := by
    have := hrr_lip A (A + δ) (abs_nonneg _) (by linarith) (by linarith); linarith
  have hhz : Hard z v := by
    refine ⟨fun t => by rw [hgap_z]; split_ifs <;> linarith [hp.1.1 t, rr_nonneg (A + δ)], ?_, fun a b hab => ?_⟩
    · obtain ⟨M, hM⟩ := hp.1.2.1
      exact ⟨max M δ, fun t => by
        dsimp [v]; split_ifs
        · exact (hM t).trans (le_max_left _ _)
        · rw [abs_mul, show |sgn| = 1 by dsimp [sgn]; split_ifs <;> norm_num, one_mul, abs_of_nonneg hδ0]
          exact le_max_right _ _
        · simp [le_trans hδ0 (le_max_right M δ)]⟩
    · wlog hlt : a < b generalizing a b
      · have := this b a hab.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)); linarith
      by_cases hb : b ≤ i
      · dsimp [z, v]; simp [show a ≤ i by omega, hb]; exact hp.1.2.2 a b (by omega)
      · by_cases ha : a ≤ i
        · dsimp [z, v]; simp only [ha, hb, ↓reduceIte]
          by_cases hb1 : b = i + 1
          · subst hb1; simp only [↓reduceIte]
            by_cases hai : a = i
            · subst hai
              have hua : u a = sgn * A := by rw [← hsgn_u, ← mul_assoc, ← sq, hsgn_sq, one_mul]
              have hu_sq' : ((-1 : ℝ) ^ a * u a - (-1 : ℝ) ^ (a + 1) * (sgn * δ)) ^ 2 = (A + δ) ^ 2 := by
                rw [hua, zpow_neg_one_succ]
                calc _ = ((-1 : ℝ) ^ a) ^ 2 * sgn ^ 2 * (A + δ) ^ 2 := by ring
                  _ = (A + δ) ^ 2 := by rw [zpow_neg_one_sq, hsgn_sq]; ring
              rw [show (a + 1 - a - 1 : ℤ) = 0 by omega, Int.cast_zero, add_zero,
                show (x a - (x a + rr (A + δ))) ^ 2 = rr (A + δ) ^ 2 by ring]
              have hrr2 := rr_sq (show |A + δ| ≤ 1 by rw [abs_of_nonneg (by linarith [abs_nonneg (u a)])]; linarith)
              rw [hu_sq', hrr2]; linarith
            · have hlt_i : a < i := by omega
              have hm := hmarg a hlt_i
              rw [← rr_abs (u i)] at hm
              have hdx : rr (u a) + δ ≤ x i + rr (A + δ) - x a := by linarith
              have hu_lb : max 0 (|u a| - δ) ≤ |(-1 : ℝ) ^ a * u a - (-1 : ℝ) ^ (i + 1) * (sgn * δ)| := by
                refine max_le (abs_nonneg _) ?_
                have h1 := abs_sub_abs_le_abs_sub ((-1 : ℝ) ^ a * u a) ((-1 : ℝ) ^ (i + 1) * (sgn * δ))
                rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
                  abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
                  abs_mul, show |sgn| = 1 by dsimp [sgn]; split_ifs <;> norm_num, one_mul,
                  abs_of_nonneg hδ0] at h1
                exact h1
              have hrr_m : rr (max 0 (|u a| - δ)) ≤ rr (u a) + δ := by
                by_cases h0 : |u a| - δ ≤ 0
                · rw [max_eq_left h0, rr_zero]
                  have := hrr_lip 0 (|u a|) le_rfl (abs_nonneg _) ((hcap a).trans (by norm_num))
                  rw [rr_zero, rr_abs] at this; linarith
                · push Not at h0
                  rw [max_eq_right h0.le]
                  have := hrr_lip (|u a| - δ) |u a| (by linarith) (by linarith) ((hcap a).trans (by norm_num))
                  rw [rr_abs] at this; linarith
              have hsq_x : rr (max 0 (|u a| - δ)) ^ 2 ≤ (x a - (x i + rr (A + δ))) ^ 2 := by
                nlinarith only [rr_nonneg (max 0 (|u a| - δ)), hrr_m, hdx]
              have hsq_u : max 0 (|u a| - δ) ^ 2 ≤ ((-1 : ℝ) ^ a * u a - (-1 : ℝ) ^ (i + 1) * (sgn * δ)) ^ 2 := by
                have := pow_le_pow_left₀ (le_max_left 0 _) hu_lb 2
                rwa [sq_abs] at this
              have hmb : |max 0 (|u a| - δ)| ≤ 1 := by
                rw [abs_of_nonneg (le_max_left _ _)]
                exact max_le (by norm_num) (by linarith [hcap a])
              rw [rr_sq hmb] at hsq_x
              rw [show (i + 1 - i - 1 : ℤ) = 0 by omega, Int.cast_zero, add_zero]; linarith
          · simp only [hb1, ↓reduceIte, mul_zero, sub_zero]
            have hbi : 1 ≤ ((b - i - 1 : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ b - i - 1 by omega)
            have hxa : x a ≤ x i := hard_mono hp.1 ha
            have hrr_Ad : 72 / 100 ≤ rr (A + δ) := by
              have := rr_sq (show |A + δ| ≤ 1 by rw [abs_of_nonneg (by linarith [abs_nonneg (u i)])]; linarith)
              nlinarith only [rr_nonneg (A + δ), this, hAd_hi, abs_nonneg (u i), hδ0]
            have hdx : 1 ≤ x i + rr (A + δ) + ((b - i - 1 : ℤ) : ℝ) - x a := by linarith
            nlinarith only [hdx, sq_nonneg ((-1 : ℝ) ^ a * u a)]
        · dsimp [z, v]; simp only [ha, hb, ↓reduceIte]
          have hba : (1 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ b - a by omega)
          have hdx : (x i + rr (A + δ) + ((a - i - 1 : ℤ) : ℝ) - (x i + rr (A + δ) + ((b - i - 1 : ℤ) : ℝ))) ^ 2 =
              ((b - a : ℤ) : ℝ) ^ 2 := by push_cast; ring
          rw [hdx]; nlinarith only [hba, sq_nonneg ((-1 : ℝ) ^ a * (if a = i + 1 then sgn * δ else 0) -
            (-1 : ℝ) ^ b * (if b = i + 1 then sgn * δ else 0))]
  have hRz_gt : ∀ t : ℤ, i + 1 < t → edgeR z v t = 0 := by
    intro t ht'; unfold edgeR; rw [hgap_z]; dsimp [v]
    simp [show ¬(t < i) by omega, show t ≠ i by omega, show ¬(t ≤ i) by omega,
      show t ≠ i + 1 by omega, show ¬(t + 1 ≤ i) by omega, show t + 1 ≠ i + 1 by omega]
  set e_pert := eL + edgeR z v i + edgeR z v (i + 1)
  have hp_pert : Price z v e_pert := by
    refine ⟨hhz, ?_⟩
    have hc : Tendsto (fun p : ℕ × ℕ => (∑ t ∈ Finset.Ico (-(p.1 : ℤ)) i, edgeR x u t) +
        (edgeR z v i + edgeR z v (i + 1))) atTop (nhds e_pert) := by
      have hf : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
        rw [tendsto_atTop]; intro m; exact Filter.eventually_atTop.mpr ⟨(m, 0), fun p hp => hp.1⟩
      have h := (heL.comp hf).add_const (edgeR z v i + edgeR z v (i + 1))
      simpa [e_pert, add_assoc] using h
    refine hc.congr' ?_
    filter_upwards [eventually_ge_atTop (i.natAbs + 1, i.natAbs + 3)] with p hp_ge
    have h1 : -(p.1 : ℤ) ≤ i := by have := hp_ge.1; omega
    have h2 : i + 2 ≤ (p.2 : ℤ) := by have := hp_ge.2; omega
    have s1 := (sum_Ico_int_consecutive (f := edgeR z v) h1 (by omega : i ≤ i + 2)).symm
    have s2 := (sum_Ico_int_consecutive (f := edgeR z v) (by omega : -(p.1 : ℤ) ≤ i + 2) h2).symm
    have hz : ∑ t ∈ Finset.Ico (i + 2) (p.2 : ℤ), edgeR z v t = 0 :=
      Finset.sum_eq_zero fun t ht' => hRz_gt t (by simp only [Finset.mem_Ico] at ht'; omega)
    have hm : ∑ t ∈ Finset.Ico i (i + 2), edgeR z v t = edgeR z v i + edgeR z v (i + 1) := by
      rw [show i + 2 = (i + 1) + 1 by omega, sum_Ico_int_succ_top (by omega),
        sum_Ico_int_succ_top le_rfl]; simp
    have hpre : ∑ t ∈ Finset.Ico (-(p.1 : ℤ)) i, edgeR z v t =
        ∑ t ∈ Finset.Ico (-(p.1 : ℤ)) i, edgeR x u t := by
      refine Finset.sum_congr rfl fun t ht' => ?_
      simp only [Finset.mem_Ico] at ht'; unfold edgeR; rw [hgap_z]; dsimp [v]
      simp [ht'.2, show t ≤ i by omega, show t + 1 ≤ i by omega]
    linarith
  have ht_pert : Tail z v (1 / 2) b 1 0 := by
    constructor
    · rw [← summable_nat_add_iff (i.natAbs + 1)]
      refine ((summable_nat_add_iff (i.natAbs + 1)).mpr ht.1).congr fun n => ?_
      have h1 : -((n + (i.natAbs + 1) : ℕ) : ℤ) - 1 < i := by omega
      have h2 : -((n + (i.natAbs + 1) : ℕ) : ℤ) - 1 ≤ i := by omega
      rw [hgap_z, ite_eq_left (by omega)]; dsimp [v]; rw [ite_eq_left (by omega)]
    · refine summable_of_ne_finset_zero (s := Finset.range (i.natAbs + 3)) fun n hn => ?_
      simp only [Finset.mem_range, not_lt] at hn
      rw [hgap_z]; dsimp [v]
      simp [show ¬((n : ℤ) < i) by omega, show (n : ℤ) ≠ i by omega,
        show ¬((n : ℤ) ≤ i) by omega, show (n : ℤ) ≠ i + 1 by omega]
  have hsig_le : sigma ≤ e_pert := ds_ge_sigma_of_left_double hL hp_pert ht_pert
  have hdiff : e_pert - (eL + (3 : ℝ) / 8 * (rr (u i) - 1) + u i ^ 2 / 2) =
      δ ^ 2 + (3 : ℝ) / 8 * (rr (A + δ) - rr A) := by
    have hRi : edgeR z v i = (3 : ℝ) / 8 * (rr (A + δ) - 1) + (u i ^ 2 + δ ^ 2) / 2 := by
      unfold edgeR; rw [hgap_z]; dsimp [v]
      simp [show ¬(i + 1 ≤ i) by omega, mul_pow, hsgn_sq]
    have hRi1 : edgeR z v (i + 1) = δ ^ 2 / 2 := by
      unfold edgeR; rw [hgap_z]; dsimp [v]
      simp [show ¬(i + 1 < i) by omega, show i + 1 ≠ i by omega, show ¬(i + 1 ≤ i) by omega,
        show ¬(i + 1 + 1 ≤ i) by omega, show i + 1 + 1 ≠ i + 1 by omega, mul_pow, hsgn_sq]
    dsimp [e_pert]; rw [hRi, hRi1, rr_abs (u i)]; ring
  have hneg_drop : δ ^ 2 + (3 : ℝ) / 8 * (rr (A + δ) - rr A) ≤ -(A ^ 2 / 100000) := by
    have hsum_le : rr (A + δ) + rr A ≤ 2 := by
      rw [rr, rr]
      linarith [Real.sqrt_le_one.mpr (by linarith [sq_nonneg (A + δ)] : 1 - (A + δ) ^ 2 ≤ 1),
        Real.sqrt_le_one.mpr (by linarith [sq_nonneg A] : 1 - A ^ 2 ≤ 1)]
    have hprod : (rr A - rr (A + δ)) * (rr (A + δ) + rr A) = 2 * A * δ + δ ^ 2 := by
      have ha1 := rr_sq (show |A| ≤ 1 by rw [abs_of_nonneg (abs_nonneg _)]; linarith)
      have hb1 := rr_sq (show |A + δ| ≤ 1 by rw [abs_of_nonneg (by linarith [abs_nonneg (u i)])]; linarith)
      nlinarith only [ha1, hb1]
    have hpos_sum : 0 < rr (A + δ) + rr A := by
      have ha1 := rr_sq (show |A| ≤ 1 by rw [abs_of_nonneg (abs_nonneg _)]; linarith)
      nlinarith only [rr_nonneg (A + δ), rr_nonneg A, ha1, hA_hi, abs_nonneg (u i)]
    have hle_rr : A * δ ≤ rr A - rr (A + δ) := by
      nlinarith only [hsum_le, hprod, hpos_sum, sq_nonneg δ, mul_nonneg (abs_nonneg (u i)) hδ0]
    dsimp [δ] at hle_rr ⊢
    nlinarith only [hle_rr, sq_nonneg A]
  have hA_eq : u i ^ 2 = A ^ 2 := (sq_abs (u i)).symm
  rw [hA_eq] at hdiff ⊢; linarith

lemma rr_cut_ineq {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha1 : a ≤ 68 / 100) (hb1 : b ≤ 68 / 100) :
    a * b ≤ rr (a - b) + 1 - rr a - rr b := by
  have hderiv : ∀ x ∈ Set.Icc (-(68 / 100) : ℝ) (68 / 100), HasDerivAt rr (-x / rr x) x := by
    intro x hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith only [hx.1, hx.2]
    have h1 := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x))).sqrt hpos.ne'
    have h2 : HasDerivAt rr ((0 - (2 : ℕ) * x ^ (2 - 1)) / (2 * √(1 - x ^ 2))) x := h1
    exact h2.congr_deriv (by unfold rr; norm_num; ring)
  have hderiv2 : ∀ x ∈ Set.Icc (-(68 / 100) : ℝ) (68 / 100),
      HasDerivAt (fun t => -t / rr t) (-(1 / (1 - x ^ 2) / rr x)) x := by
    intro x hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith only [hx.1, hx.2]
    have hrr_ne : rr x ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have h1 := ((hasDerivAt_id x).neg).div (hderiv x hx) hrr_ne
    refine h1.congr_deriv ?_
    have hsq : rr x ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpos.le
    simp only [Pi.neg_apply, id_eq]
    field_simp [hrr_ne, hpos.ne']
    rw [hsq]; ring
  have hslope : ∀ x y : ℝ, -(68 / 100) ≤ x → x ≤ y → y ≤ 68 / 100 →
      y - x ≤ (-y / rr y) * (-1) - (-x / rr x) * (-1) := by
    intro x y hx hxy hy
    let g : ℝ → ℝ := fun t => t / rr t - t
    have hg_d : ∀ t ∈ Set.Icc x y, HasDerivAt g (1 / (1 - t ^ 2) / rr t - 1) t := by
      intro t ht
      have h1 := ((hderiv2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).neg).sub (hasDerivAt_id t)
      have h2 : HasDerivAt g (- -(1 / (1 - t ^ 2) / rr t) - 1) t := by
        convert h1 using 1; ext s; dsimp [g]; ring
      exact h2.congr_deriv (by ring)
    have hg_nn : ∀ t ∈ Set.Icc x y, 0 ≤ 1 / (1 - t ^ 2) / rr t - 1 := by
      intro t ht
      have hpos : 0 < 1 - t ^ 2 := by nlinarith only [hx, ht.1, ht.2, hy]
      have hrt_pos : 0 < rr t := Real.sqrt_pos.mpr hpos
      have hrt_le1 : rr t ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg t])
      have h1 : 1 ≤ 1 / (1 - t ^ 2) := (le_div_iff₀ hpos).mpr (by linarith [sq_nonneg t])
      have h2 : 1 ≤ 1 / (1 - t ^ 2) / rr t :=
        (le_div_iff₀ hrt_pos).mpr (by linarith)
      linarith
    have hmono : g x ≤ g y :=
      monotoneOn_of_deriv_nonneg (convex_Icc x y)
        (fun t ht => (hg_d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hg_d t (interior_subset ht)).deriv]; exact hg_nn t (interior_subset ht))
        (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
    dsimp [g] at hmono
    rw [show (-y / rr y) * (-1) = y / rr y by ring, show (-x / rr x) * (-1) = x / rr x by ring]
    linarith
  -- Apply MVT to `f(s) = rr (s - b) - rr s - s * b` on `[0, a]`!
  let f : ℝ → ℝ := fun s => rr (s - b) - rr s - s * b
  have hf_d : ∀ s ∈ Set.Icc 0 a, HasDerivAt f (-(s - b) / rr (s - b) - (-s / rr s) - b) s := by
    intro s hs
    have h1 := ((hderiv (s - b) ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp s
      ((hasDerivAt_id s).sub_const b)).sub (hderiv s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      |>.sub ((hasDerivAt_id s).mul_const b)
    have h2 : HasDerivAt f (-(s - b) / rr (s - b) * 1 - -s / rr s - 1 * b) s := by
      convert h1 using 1; ext t; dsimp [f]
    exact h2.congr_deriv (by ring)
  have hf_nn : ∀ s ∈ Set.Icc 0 a, 0 ≤ -(s - b) / rr (s - b) - (-s / rr s) - b := by
    intro s hs
    have h := hslope (s - b) s (by linarith [hs.1]) (by linarith) (by linarith [hs.2])
    linarith
  have hmono_f : f 0 ≤ f a :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
      (fun s hs => (hf_d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hf_d s (interior_subset hs)).deriv]; exact hf_nn s (interior_subset hs))
      (Set.left_mem_Icc.mpr ha0) (Set.right_mem_Icc.mpr ha0) ha0
  dsimp [f] at hmono_f
  rw [zero_sub, rr_neg, rr_zero, zero_mul, sub_zero] at hmono_f
  linarith

lemma cut_same_sign_edge_lb {x u : ℤ → ℝ} {e b d : ℝ}
    (hp : Price x u e) (ht : Tail x u (1 / 2) b (1 / 2) d)
    (hb : |b| = hVal) (hd : |d| = hVal)
    (hcap : ∀ k, |u k| ≤ 68 / 100) (he : e ≤ 2 * sigma + 1 / 1000)
    (i : ℤ) (hsgn : u i * u (i + 1) ≤ 0) :
    (u i ^ 2 + u (i + 1) ^ 2) / 100000 +
      (3 : ℝ) / 8 * (gap x i - rr (|u i| - |u (i + 1)|) + |u i| * |u (i + 1)|) ≤ e - 2 * sigma := by
  have hmL := q3_left_margin hp ht hb (Or.inr ⟨rfl, hd⟩) (by simpa using hcap) (by simpa using he) i (Or.inr hsgn)
  have hmR := q3_right_margin hp ht hd (Or.inr ⟨rfl, hb⟩) (by simpa using hcap) (by simpa using he) (i + 1)
    (Or.inr (by simpa [show i + 1 - 1 = i by omega] using hsgn))
  obtain ⟨eL, heL, _, hL_lb⟩ := cut_single_lb hp ht hb (Or.inr ⟨rfl, hd⟩) hcap i hmL
  let xr : ℤ → ℝ := fun t => -x (-t)
  let ur : ℤ → ℝ := fun t => u (-t)
  have hpr : Price xr ur e := by simpa only [zero_sub] using price_rev hp 0
  have htr : Tail xr ur (1 / 2) d (1 / 2) b := by simpa only [zero_sub] using tail_rev ht 0
  have hmargR : ∀ j : ℤ, j < -(i + 1) → rr (ur j) - (xr (-(i + 1)) - xr j) ≤ rr (ur (-(i + 1))) - 1 / 1000 := by
    intro j hj
    have h := hmR (-j) (by omega)
    dsimp [xr, ur]; rw [show -(-(i + 1)) = i + 1 by omega]; linarith
  obtain ⟨eR_rev, heR_rev, _, hR_lb⟩ := cut_single_lb hpr htr hd (Or.inr ⟨rfl, hb⟩) (fun k => hcap (-k)) (-(i + 1)) hmargR
  have hR_eq : eR_rev = Classical.choose (Classical.choose_spec (exists_left_right_price hp (i + 1))) := by
    have hsum : ∀ p : ℕ, ∑ t ∈ Finset.Ico (-(p : ℤ)) (-(i + 1)), edgeR xr ur t =
        ∑ t ∈ Finset.Ico (i + 1) (p : ℤ), edgeR x u t := by
      intro p; refine Finset.sum_bij (fun t _ => -t - 1) ?_ ?_ ?_ ?_
      · intro t ht'; simp only [Finset.mem_Ico] at ht' ⊢; omega
      · intro a _ b _ h; omega
      · intro s hs; simp only [Finset.mem_Ico] at hs; exact ⟨-s - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro t _; have := edgeR_rev x u 0 t; simpa only [zero_sub] using this
    simp_rw [hsum] at heR_rev
    exact tendsto_nhds_unique heR_rev (Classical.choose_spec (Classical.choose_spec (exists_left_right_price hp (i + 1)))).2.1
  have heL_add : eL + edgeR x u i + eR_rev = e := by
    obtain ⟨eL0, eR0, h1, h2, hs⟩ := exists_left_right_price hp (i + 1)
    have hR0 : eR_rev = eR0 := by
      have hspec := Classical.choose_spec (Classical.choose_spec (exists_left_right_price hp (i + 1)))
      have : eR0 = Classical.choose (Classical.choose_spec (exists_left_right_price hp (i + 1))) :=
        tendsto_nhds_unique h2 hspec.2.1
      linarith
    have hL0 : eL + edgeR x u i = eL0 := by
      have hc : Tendsto (fun p : ℕ => (∑ t ∈ Finset.Ico (-(p : ℤ)) i, edgeR x u t) + edgeR x u i)
          atTop (nhds (eL + edgeR x u i)) := heL.add_const _
      have hc' : Tendsto (fun p : ℕ => ∑ t ∈ Finset.Ico (-(p : ℤ)) (i + 1), edgeR x u t)
          atTop (nhds (eL + edgeR x u i)) := by
        refine hc.congr' ?_
        filter_upwards [eventually_ge_atTop (i.natAbs + 1)] with p hp_ge
        exact (sum_Ico_int_succ_top (by omega : -(p : ℤ) ≤ i)).symm
      exact tendsto_nhds_unique hc' h1
    linarith
  have hur_eq : ur (-(i + 1)) = u (i + 1) := by dsimp [ur]; congr 1; omega
  rw [hur_eq] at hR_lb
  have hcut_eq : e - ((eL + (3 : ℝ) / 8 * (rr (u i) - 1) + u i ^ 2 / 2) +
      (eR_rev + (3 : ℝ) / 8 * (rr (u (i + 1)) - 1) + u (i + 1) ^ 2 / 2)) =
      (3 : ℝ) / 8 * (gap x i + 1 - rr |u i| - rr |u (i + 1)|) := by
    rw [rr_abs (u i), rr_abs (u (i + 1))]; unfold edgeR at heL_add; linarith
  have hrr_i := rr_cut_ineq (abs_nonneg (u i)) (abs_nonneg (u (i + 1))) (hcap i) (hcap (i + 1))
  have hgap_ge : rr (|u i| - |u (i + 1)|) ≤ gap x i := by
    have ha := hard_adj hp.1 i
    have heu : (|u i| - |u (i + 1)|) ^ 2 = (u i + u (i + 1)) ^ 2 := by
      rcases le_or_gt (u i) 0 with hn | hp'
      · rcases eq_or_lt_of_le hn with hz | hlt
        · rw [hz] at hsgn ⊢; simp
        · rw [abs_of_neg hlt, abs_of_nonneg (by nlinarith only [hlt, hsgn] : 0 ≤ u (i + 1))]; ring
      · rw [abs_of_pos hp', abs_of_nonpos (by nlinarith only [hp', hsgn] : u (i + 1) ≤ 0)]; ring
    rw [rr, ← Real.sqrt_sq (hp.1.1 i)]; exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-! ### Main consequences of Lemma Q -/

lemma two_sigma_lt_of_same_sign_edge {x u : ℤ → ℝ} {e b d : ℝ}
    (hp : Price x u e) (ht : Tail x u (1 / 2) b (1 / 2) d)
    (hb : |b| = hVal) (hd : |d| = hVal)
    (hex : ∃ i : ℤ, u i * u (i + 1) ≤ 0) : 2 * sigma < e := by
  by_cases he : e ≤ 2 * sigma + 1 / 1000
  · have hcap := cap_of_odd_le_2sigma_add_tau hp ht hb hd he
    have hstep : ∀ i : ℤ, u i * u (i + 1) ≤ 0 →
        (u i ^ 2 + u (i + 1) ^ 2) / 100000 ≤ e - 2 * sigma ∧
        (e = 2 * sigma → u i = 0 ∧ u (i + 1) = 0) := by
      intro i hi
      have h := cut_same_sign_edge_lb hp ht hb hd hcap he i hi
      have hgap_ge : rr (|u i| - |u (i + 1)|) ≤ gap x i := by
        have ha := hard_adj hp.1 i
        have heu : (|u i| - |u (i + 1)|) ^ 2 = (u i + u (i + 1)) ^ 2 := by
          rcases le_or_gt (u i) 0 with hn | hp'
          · rcases eq_or_lt_of_le hn with hz | hlt
            · rw [hz] at hi ⊢; simp
            · rw [abs_of_neg hlt, abs_of_nonneg (by nlinarith only [hlt, hi] : 0 ≤ u (i + 1))]; ring
          · rw [abs_of_pos hp', abs_of_nonpos (by nlinarith only [hp', hi] : u (i + 1) ≤ 0)]; ring
        rw [rr, ← Real.sqrt_sq (hp.1.1 i)]; exact Real.sqrt_le_sqrt (by linarith)
      have hnn : 0 ≤ |u i| * |u (i + 1)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      refine ⟨by linarith, fun heq => ?_⟩
      have h0 : u i ^ 2 + u (i + 1) ^ 2 ≤ 0 := by linarith
      exact ⟨by nlinarith only [h0, sq_nonneg (u i), sq_nonneg (u (i + 1))],
             by nlinarith only [h0, sq_nonneg (u i), sq_nonneg (u (i + 1))]⟩
    obtain ⟨i0, hi0⟩ := hex
    have hge : 2 * sigma ≤ e := by
      have := (hstep i0 hi0).1; nlinarith only [this, sq_nonneg (u i0), sq_nonneg (u (i0 + 1))]
    refine lt_of_le_of_ne hge fun heq => ?_
    have hz0 := (hstep i0 hi0).2 heq.symm
    have hall : ∀ k : ℕ, u (i0 + k) = 0 := by
      intro k; induction k with
      | zero => simpa using hz0.1
      | succ k ih =>
        have hp' : u (i0 + k) * u (i0 + k + 1) ≤ 0 := by rw [ih, zero_mul]
        have := ((hstep (i0 + k) hp').2 heq.symm).2
        rwa [show i0 + ((k + 1 : ℕ) : ℤ) = i0 + k + 1 by omega]
    obtain ⟨_, huR⟩ := tail_right_tendsto ht
    have hzero : Tendsto (fun n : ℕ => u (n : ℤ)) atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop i0.natAbs] with n hn
      have := hall ((n : ℤ) - i0).toNat
      have he : i0 + (((n : ℤ) - i0).toNat : ℤ) = (n : ℤ) := by omega
      rw [he] at this; exact this.symm
    have hd0 : d = 0 := tendsto_nhds_unique huR hzero
    rw [hd0, abs_zero] at hd; exact hVal_pos.ne' hd.symm
  · linarith

lemma odd_two_sigma_lt {x u : ℤ → ℝ} {e : ℝ} (ho : Odd x u e) : 2 * sigma < e := by
  obtain ⟨_, huL⟩ := tail_left_tendsto ho.2
  obtain ⟨_, huR⟩ := tail_right_tendsto ho.2
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp huL hVal hVal_pos
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp huR hVal hVal_pos
  have hpos : 0 < u (-(N1 : ℤ) - 1) := by
    have := hN1 N1 le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith
  have hneg : u (N2 : ℤ) < 0 := by
    have := hN2 N2 le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith
  have hex : ∃ i : ℤ, u i * u (i + 1) ≤ 0 := by
    by_contra hnone; push Not at hnone
    have hall : ∀ k : ℕ, 0 < u (-(N1 : ℤ) - 1 + k) := by
      intro k; induction k with
      | zero => simpa using hpos
      | succ k ih =>
        have hp' := hnone (-(N1 : ℤ) - 1 + k)
        have : 0 < u (-(N1 : ℤ) - 1 + k + 1) := by nlinarith only [ih, hp']
        rwa [show -(N1 : ℤ) - 1 + ((k + 1 : ℕ) : ℤ) = -(N1 : ℤ) - 1 + k + 1 by omega]
    have := hall (N1 + N2 + 1)
    rw [show -(N1 : ℤ) - 1 + ((N1 + N2 + 1 : ℕ) : ℤ) = (N2 : ℤ) by omega] at this
    linarith
  exact two_sigma_lt_of_same_sign_edge ho.1 ho.2 (abs_of_pos hVal_pos) (by rw [abs_neg, abs_of_pos hVal_pos]) hex

lemma odd_glb : IsGLB oddPrices (2 * sigma) := by
  refine ⟨fun e ⟨x, u, ho⟩ => (odd_two_sigma_lt ho).le, fun b hb => ?_⟩
  by_contra hlt; push Not at hlt
  obtain ⟨x, u, e, ho, _, he⟩ := glue_pure_odd (by linarith : 0 < b - 2 * sigma)
  linarith [hb ⟨x, u, ho⟩]

lemma pure_odd_glb : IsGLB {e : ℝ | ∃ x u, Odd x u e ∧ Pure x u} (2 * sigma) := by
  refine ⟨fun e ⟨x, u, ho, _⟩ => (odd_two_sigma_lt ho).le, fun b hb => ?_⟩
  by_contra hlt; push Not at hlt
  obtain ⟨x, u, e, ho, hpure, he⟩ := glue_pure_odd (by linarith : 0 < b - 2 * sigma)
  linarith [hb ⟨x, u, ho, hpure⟩]

private lemma opt_u_right_hard {x u : ℤ → ℝ} {B δ sgn : ℝ} (i : ℤ)
    (hh : Hard x u) (h68 : ∀ k, |u k| ≤ 68 / 100) (hB_pos : 0 < B) (hδ0 : 0 < δ)
    (hB_eq : B = |u (i + 1)|) (hδ_eq : δ = B / 10000)
    (hsgn_sq : sgn ^ 2 = 1) (hsgn_abs : |sgn| = 1) (hsu : sgn * u (i + 1) = B)
    (hmR : ∀ j : ℤ, i + 1 < j → rr (u j) - (x j - x (i + 1)) ≤ rr (u (i + 1)) - 1 / 1000) :
    let zp : ℤ → ℝ := fun t => if i + 1 ≤ t then x t else if t = i then x (i + 1) - rr (B + δ) else x (i + 1) - rr (B + δ) - ((i - t : ℤ) : ℝ)
    let vp : ℤ → ℝ := fun t => if i + 1 ≤ t then u t else if t = i then sgn * δ else 0
    (∀ t : ℤ, gap zp t = if i + 1 ≤ t then gap x t else if t = i then rr (B + δ) else 1) ∧
    Hard zp vp := by
  intro zp vp
  have hgap_p : ∀ t : ℤ, gap zp t = if i + 1 ≤ t then gap x t else if t = i then rr (B + δ) else 1 := by
    intro t; unfold gap; dsimp [zp]
    by_cases h1 : i + 1 ≤ t
    · simp [h1, show i + 1 ≤ t + 1 by omega]
    · by_cases h2 : t = i
      · subst h2; simp [show ¬(t + 1 ≤ t) by omega]
      · by_cases h3 : t + 1 = i
        · have ht_eq : t = i - 1 := by omega
          subst ht_eq; simp [show ¬(i + 1 ≤ i - 1) by omega, show i - 1 ≠ i by omega]
        · simp [h1, h2, h3, show ¬(i + 1 ≤ t + 1) by omega]
  refine ⟨hgap_p, fun t => by rw [hgap_p]; split_ifs <;> linarith [hh.1 t, rr_nonneg (B + δ)], ?_, fun a b hab => ?_⟩
  · obtain ⟨M, hM⟩ := hh.2.1
    refine ⟨max M δ, fun t => ?_⟩
    dsimp [vp]; split_ifs
    · exact (hM t).trans (le_max_left _ _)
    · rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hδ0]; exact le_max_right _ _
    · simp [le_trans hδ0.le (le_max_right M δ)]
  · wlog hlt : a < b generalizing a b
    · have := this b a hab.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)); linarith
    by_cases ha : i + 1 ≤ a
    · dsimp [zp, vp]; simp [ha, show i + 1 ≤ b by omega]; exact hh.2.2 a b (by omega)
    · by_cases hb : i + 1 ≤ b
      · dsimp [zp, vp]; simp only [ha, hb, ↓reduceIte]
        by_cases hai : a = i
        · subst hai; simp only [↓reduceIte]
          by_cases hb1 : b = a + 1
          · subst hb1
            have hua : u (a + 1) = sgn * B := by rw [← hsu, ← mul_assoc, ← sq, hsgn_sq, one_mul]
            have heu : ((-1 : ℝ) ^ a * (sgn * δ) - (-1 : ℝ) ^ (a + 1) * u (a + 1)) ^ 2 = (B + δ) ^ 2 := by
              rw [hua, zpow_neg_one_succ]
              calc _ = ((-1 : ℝ) ^ a) ^ 2 * sgn ^ 2 * (δ + B) ^ 2 := by ring
                _ = (B + δ) ^ 2 := by rw [zpow_neg_one_sq, hsgn_sq]; ring
            rw [heu, show (x (a + 1) - rr (B + δ) - x (a + 1)) ^ 2 = rr (B + δ) ^ 2 by ring,
              rr_sq (show |B + δ| ≤ 1 by rw [abs_of_pos (by linarith)]; linarith [hB_eq, hδ_eq, h68 (a + 1)])]; linarith
          · have hblt : a + 1 < b := by omega
            have hm := hmR b hblt
            have hl : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 69 / 100 → rr p - rr q ≤ q - p := by
              intro p q hp0 hpq hq1
              have hp1 : |p| ≤ 1 := by rw [abs_of_nonneg hp0]; linarith
              have hq1' : |q| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
              have hsm : rr p + rr q ≥ 14 / 10 := by
                have h1 : 71 / 100 ≤ rr p := by nlinarith only [rr_nonneg p, rr_sq hp1, hp0, hpq, hq1]
                have h2 : 71 / 100 ≤ rr q := by nlinarith only [rr_nonneg q, rr_sq hq1', hp0, hpq, hq1]
                linarith
              have hp2 : (rr p - rr q) * (rr p + rr q) = (q - p) * (p + q) := by nlinarith only [rr_sq hp1, rr_sq hq1']
              nlinarith only [hsm, hp2, hp0, hpq, hq1]
            have hlip : rr B - rr (B + δ) ≤ δ := by
              have := hl B (B + δ) hB_pos.le (by linarith) (by linarith [hB_eq, hδ_eq, h68 (a + 1)]); linarith
            have hdx : rr (u b) + δ ≤ x b - (x (a + 1) - rr (B + δ)) := by
              rw [← rr_abs (u (a + 1)), ← hB_eq] at hm
              have hδ_sm : 2 * δ ≤ 1 / 1000 := by rw [hδ_eq]; linarith [hB_eq, h68 (a + 1)]
              linarith
            have hu_lb : max 0 (|u b| - δ) ≤ |(-1 : ℝ) ^ a * (sgn * δ) - (-1 : ℝ) ^ b * u b| := by
              refine max_le (abs_nonneg _) ?_
              have h1 := abs_sub_abs_le_abs_sub ((-1 : ℝ) ^ b * u b) ((-1 : ℝ) ^ a * (sgn * δ))
              rw [abs_sub_comm] at h1
              rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
                abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
                abs_mul, hsgn_abs, one_mul, abs_of_pos hδ0] at h1
              exact h1
            have hrr_m : rr (max 0 (|u b| - δ)) ≤ rr (u b) + δ := by
              by_cases h0 : |u b| - δ ≤ 0
              · rw [max_eq_left h0, rr_zero]; have := hl 0 |u b| le_rfl (abs_nonneg _) (by linarith [h68 b]); rw [rr_zero, rr_abs] at this; linarith
              · push Not at h0; rw [max_eq_right h0.le]; have := hl (|u b| - δ) |u b| (by linarith) (by linarith) (by linarith [h68 b]); rw [rr_abs] at this; linarith
            have hsx : rr (max 0 (|u b| - δ)) ^ 2 ≤ (x (a + 1) - rr (B + δ) - x b) ^ 2 := by
              nlinarith only [rr_nonneg (max 0 (|u b| - δ)), hrr_m, hdx]
            have hsu' : max 0 (|u b| - δ) ^ 2 ≤ ((-1 : ℝ) ^ a * (sgn * δ) - (-1 : ℝ) ^ b * u b) ^ 2 := by
              have := pow_le_pow_left₀ (le_max_left 0 _) hu_lb 2; rwa [sq_abs] at this
            have hmb : |max 0 (|u b| - δ)| ≤ 1 := by
              rw [abs_of_nonneg (le_max_left _ _)]; exact max_le (by norm_num) (by linarith [h68 b])
            rw [rr_sq hmb] at hsx; linarith
        · simp only [hai, ↓reduceIte, mul_zero, zero_sub]
          have hia : (1 : ℝ) ≤ ((i - a : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ i - a by omega)
          have hxb : x (i + 1) ≤ x b := hard_mono hh hb
          have hrb : 72 / 100 ≤ rr (B + δ) := by
            have := rr_sq (show |B + δ| ≤ 1 by rw [abs_of_pos (by linarith)]; linarith [hB_eq, hδ_eq, h68 (i + 1)])
            nlinarith only [rr_nonneg (B + δ), this, hB_eq, hδ_eq, h68 (i + 1), hδ0, hB_pos]
          have hdx : 1 ≤ x b - (x (i + 1) - rr (B + δ) - ((i - a : ℤ) : ℝ)) := by linarith
          nlinarith only [hdx, sq_nonneg (-((-1 : ℝ) ^ b * u b))]
      · dsimp [zp, vp]; simp only [ha, hb, ↓reduceIte]
        have hba : (1 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ b - a by omega)
        have hdx' : ((if a = i then x (i + 1) - rr (B + δ) else x (i + 1) - rr (B + δ) - ((i - a : ℤ) : ℝ)) -
            (if b = i then x (i + 1) - rr (B + δ) else x (i + 1) - rr (B + δ) - ((i - b : ℤ) : ℝ))) ^ 2 =
            ((b - a : ℤ) : ℝ) ^ 2 := by
          by_cases ha' : a = i <;> by_cases hb' : b = i
          · omega
          · subst ha'; simp only [↓reduceIte, hb']; push_cast; ring
          · subst hb'; simp only [↓reduceIte, ha']; push_cast; ring
          · simp only [ha', hb', ↓reduceIte]; push_cast; ring
        rw [hdx']; nlinarith only [hba, sq_nonneg ((-1 : ℝ) ^ a * (if a = i then sgn * δ else 0) -
          (-1 : ℝ) ^ b * (if b = i then sgn * δ else 0))]

private lemma opt_u_right_zero {x u : ℤ → ℝ} (hp : Price x u sigma)
    (ht : Tail x u (1 / 2) hVal 1 0) (hcap : cap u) (i : ℤ) (eR_rev : ℝ)
    (heR_rev : Tendsto (fun p : ℕ => ∑ t ∈ Finset.Ico (-(p : ℤ)) (-(i + 1)),
        edgeR (fun s => -x (-s)) (fun s => u (-s)) t) atTop (nhds eR_rev))
    (hR0' : eR_rev + (3 : ℝ) / 8 * (rr (u (i + 1)) - 1) + u (i + 1) ^ 2 / 2 = 0)
    (hsgn_i : u i * u (i + 1) ≤ 0) :
    u (i + 1) = 0 := by
  have h68 : ∀ k, |u k| ≤ 68 / 100 := fun k => (hcap k).trans (by norm_num)
  let xr : ℤ → ℝ := fun t => -x (-t)
  let ur : ℤ → ℝ := fun t => u (-t)
  by_contra hne
  have hB_pos : 0 < |u (i + 1)| := abs_pos.mpr hne
  set B := |u (i + 1)|; set δ := B / 10000
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hmR := q3_right_margin_ds hp ht (abs_of_pos hVal_pos) hcap (by linarith) (i + 1)
    (by simpa [show i + 1 - 1 = i by omega] using hsgn_i)
  let sgn : ℝ := if 0 ≤ u (i + 1) then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsu : sgn * u (i + 1) = B := by
    dsimp [sgn, B]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  obtain ⟨hgap_p, hhp⟩ := opt_u_right_hard i hp.1 h68 hB_pos hδ0 rfl rfl hsgn_sq hsgn_abs hsu hmR
  let zp : ℤ → ℝ := fun t => if i + 1 ≤ t then x t else if t = i then x (i + 1) - rr (B + δ) else x (i + 1) - rr (B + δ) - ((i - t : ℤ) : ℝ)
  let vp : ℤ → ℝ := fun t => if i + 1 ≤ t then u t else if t = i then sgn * δ else 0
  set ep := edgeR zp vp (i - 1) + edgeR zp vp i + eR_rev
  have heR_rev' : Tendsto (fun q : ℕ => ∑ t ∈ Finset.Ico (i + 1) (q : ℤ), edgeR x u t) atTop (nhds eR_rev) := by
    have hsum_eq : ∀ p : ℕ, ∑ t ∈ Finset.Ico (-(p : ℤ)) (-(i + 1)), edgeR xr ur t =
        ∑ t ∈ Finset.Ico (i + 1) (p : ℤ), edgeR x u t := by
      intro p; refine Finset.sum_bij (fun t _ => -t - 1) ?_ ?_ ?_ ?_
      · intro t ht'; simp only [Finset.mem_Ico] at ht' ⊢; omega
      · intro a _ b _ h; omega
      · intro s hs; simp only [Finset.mem_Ico] at hs; exact ⟨-s - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro t _; have := edgeR_rev x u 0 t; simpa only [zero_sub] using this
    exact heR_rev.congr hsum_eq
  have hpp : Price zp vp ep := by
    refine ⟨hhp, ?_⟩
    have hf : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
      rw [tendsto_atTop]; intro m; exact Filter.eventually_atTop.mpr ⟨(0, m), fun p hp => hp.2⟩
    have h := (heR_rev'.comp hf).const_add (edgeR zp vp (i - 1) + edgeR zp vp i)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (i.natAbs + 2, i.natAbs + 2)] with p hp_ge
    have h1 : -(p.1 : ℤ) ≤ i - 1 := by have := hp_ge.1; omega
    have h2 : i + 1 ≤ (p.2 : ℤ) := by have := hp_ge.2; omega
    have s1 := (sum_Ico_int_consecutive (f := edgeR zp vp) h1 (by omega : i - 1 ≤ i + 1)).symm
    have s2 := (sum_Ico_int_consecutive (f := edgeR zp vp) (by omega : -(p.1 : ℤ) ≤ i + 1) h2).symm
    have hz : ∑ t ∈ Finset.Ico (-(p.1 : ℤ)) (i - 1), edgeR zp vp t = 0 := by
      refine Finset.sum_eq_zero fun t ht' => ?_
      simp only [Finset.mem_Ico] at ht'; unfold edgeR; rw [hgap_p]; dsimp [vp]
      simp [show ¬(i + 1 ≤ t) by omega, show t ≠ i by omega, show ¬(i + 1 ≤ t + 1) by omega, show t + 1 ≠ i by omega]
    have hm : ∑ t ∈ Finset.Ico (i - 1) (i + 1), edgeR zp vp t = edgeR zp vp (i - 1) + edgeR zp vp i := by
      rw [sum_Ico_int_succ_top (by omega : i - 1 ≤ i),
        show Finset.Ico (i - 1) i = Finset.Ico (i - 1) ((i - 1) + 1) by congr 1; omega,
        sum_Ico_int_succ_top le_rfl]; simp
    have hrt : ∑ t ∈ Finset.Ico (i + 1) (p.2 : ℤ), edgeR zp vp t = ∑ t ∈ Finset.Ico (i + 1) (p.2 : ℤ), edgeR x u t := by
      refine Finset.sum_congr rfl fun t ht' => ?_
      simp only [Finset.mem_Ico] at ht'; unfold edgeR; rw [hgap_p]; dsimp [vp]
      simp [ht'.1, show i + 1 ≤ t + 1 by omega]
    dsimp only [Function.comp_def]; linarith
  have htp : Tail zp vp 1 0 1 0 := by
    constructor
    · refine summable_of_ne_finset_zero (s := Finset.range (i.natAbs + 2)) fun n hn => ?_
      simp only [Finset.mem_range, not_lt] at hn
      rw [hgap_p]; dsimp [vp]
      simp [show ¬(i + 1 ≤ -(n : ℤ) - 1) by omega, show -(n : ℤ) - 1 ≠ i by omega]
    · rw [← summable_nat_add_iff (i.natAbs + 2)]
      refine ((summable_nat_add_iff (i.natAbs + 2)).mpr ht.2).congr fun n => ?_
      rw [hgap_p]; dsimp [vp]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  have hnn := price_nonneg_of_tail hpp htp (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
  have he_dif : ep - (eR_rev + (3 : ℝ) / 8 * (rr (u (i + 1)) - 1) + u (i + 1) ^ 2 / 2) =
      δ ^ 2 + (3 : ℝ) / 8 * (rr (B + δ) - rr B) := by
    have h1 : edgeR zp vp (i - 1) = δ ^ 2 / 2 := by
      unfold edgeR; rw [hgap_p]; dsimp [vp]
      simp [show ¬(i + 1 ≤ i - 1) by omega, show i - 1 ≠ i by omega,
        show i - 1 + 1 = i by omega, mul_pow, hsgn_sq]
    have h2 : edgeR zp vp i = (3 : ℝ) / 8 * (rr (B + δ) - 1) + (δ ^ 2 + u (i + 1) ^ 2) / 2 := by
      unfold edgeR; rw [hgap_p]; dsimp [vp]
      simp [show ¬(i + 1 ≤ i) by omega, mul_pow, hsgn_sq]
    dsimp [ep]; rw [h1, h2, rr_abs (u (i + 1))]; ring
  have hsm : rr B + rr (B + δ) ≤ 2 := by
    rw [rr, rr]
    linarith [Real.sqrt_le_one.mpr (by linarith [sq_nonneg B] : 1 - B ^ 2 ≤ 1),
      Real.sqrt_le_one.mpr (by linarith [sq_nonneg (B + δ)] : 1 - (B + δ) ^ 2 ≤ 1)]
  have hB_hi : B ≤ 68 / 100 := h68 (i + 1)
  have hB_sq : rr B ^ 2 = 1 - B ^ 2 := rr_sq (show |B| ≤ 1 by rw [abs_of_pos hB_pos]; linarith)
  have hBd_sq : rr (B + δ) ^ 2 = 1 - (B + δ) ^ 2 := rr_sq (show |B + δ| ≤ 1 by rw [abs_of_pos (by linarith)]; dsimp [δ]; linarith)
  have hpr' : (rr B - rr (B + δ)) * (rr B + rr (B + δ)) = 2 * B * δ + δ ^ 2 := by
    nlinarith only [hB_sq, hBd_sq]
  have hpos_sum : 0 < rr B + rr (B + δ) := by
    nlinarith only [rr_nonneg B, rr_nonneg (B + δ), hB_sq, hB_hi, hB_pos]
  have hdrop : δ ^ 2 + (3 : ℝ) / 8 * (rr (B + δ) - rr B) < 0 := by
    have : B * δ ≤ rr B - rr (B + δ) := by
      nlinarith only [hsm, hpr', hpos_sum, sq_nonneg δ, mul_nonneg hB_pos.le hδ0.le]
    dsimp [δ] at this ⊢; nlinarith only [this, hB_pos]
  linarith

lemma opt_u_pos {x u : ℤ → ℝ} (hp : Price x u sigma) (ht : Tail x u (1 / 2) hVal 1 0) :
    ∀ i : ℤ, 0 < u i := by
  have hcap := cap_of_le_sigma_add_tau hp ht (by linarith)
  have h68 : ∀ k, |u k| ≤ 68 / 100 := fun k => (hcap k).trans (by norm_num)
  have hno0 : ∀ i : ℤ, u i * u (i + 1) ≤ 0 → u i = 0 ∧ u (i + 1) = 0 := by
    intro i hi
    have hmL := q3_left_margin hp ht (abs_of_pos hVal_pos) (Or.inl ⟨rfl, rfl⟩)
      (fun k => by simp only [↓reduceIte]; exact hcap k) (by simp only [↓reduceIte]; linarith) i (Or.inl rfl)
    obtain ⟨eL, heL, _, hL_lb⟩ := cut_single_lb hp ht (abs_of_pos hVal_pos) (Or.inl ⟨rfl, rfl⟩) h68 i hmL
    let xr : ℤ → ℝ := fun t => -x (-t)
    let ur : ℤ → ℝ := fun t => u (-t)
    have hpr : Price xr ur sigma := by simpa only [zero_sub] using price_rev hp 0
    have htr : Tail xr ur 1 0 (1 / 2) hVal := by simpa only [zero_sub] using tail_rev ht 0
    obtain ⟨eR_rev, _, heR_rev, _, _⟩ := exists_left_right_price hpr (-(i + 1))
    have hR_nn : 0 ≤ eR_rev + (3 : ℝ) / 8 * (rr (u (i + 1)) - 1) + u (i + 1) ^ 2 / 2 := by
      have hmR := q3_right_margin_ds hp ht (abs_of_pos hVal_pos) hcap (by linarith) (i + 1)
        (by simpa [show i + 1 - 1 = i by omega] using hi)
      have hsepR : ∀ j : ℤ, j < -(i + 1) → 1 ≤ (xr (-(i + 1)) + rr (ur (-(i + 1))) - xr j) ^ 2 + ur j ^ 2 := by
        intro j hj; have h := hmR (-j) (by omega)
        dsimp [xr, ur] at h ⊢; simp only [neg_neg] at h ⊢
        have h1 : rr (u (-j)) ≤ x (-j) - x (i + 1) + rr (u (i + 1)) := by linarith
        have h2 : rr (u (-j)) ^ 2 ≤ (-x (i + 1) + rr (u (i + 1)) - -x (-j)) ^ 2 := by nlinarith only [rr_nonneg (u (-j)), h1]
        rw [rr_sq ((h68 (-j)).trans (by norm_num))] at h2; linarith
      have hpR := exists_price_patchRX_eq hpr.1 (-(i + 1)) (rr_nonneg _) hsepR le_rfl heR_rev
      rw [show ur (-(i + 1)) = u (i + 1) by dsimp [ur]; congr 1; omega] at hpR
      exact price_nonneg_of_tail hpR (tail_patchRX htr (-(i + 1)) _) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    have hsum : eL + edgeR x u i + eR_rev = sigma := by
      obtain ⟨eL0, eR0, h1, h2, hs⟩ := exists_left_right_price hp (i + 1)
      have hR0 : eR_rev = eR0 := by
        have hsum_eq : ∀ p : ℕ, ∑ t ∈ Finset.Ico (-(p : ℤ)) (-(i + 1)), edgeR xr ur t =
            ∑ t ∈ Finset.Ico (i + 1) (p : ℤ), edgeR x u t := by
          intro p; refine Finset.sum_bij (fun t _ => -t - 1) ?_ ?_ ?_ ?_
          · intro t ht'; simp only [Finset.mem_Ico] at ht' ⊢; omega
          · intro a _ b _ h; omega
          · intro s hs; simp only [Finset.mem_Ico] at hs; exact ⟨-s - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro t _; have := edgeR_rev x u 0 t; simpa only [zero_sub] using this
        exact tendsto_nhds_unique (heR_rev.congr hsum_eq) h2
      have hL0 : eL + edgeR x u i = eL0 := by
        have hc : Tendsto (fun p : ℕ => (∑ t ∈ Finset.Ico (-(p : ℤ)) i, edgeR x u t) + edgeR x u i)
            atTop (nhds (eL + edgeR x u i)) := heL.add_const _
        have hc' : Tendsto (fun p : ℕ => ∑ t ∈ Finset.Ico (-(p : ℤ)) (i + 1), edgeR x u t)
            atTop (nhds (eL + edgeR x u i)) := by
          refine hc.congr' ?_
          filter_upwards [eventually_ge_atTop (i.natAbs + 1)] with p hp_ge
          exact (sum_Ico_int_succ_top (by omega : -(p : ℤ) ≤ i)).symm
        exact tendsto_nhds_unique hc' h1
      linarith
    have hgap_ge : rr (|u i| - |u (i + 1)|) ≤ gap x i := by
      have ha := hard_adj hp.1 i
      have heu : (|u i| - |u (i + 1)|) ^ 2 = (u i + u (i + 1)) ^ 2 := by
        rcases le_or_gt (u i) 0 with hn | hp'
        · rcases eq_or_lt_of_le hn with hz | hlt
          · rw [hz] at hi ⊢; simp
          · rw [abs_of_neg hlt, abs_of_nonneg (by nlinarith only [hlt, hi] : 0 ≤ u (i + 1))]; ring
        · rw [abs_of_pos hp', abs_of_nonpos (by nlinarith only [hp', hi] : u (i + 1) ≤ 0)]; ring
      rw [rr, ← Real.sqrt_sq (hp.1.1 i)]; exact Real.sqrt_le_sqrt (by linarith)
    have hrr_i := rr_cut_ineq (abs_nonneg (u i)) (abs_nonneg (u (i + 1))) (h68 i) (h68 (i + 1))
    have hcut_eq : (3 : ℝ) / 8 * (gap x i + 1 - rr |u i| - rr |u (i + 1)|) =
        sigma - ((eL + (3 : ℝ) / 8 * (rr (u i) - 1) + u i ^ 2 / 2) +
          (eR_rev + (3 : ℝ) / 8 * (rr (u (i + 1)) - 1) + u (i + 1) ^ 2 / 2)) := by
      rw [rr_abs (u i), rr_abs (u (i + 1))]; unfold edgeR at hsum; linarith
    have hui0 : u i = 0 := by
      nlinarith only [hL_lb, hR_nn, hgap_ge, hrr_i, hcut_eq, mul_nonneg (abs_nonneg (u i)) (abs_nonneg (u (i + 1)))]
    have hR0' : eR_rev + (3 : ℝ) / 8 * (rr (u (i + 1)) - 1) + u (i + 1) ^ 2 / 2 = 0 := by
      rw [hui0, abs_zero, rr_zero, zero_pow two_ne_zero, rr_abs (u (i + 1))] at hcut_eq
      rw [hui0, rr_zero, zero_pow two_ne_zero] at hL_lb
      rw [hui0, abs_zero, zero_sub, rr_neg, rr_abs (u (i + 1))] at hgap_ge
      nlinarith only [hL_lb, hR_nn, hcut_eq, hgap_ge]
    exact ⟨hui0, opt_u_right_zero hp ht hcap i eR_rev heR_rev hR0' hi⟩
  have hno_nonpos : ∀ i : ℤ, ¬(u i * u (i + 1) ≤ 0) := by
    intro i hi
    have hz := hno0 i hi
    have hall : ∀ k : ℕ, u (i - k) = 0 := by
      intro k; induction k with
      | zero => simpa using hz.1
      | succ k ih =>
        have hp' : u (i - k - 1) * u (i - k) ≤ 0 := by rw [ih, mul_zero]
        have := (hno0 (i - k - 1) (by rwa [show i - k - 1 + 1 = i - k by omega])).1
        rwa [show i - ((k + 1 : ℕ) : ℤ) = i - k - 1 by omega]
    obtain ⟨_, huL⟩ := tail_left_tendsto ht
    have hzero : Tendsto (fun n : ℕ => u (-(n : ℤ) - 1)) atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (i.natAbs + 1)] with n hn
      have := hall (i + (n : ℤ) + 1).toNat
      rw [show i - ((i + (n : ℤ) + 1).toNat : ℤ) = -(n : ℤ) - 1 by omega] at this
      exact this.symm
    have := tendsto_nhds_unique huL hzero
    exact hVal_pos.ne' this
  obtain ⟨_, huL⟩ := tail_left_tendsto ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp huL hVal hVal_pos
  have hposN : 0 < u (-(N : ℤ) - 1) := by
    have := hN N le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith
  have hpos_all : ∀ k : ℕ, 0 < u (-(N : ℤ) - 1 + k) := by
    intro k; induction k with
    | zero => simpa using hposN
    | succ k ih =>
      have hp' := lt_of_not_ge (hno_nonpos (-(N : ℤ) - 1 + k))
      have : 0 < u (-(N : ℤ) - 1 + k + 1) := by nlinarith only [ih, hp']
      rwa [show -(N : ℤ) - 1 + ((k + 1 : ℕ) : ℤ) = -(N : ℤ) - 1 + k + 1 by omega]
  have hpos_back : ∀ k : ℕ, 0 < u (-(N : ℤ) - 1 - k) := by
    intro k; induction k with
    | zero => simpa using hposN
    | succ k ih =>
      have hp' := lt_of_not_ge (hno_nonpos (-(N : ℤ) - 1 - k - 1))
      rw [show -(N : ℤ) - 1 - k - 1 + 1 = -(N : ℤ) - 1 - k by omega] at hp'
      have : 0 < u (-(N : ℤ) - 1 - k - 1) := by nlinarith only [ih, hp']
      rwa [show -(N : ℤ) - 1 - ((k + 1 : ℕ) : ℤ) = -(N : ℤ) - 1 - k - 1 by omega]
  intro i
  by_cases h : -(N : ℤ) - 1 ≤ i
  · have := hpos_all (i - (-(N : ℤ) - 1)).toNat
    rwa [show -(N : ℤ) - 1 + ((i - (-(N : ℤ) - 1)).toNat : ℤ) = i by omega] at this
  · have := hpos_back (-(N : ℤ) - 1 - i).toNat
    rwa [show -(N : ℤ) - 1 - ((-(N : ℤ) - 1 - i).toNat : ℤ) = i by omega] at this

lemma wetting_window (x u : ℕ → ℤ → ℝ) (e : ℕ → ℝ) (ho : ∀ n, Odd (x n) (u n) (e n))
    (he : Tendsto e atTop (nhds (2 * sigma))) (m : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ a : ℤ, ∀ j : ℕ, j ≤ m →
      |u n (a + (j : ℤ))| < η ∧ |gap (x n) (a + (j : ℤ)) - 1| < η := by
  have hlip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 68 / 100 → rr a - rr b ≤ b - a := by
    intro a b ha hab hb
    have ha1 : |a| ≤ 1 := by rw [abs_of_nonneg ha]; linarith
    have hb1 : |b| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hsm : rr a + rr b ≥ 14 / 10 := by
      have hra : 71 / 100 ≤ rr a := by nlinarith only [rr_nonneg a, rr_sq ha1, ha, hab, hb]
      have hrb : 71 / 100 ≤ rr b := by nlinarith only [rr_nonneg b, rr_sq hb1, ha, hab, hb]
      linarith
    have hp2 : (rr a - rr b) * (rr a + rr b) = (b - a) * (a + b) := by nlinarith only [rr_sq ha1, rr_sq hb1]
    nlinarith only [hsm, hp2, ha, hab, hb]
  -- One-step helper: from a DS chain `(z, w)` with right tail `(1/2, -hVal)`, left tail `(1, 0)`,
  -- small `|w 0|`, and `ew - sigma` small, bound `|w 1|`, `|gap z 0 - 1|`, and produce the
  -- shifted DS chain `(z_new, w_new)` starting at `1` with small excess energy.
  have hds_one : ∀ (z w : ℤ → ℝ) (ew : ℝ), Price z w ew → Tail z w 1 0 (1 / 2) (-hVal) →
      ew ≤ sigma + 1 / 1000 → |w 0| ≤ 1 / 1000 →
      w 1 ^ 2 / 100000 ≤ ew - sigma + (3 / 8) * |w 0| ∧
      ∃ z' w' ew', Price z' w' ew' ∧ Tail z' w' 1 0 (1 / 2) (-hVal) ∧
        (∀ t : ℤ, 0 ≤ t → z' t = z (t + 1) ∧ w' t = w (t + 1)) ∧
        ew' ≤ ew - (3 / 8) * (gap z 0 - 1) ∧
        ew' ≤ ew + (3 / 8) * (|w 0| + |w 1|) := by
    intro z w ew hp ht hew hw0s
    have hcap : ∀ t, |w t| ≤ 614 / 1000 := by
      intro t; by_contra hgt; push Not at hgt
      have hdrop : 1 / 1000 < w t ^ 2 - 3 / 8 := by
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 2 ≠ 0)
        rw [sq_abs] at this; linarith
      have ht' : Tail (fun s => -delX z t (-s)) (fun s => delU w t (-s)) (1 / 2) hVal 1 0 := by
        simpa only [zero_sub, neg_neg] using tail_rev (tail_del ht t) 0
      have hp' : Price (fun s => -delX z t (-s)) (fun s => delU w t (-s)) (ew - (w t ^ 2 - 3 / 8)) := by
        simpa only [zero_sub] using price_rev (price_del hp t) 0
      have hsig : sigma ≤ ew - (w t ^ 2 - 3 / 8) := csInf_le ds_bddBelow ⟨_, _, hp', ht'⟩
      linarith
    let zr : ℤ → ℝ := fun t => -z (-t)
    let wr : ℤ → ℝ := fun t => w (-t)
    have hpr : Price zr wr ew := by simpa only [zero_sub] using price_rev hp 0
    have htr : Tail zr wr (1 / 2) (-hVal) 1 0 := by simpa only [zero_sub] using tail_rev ht 0
    have hm1 := q3_left_margin hpr htr (by rw [abs_neg, abs_of_pos hVal_pos]) (Or.inl ⟨rfl, rfl⟩)
      (by simpa using fun t => hcap (-t)) (by simp; linarith) (-1) (Or.inl rfl)
    obtain ⟨eL, heL, _, hL_lb⟩ := cut_single_lb hpr htr (by rw [abs_neg, abs_of_pos hVal_pos]) (Or.inl ⟨rfl, rfl⟩)
      (fun t => (hcap (-t)).trans (by norm_num)) (-1) hm1
    have hwr1 : wr (-1) = w 1 := by dsimp [wr]
    rw [hwr1] at hL_lb
    obtain ⟨eL0, eR0, heL0, heR0, hsum0⟩ := exists_left_right_price hpr 0
    have heL_add : eL + edgeR zr wr (-1) = eL0 := by
      have hc := heL.add_const (edgeR zr wr (-1))
      have hc' : Tendsto (fun p : ℕ => ∑ t ∈ Finset.Ico (-(p : ℤ)) 0, edgeR zr wr t)
          atTop (nhds (eL + edgeR zr wr (-1))) := by
        refine hc.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with p hp_ge
        simpa using (sum_Ico_int_succ_top (f := edgeR zr wr) (by omega : -(p : ℤ) ≤ -1)).symm
      exact tendsto_nhds_unique hc' heL0
    have hR0_nn : 0 ≤ eR0 + w 0 ^ 2 / 2 := by
      have hz_t : Tendsto (fun p : ℕ => ∑ t ∈ Finset.Ico (-(p : ℤ)) 0, edgeR z w t) atTop (nhds eR0) := by
        have hsum_eq : ∀ p : ℕ, ∑ t ∈ Finset.Ico (-(p : ℤ)) 0, edgeR z w t =
            ∑ t ∈ Finset.Ico 0 (p : ℤ), edgeR zr wr t := by
          intro p; refine Finset.sum_bij (fun t _ => -t - 1) ?_ ?_ ?_ ?_
          · intro t ht'; simp only [Finset.mem_Ico] at ht' ⊢; omega
          · intro a _ b _ h; omega
          · intro s hs; simp only [Finset.mem_Ico] at hs; exact ⟨-s - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro t _; dsimp [edgeR, gap, zr, wr]; rw [show -(-t - 1) = t + 1 by omega, show -(-t - 1 + 1) = t by omega]; ring
        simp_rw [hsum_eq]; exact heR0
      have hp_l := exists_price_patchRX_eq hp.1 0 (g0 := 1) (by norm_num)
        (fun j hj => by have h1 := hard_mono hp.1 hj.le; nlinarith only [h1, sq_nonneg (w j)])
        (by rw [rr]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (w 0)])) hz_t
      simp only [sub_self, mul_zero, add_zero] at hp_l
      exact price_nonneg_of_tail hp_l (tail_patchRX ht 0 1) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    have hgap0_eq : edgeR zr wr (-1) = (3 : ℝ) / 8 * (gap z 0 - 1) + (w 0 ^ 2 + w 1 ^ 2) / 2 := by
      have hg0 : gap zr (-1) = gap z 0 := by unfold gap; dsimp [zr]; ring
      unfold edgeR; rw [hg0, hwr1, show (-1 : ℤ) + 1 = 0 by omega, show wr 0 = w 0 from rfl]; ring
    have hg_lb : rr (|w 0| + |w 1|) ≤ gap z 0 := by
      have ha := hard_adj hp.1 0
      have hsq : (w 0 + w 1) ^ 2 ≤ (|w 0| + |w 1|) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (w 0) (w 1)) 2
        rwa [sq_abs] at this
      rw [rr, ← Real.sqrt_sq (hp.1.1 0)]; exact Real.sqrt_le_sqrt (by rw [zero_add] at ha; linarith)
    have hrr_sum_lb : 1 - (|w 0| + |w 1|) ≤ rr (|w 0| + |w 1|) := by
      by_cases hsum : |w 0| + |w 1| ≤ 1
      · have hs' := rr_sq (show |(|w 0| + |w 1|)| ≤ 1 by rw [abs_of_nonneg (by positivity)]; exact hsum)
        nlinarith only [rr_nonneg (|w 0| + |w 1|), hs', hsum, abs_nonneg (w 0), abs_nonneg (w 1)]
      · linarith [rr_nonneg (|w 0| + |w 1|)]
    have hrr_diff : rr |w 1| - rr (|w 0| + |w 1|) ≤ |w 0| := by
      have h68 : |w 0| + |w 1| ≤ 68 / 100 := by linarith [hcap 1]
      have := hlip |w 1| (|w 0| + |w 1|) (abs_nonneg _) (by linarith [abs_nonneg (w 0)]) h68
      linarith
    have hsq1 : w 1 ^ 2 / 100000 ≤ ew - sigma + (3 / 8) * |w 0| := by
      rw [rr_abs (w 1)] at hrr_diff; linarith
    refine ⟨hsq1, ?_⟩
    -- Shift `(zr, wr)` patched on right at `-1` with `g0 = 1`!
    let zs : ℤ → ℝ := fun t => -patchRX zr (-1) 1 (-t - 1)
    let ws : ℤ → ℝ := fun t => patchRU wr (-1) (-t - 1)
    have hp_p := exists_price_patchRX_eq hpr.1 (-1) (g0 := 1) (by norm_num)
      (fun j hj => by have h1 := hard_mono hpr.1 hj.le; nlinarith only [h1, sq_nonneg (wr j)])
      (by rw [rr]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (wr (-1))])) heL
    simp only [sub_self, mul_zero, add_zero, hwr1] at hp_p
    have hp_s : Price zs ws (eL + w 1 ^ 2 / 2) := by
      have h1 := price_rev hp_p (-1)
      simpa only [zs, ws, show ∀ t : ℤ, -1 - t = -t - 1 by intro t; omega] using h1
    have ht_s : Tail zs ws 1 0 (1 / 2) (-hVal) := by
      have h1 := tail_rev (tail_patchRX htr (-1) 1) (-1)
      simpa only [zs, ws, show ∀ t : ℤ, -1 - t = -t - 1 by intro t; omega] using h1
    have hshift : ∀ t : ℤ, 0 ≤ t → zs t = z (t + 1) ∧ ws t = w (t + 1) := by
      intro t ht0
      have hle : -t - 1 ≤ -1 := by omega
      refine ⟨?_, ?_⟩
      · dsimp [zs, patchRX]; rw [ite_eq_left hle]; dsimp [zr]; rw [neg_neg, show -(-t - 1) = t + 1 by omega]
      · dsimp [ws, patchRU]; rw [ite_eq_left hle]; dsimp [wr]; congr 1; omega
    have hew'_gap : eL + w 1 ^ 2 / 2 ≤ ew - (3 / 8) * (gap z 0 - 1) := by linarith
    have hew' : eL + w 1 ^ 2 / 2 ≤ ew + (3 / 8) * (|w 0| + |w 1|) := by linarith
    exact ⟨zs, ws, eL + w 1 ^ 2 / 2, hp_s, ht_s, hshift, hew'_gap, hew'⟩
  -- Induction on `k`!
  have hds_step : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (z w : ℤ → ℝ) (ew : ℝ), Price z w ew → Tail z w 1 0 (1 / 2) (-hVal) →
      ew ≤ sigma + δ → |w 0| < δ →
      ∀ j : ℕ, j ≤ k → |w (j : ℤ)| < ε ∧ |gap z (j : ℤ) - 1| < ε := by
    intro k; induction k with
    | zero =>
      intro ε hε
      set δ := min (min (1 / 1000) (ε / 100)) (ε ^ 2 / 10000000)
      have hδ : 0 < δ := lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
      refine ⟨δ, hδ, fun z w ew hp ht hew hw0 j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      have hδ1 : δ ≤ 1 / 1000 := (min_le_left _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ ε / 100 := (min_le_left _ _).trans (min_le_right _ _)
      have hδ3 : δ ≤ ε ^ 2 / 10000000 := min_le_right _ _
      obtain ⟨hsq1, z', w', ew', hp', ht', hsh', hew'_g, hew'⟩ := hds_one z w ew hp ht (by linarith) (by linarith)
      have hw1_lt : |w 1| < ε / 5 := by
        have h1 : w 1 ^ 2 < (ε / 5) ^ 2 := by nlinarith only [hsq1, hew, hw0, hδ3, hε]
        nlinarith only [h1, sq_abs (w 1), abs_nonneg (w 1), hε]
      have hg_lo : 1 - ε < gap z 0 := by
        have ha := hard_adj hp.1 0
        have hsq : (w 0 + w 1) ^ 2 ≤ (|w 0| + |w 1|) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (w 0) (w 1)) 2
          rwa [sq_abs] at this
        have h1 : rr (|w 0| + |w 1|) ≤ gap z 0 := by
          rw [rr, ← Real.sqrt_sq (hp.1.1 0)]; exact Real.sqrt_le_sqrt (by rw [zero_add] at ha; linarith)
        have h2 : 1 - (|w 0| + |w 1|) ≤ rr (|w 0| + |w 1|) := by
          by_cases hsum : |w 0| + |w 1| ≤ 1
          · have hs' := rr_sq (show |(|w 0| + |w 1|)| ≤ 1 by rw [abs_of_nonneg (by positivity)]; exact hsum)
            nlinarith only [rr_nonneg (|w 0| + |w 1|), hs', hsum, abs_nonneg (w 0), abs_nonneg (w 1)]
          · linarith [rr_nonneg (|w 0| + |w 1|)]
        linarith
      have hg_hi : gap z 0 < 1 + ε := by
        have hpos_s : 0 ≤ ew' - sigma := by
          have hs : sigma ≤ ew' := csInf_le ds_bddBelow ⟨fun t => -z' (-t), fun t => -w' (-t),
            by simpa only [zero_sub] using price_neg_u (price_rev hp' 0),
            by simpa only [zero_sub, neg_zero, neg_neg] using tail_neg_u (tail_rev ht' 0)⟩
          linarith
        linarith
      simp only [Nat.cast_zero]
      exact ⟨by linarith, by rw [abs_lt]; constructor <;> linarith⟩
    | succ k ih =>
      intro ε hε
      obtain ⟨δ_ih, hδ_ih, hih⟩ := ih ε hε
      set δ := min (min (1 / 1000) (ε / 100)) (min (δ_ih / 4) (min (ε ^ 2 / 10000000) (δ_ih ^ 2 / 10000000)))
      have hδ : 0 < δ := lt_min (lt_min (by norm_num) (by linarith))
        (lt_min (by linarith) (lt_min (by positivity) (by positivity)))
      have hδ1 : δ ≤ 1 / 1000 := (min_le_left _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ ε / 100 := (min_le_left _ _).trans (min_le_right _ _)
      have hδ3 : δ ≤ δ_ih / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ4 : δ ≤ ε ^ 2 / 10000000 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      have hδ5 : δ ≤ δ_ih ^ 2 / 10000000 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      refine ⟨δ, hδ, fun z w ew hp ht hew hw0 j hj => ?_⟩
      obtain ⟨hsq1, z', w', ew', hp', ht', hsh', hew'_g, hew'⟩ := hds_one z w ew hp ht (by linarith) (by linarith)
      have hw1_ih : |w 1| < δ_ih / 5 := by
        have h1 : w 1 ^ 2 < (δ_ih / 5) ^ 2 := by nlinarith only [hsq1, hew, hw0, hδ5, hδ_ih]
        nlinarith only [h1, sq_abs (w 1), abs_nonneg (w 1), hδ_ih]
      have hw1_e : |w 1| < ε / 5 := by
        have h1 : w 1 ^ 2 < (ε / 5) ^ 2 := by nlinarith only [hsq1, hew, hw0, hδ4, hε]
        nlinarith only [h1, sq_abs (w 1), abs_nonneg (w 1), hε]
      cases j with
      | zero =>
        have hg_lo : 1 - ε < gap z 0 := by
          have ha := hard_adj hp.1 0
          have hsq : (w 0 + w 1) ^ 2 ≤ (|w 0| + |w 1|) ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (w 0) (w 1)) 2
            rwa [sq_abs] at this
          have h1 : rr (|w 0| + |w 1|) ≤ gap z 0 := by
            rw [rr, ← Real.sqrt_sq (hp.1.1 0)]; exact Real.sqrt_le_sqrt (by rw [zero_add] at ha; linarith)
          have h2 : 1 - (|w 0| + |w 1|) ≤ rr (|w 0| + |w 1|) := by
            by_cases hsum : |w 0| + |w 1| ≤ 1
            · have hs' := rr_sq (show |(|w 0| + |w 1|)| ≤ 1 by rw [abs_of_nonneg (by positivity)]; exact hsum)
              nlinarith only [rr_nonneg (|w 0| + |w 1|), hs', hsum, abs_nonneg (w 0), abs_nonneg (w 1)]
            · linarith [rr_nonneg (|w 0| + |w 1|)]
          linarith
        have hg_hi : gap z 0 < 1 + ε := by
          have hpos_s : 0 ≤ ew' - sigma := by
            have hs : sigma ≤ ew' := csInf_le ds_bddBelow ⟨fun t => -z' (-t), fun t => -w' (-t),
              by simpa only [zero_sub] using price_neg_u (price_rev hp' 0),
              by simpa only [zero_sub, neg_zero, neg_neg] using tail_neg_u (tail_rev ht' 0)⟩
            linarith
          linarith
        simp only [Nat.cast_zero]
        exact ⟨by linarith, by rw [abs_lt]; constructor <;> linarith⟩
      | succ j' =>
        have hres := hih z' w' ew' hp' ht' (by linarith) (by rw [(hsh' 0 le_rfl).2, zero_add]; linarith) j' (by omega)
        have hgap_eq : gap z' (j' : ℤ) = gap z ((j' + 1 : ℕ) : ℤ) := by
          unfold gap; rw [(hsh' (j' : ℤ) (by omega)).1, (hsh' ((j' : ℤ) + 1) (by omega)).1]
          rw [show (j' : ℤ) + 1 + 1 = ((j' + 1 : ℕ) : ℤ) + 1 by omega,
            show (j' : ℤ) + 1 = ((j' + 1 : ℕ) : ℤ) by omega]
        have hw_eq : w' (j' : ℤ) = w ((j' + 1 : ℕ) : ℤ) := by
          rw [(hsh' (j' : ℤ) (by omega)).2, show (j' : ℤ) + 1 = ((j' + 1 : ℕ) : ℤ) by omega]
        rwa [hw_eq, hgap_eq] at hres
  obtain ⟨δ, hδ, hds⟩ := hds_step m η hη
  set τ := min (min δ (1 / 1000)) (δ ^ 2 / 10000000)
  have hτ : 0 < τ := lt_min (lt_min hδ (by norm_num)) (by positivity)
  have hτ1 : τ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hτ2 : τ ≤ 1 / 1000 := (min_le_left _ _).trans (min_le_right _ _)
  have hτ3 : τ ≤ δ ^ 2 / 10000000 := min_le_right _ _
  have hev := he.eventually (gt_mem_nhds (by linarith : 2 * sigma < 2 * sigma + τ / 4))
  filter_upwards [hev] with n hn
  have hle : e n ≤ 2 * sigma + 1 / 1000 := by linarith
  have hcap := cap_of_odd_le_2sigma_add_tau (ho n).1 (ho n).2 (abs_of_pos hVal_pos)
    (by rw [abs_neg, abs_of_pos hVal_pos]) hle
  obtain ⟨_, huL⟩ := tail_left_tendsto (ho n).2
  obtain ⟨_, huR⟩ := tail_right_tendsto (ho n).2
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp huL hVal hVal_pos
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp huR hVal hVal_pos
  have hpos : 0 < u n (-(N1 : ℤ) - 1) := by have := hN1 N1 le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith
  have hneg : u n (N2 : ℤ) < 0 := by have := hN2 N2 le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith
  have hex : ∃ i : ℤ, u n i * u n (i + 1) ≤ 0 := by
    by_contra hnone; push Not at hnone
    have hall : ∀ k : ℕ, 0 < u n (-(N1 : ℤ) - 1 + k) := by
      intro k; induction k with
      | zero => simpa using hpos
      | succ k ih =>
        have hp' := hnone (-(N1 : ℤ) - 1 + k)
        have : 0 < u n (-(N1 : ℤ) - 1 + k + 1) := by nlinarith only [ih, hp']
        rwa [show -(N1 : ℤ) - 1 + ((k + 1 : ℕ) : ℤ) = -(N1 : ℤ) - 1 + k + 1 by omega]
    have := hall (N1 + N2 + 1)
    rw [show -(N1 : ℤ) - 1 + ((N1 + N2 + 1 : ℕ) : ℤ) = (N2 : ℤ) by omega] at this
    linarith
  obtain ⟨i, hi⟩ := hex
  have hcut := cut_same_sign_edge_lb (ho n).1 (ho n).2 (abs_of_pos hVal_pos)
    (by rw [abs_neg, abs_of_pos hVal_pos]) hcap hle i hi
  have hnn_cut : 0 ≤ gap (x n) i - rr (|u n i| - |u n (i + 1)|) + |u n i| * |u n (i + 1)| := by
    have ha := hard_adj (ho n).1.1 i
    have heu : (|u n i| - |u n (i + 1)|) ^ 2 = (u n i + u n (i + 1)) ^ 2 := by
      rcases le_or_gt (u n i) 0 with hn' | hp'
      · rcases eq_or_lt_of_le hn' with hz | hlt
        · rw [hz] at hi ⊢; simp
        · rw [abs_of_neg hlt, abs_of_nonneg (by nlinarith only [hlt, hi] : 0 ≤ u n (i + 1))]; ring
      · rw [abs_of_pos hp', abs_of_nonpos (by nlinarith only [hp', hi] : u n (i + 1) ≤ 0)]; ring
    have hg : rr (|u n i| - |u n (i + 1)|) ≤ gap (x n) i := by
      rw [rr, ← Real.sqrt_sq ((ho n).1.1.1 i)]; exact Real.sqrt_le_sqrt (by linarith)
    nlinarith only [hg, abs_nonneg (u n i), abs_nonneg (u n (i + 1))]
  have hui_lt : |u n i| < δ / 5 := by
    have h1 : u n i ^ 2 < (δ / 5) ^ 2 := by nlinarith only [hcut, hnn_cut, hn, hτ3, hδ, sq_nonneg (u n (i + 1))]
    nlinarith only [h1, sq_abs (u n i), abs_nonneg (u n i), hδ]
  have hui1_lt : |u n (i + 1)| < δ / 5 := by
    have h1 : u n (i + 1) ^ 2 < (δ / 5) ^ 2 := by nlinarith only [hcut, hnn_cut, hn, hτ3, hδ, sq_nonneg (u n i)]
    nlinarith only [h1, sq_abs (u n (i + 1)), abs_nonneg (u n (i + 1)), hδ]
  -- Cut left and right at `i` / `i + 1` with `g0 = 1`.
  obtain ⟨eL0, eR0, heL0, _, hsum0⟩ := exists_left_right_price (ho n).1 i
  obtain ⟨eL1, eR1, heL1, heR1, hsum1⟩ := exists_left_right_price (ho n).1 (i + 1)
  have hL_add : eL0 + edgeR (x n) (u n) i = eL1 := by
    have hc := heL0.add_const (edgeR (x n) (u n) i)
    have hc' : Tendsto (fun p : ℕ => ∑ t ∈ Finset.Ico (-(p : ℤ)) (i + 1), edgeR (x n) (u n) t)
        atTop (nhds (eL0 + edgeR (x n) (u n) i)) := by
      refine hc.congr' ?_
      filter_upwards [eventually_ge_atTop (i.natAbs + 1)] with p hp_ge
      exact (sum_Ico_int_succ_top (by omega : -(p : ℤ) ≤ i)).symm
    exact tendsto_nhds_unique hc' heL1
  have hL_sig : sigma ≤ eL0 + u n i ^ 2 / 2 := by
    have hpL := exists_price_patchRX_eq (ho n).1.1 i (g0 := 1) (by norm_num)
      (fun j hj => by have h1 := hard_mono (ho n).1.1 hj.le; nlinarith only [h1, sq_nonneg (u n j)])
      (by rw [rr]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (u n i)])) heL0
    simp only [sub_self, mul_zero, add_zero] at hpL
    exact csInf_le ds_bddBelow ⟨_, _, hpL, tail_patchRX (ho n).2 i 1⟩
  let xr : ℤ → ℝ := fun t => -x n (-t)
  let ur : ℤ → ℝ := fun t => u n (-t)
  have hpr : Price xr ur (e n) := by simpa only [zero_sub] using price_rev (ho n).1 0
  have htr : Tail xr ur (1 / 2) (-hVal) (1 / 2) hVal := by simpa only [zero_sub] using tail_rev (ho n).2 0
  have heRr : Tendsto (fun p : ℕ => ∑ t ∈ Finset.Ico (-(p : ℤ)) (-(i + 1)), edgeR xr ur t) atTop (nhds eR1) := by
    have hsum_eq : ∀ p : ℕ, ∑ t ∈ Finset.Ico (-(p : ℤ)) (-(i + 1)), edgeR xr ur t =
        ∑ t ∈ Finset.Ico (i + 1) (p : ℤ), edgeR (x n) (u n) t := by
      intro p; refine Finset.sum_bij (fun t _ => -t - 1) ?_ ?_ ?_ ?_
      · intro t ht'; simp only [Finset.mem_Ico] at ht' ⊢; omega
      · intro a _ b _ h; omega
      · intro s hs; simp only [Finset.mem_Ico] at hs; exact ⟨-s - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro t _; have := edgeR_rev (x n) (u n) 0 t; simpa only [zero_sub] using this
    simp_rw [hsum_eq]; exact heR1
  have hp_rpatch := exists_price_patchRX_eq hpr.1 (-(i + 1)) (g0 := 1) (by norm_num)
    (fun j hj => by have h1 := hard_mono hpr.1 hj.le; nlinarith only [h1, sq_nonneg (ur j)])
    (by rw [rr]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (ur (-(i + 1)))])) heRr
  simp only [sub_self, mul_zero, add_zero, show ur (-(i + 1)) = u n (i + 1) by dsimp [ur]; congr 1; omega] at hp_rpatch
  let zR : ℤ → ℝ := fun t => -patchRX xr (-(i + 1)) 1 (-(i + 1) - t)
  let wR : ℤ → ℝ := fun t => patchRU ur (-(i + 1)) (-(i + 1) - t)
  have hpR : Price zR wR (eR1 + u n (i + 1) ^ 2 / 2) := price_rev hp_rpatch (-(i + 1))
  have htR : Tail zR wR 1 0 (1 / 2) (-hVal) := tail_rev (tail_patchRX htr (-(i + 1)) 1) (-(i + 1))
  have hshR : ∀ t : ℤ, 0 ≤ t → zR t = x n (t + (i + 1)) ∧ wR t = u n (t + (i + 1)) := by
    intro t ht0
    have hle : -(i + 1) - t ≤ -(i + 1) := by omega
    refine ⟨?_, ?_⟩
    · dsimp [zR, patchRX]; rw [ite_eq_left hle]; dsimp [xr]; rw [neg_neg]; congr 1; omega
    · dsimp [wR, patchRU]; rw [ite_eq_left hle]; dsimp [ur]; congr 1; omega
  have hg_lo : 1 - (|u n i| + |u n (i + 1)|) ≤ gap (x n) i := by
    have ha := hard_adj (ho n).1.1 i
    have hsq : (u n i + u n (i + 1)) ^ 2 ≤ (|u n i| + |u n (i + 1)|) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (u n i) (u n (i + 1))) 2
      rwa [sq_abs] at this
    have hg : rr (|u n i| + |u n (i + 1)|) ≤ gap (x n) i := by
      rw [rr, ← Real.sqrt_sq ((ho n).1.1.1 i)]; exact Real.sqrt_le_sqrt (by linarith)
    have h2 : 1 - (|u n i| + |u n (i + 1)|) ≤ rr (|u n i| + |u n (i + 1)|) := by
      by_cases hsum : |u n i| + |u n (i + 1)| ≤ 1
      · have hs' := rr_sq (show |(|u n i| + |u n (i + 1)|)| ≤ 1 by rw [abs_of_nonneg (by positivity)]; exact hsum)
        nlinarith only [rr_nonneg (|u n i| + |u n (i + 1)|), hs', hsum, abs_nonneg (u n i), abs_nonneg (u n (i + 1))]
      · linarith [rr_nonneg (|u n i| + |u n (i + 1)|)]
    linarith
  have hR_ub : eR1 + u n (i + 1) ^ 2 / 2 ≤ sigma + δ := by
    unfold edgeR at hL_add; linarith
  have hwR0 : |wR 0| < δ := by rw [(hshR 0 le_rfl).2]; simp; linarith
  refine ⟨i + 1, fun j hj => ?_⟩
  have hres := hds zR wR (eR1 + u n (i + 1) ^ 2 / 2) hpR htR hR_ub hwR0 j hj
  have hweq : wR (j : ℤ) = u n ((i + 1) + (j : ℤ)) := by
    rw [(hshR (j : ℤ) (by omega)).2]; congr 1; omega
  have hgeq : gap zR (j : ℤ) = gap (x n) ((i + 1) + (j : ℤ)) := by
    unfold gap; rw [(hshR (j : ℤ) (by omega)).1, (hshR ((j : ℤ) + 1) (by omega)).1]
    rw [show (j : ℤ) + 1 + (i + 1) = (i + 1) + (j : ℤ) + 1 by omega,
      show (j : ℤ) + (i + 1) = (i + 1) + (j : ℤ) by omega]
  rwa [hweq, hgeq] at hres

end GeoHardJunction

