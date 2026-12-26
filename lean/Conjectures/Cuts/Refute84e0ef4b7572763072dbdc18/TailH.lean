import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.TailBuild

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical

set_option maxHeartbeats 600000 in
lemma norm_log_one_sub_le_two_mul {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 - z)‖ ≤ 2 * ‖z‖ := by
  have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - (t : ℂ) * z ∈ Complex.slitPlane := fun t ht => by
    left
    have hre : ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
    have hnorm : ‖(t : ℂ) * z‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg z]
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Complex.log (1 - (u : ℂ) * z)) (-z / (1 - (t : ℂ) * z)) t := fun t ht => by
    have h1 : HasDerivAt (fun u : ℝ => (1 : ℂ) - (u : ℂ) * z) (-z) t := by
      have hu : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      exact ((hasDerivAt_const t (1 : ℂ)).sub (hu.mul_const z)).congr_deriv (by ring)
    have hcomp := (Complex.hasDerivAt_log (hslit t ht)).scomp t h1
    rw [show (-z) • (1 - (t : ℂ) * z)⁻¹ = -z / (1 - (t : ℂ) * z) by
      simp only [smul_eq_mul]; ring] at hcomp
    exact hcomp
  have hcont : ContinuousOn (fun u : ℝ => Complex.log (1 - (u : ℂ) * z)) (Set.Icc 0 1) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖-z / (1 - (t : ℂ) * z)‖ ≤ 2 * ‖z‖ := fun t ht => by
    rw [norm_div, norm_neg]
    have hden : 1 / 2 ≤ ‖1 - (t : ℂ) * z‖ := by
      have hnorm : ‖(t : ℂ) * z‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        nlinarith [ht.2, norm_nonneg z]
      have := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
      simp only [norm_one] at this; linarith
    calc ‖z‖ / ‖1 - (t : ℂ) * z‖ ≤ ‖z‖ / (1 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg z) (by norm_num) hden
      _ = 2 * ‖z‖ := by ring
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => Complex.log (1 - (u : ℂ) * z))
    (f' := fun t : ℝ => -z / (1 - (t : ℂ) * z))
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbd
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero,
    Complex.log_one, Real.norm_eq_abs, abs_one, mul_one] at hmv
  exact hmv

lemma tailProd_mono_step (m : ℕ → ℕ) (K n : ℕ) :
    tailProd m K n ≤ tailProd m (K + 1) n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [tailProd]
  · have hsucc : tailProd m (K + 1) = tailProd m K * geoAF (m K) := by
      unfold tailProd; exact Finset.prod_range_succ _ K
    rw [hsucc, ArithmeticFunction.mul_apply]
    have hmem : (n, 1) ∈ n.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hn0⟩
    have hnn : ∀ x ∈ n.divisorsAntidiagonal, 0 ≤ tailProd m K x.1 * geoAF (m K) x.2 := fun x _ =>
      mul_nonneg (tailProd_nonneg m K x.1) (by rw [geoAF_apply]; split_ifs <;> norm_num)
    have hval : tailProd m K n * geoAF (m K) 1 = tailProd m K n := by
      rw [geoAF_apply]; simp [show ∃ k : ℕ, m K ^ k = 1 from ⟨0, pow_zero _⟩]
    rw [← hval]
    exact Finset.single_le_sum hnn hmem

lemma tailProd_le_hTail {m : ℕ → ℕ} (hmono : ∀ j, m j < m (j + 1)) (hm0 : 1 ≤ m 0)
    (K n : ℕ) : tailProd m K n ≤ hTail m n := by
  have hm_mono : Monotone m := monotone_nat_of_le_succ fun j => (hmono j).le
  have hge : ∀ j : ℕ, j < m j := fun j => by
    induction j with
    | zero => omega
    | succ j ih => have := hmono j; omega
  have hstep : ∀ K1 K2 : ℕ, K1 ≤ K2 → tailProd m K1 n ≤ tailProd m K2 n := fun K1 K2 hle => by
    induction K2, hle using Nat.le_induction with
    | base => exact le_rfl
    | succ K _ ih => exact ih.trans (tailProd_mono_step m K n)
  rw [hTail_eq_tailProd hmono hm0 (K := max K n) (lt_of_lt_of_le (hge n) (hm_mono (le_max_right K n)))]
  exact hstep K (max K n) (le_max_left K n)

lemma hTail_summable_and_bound {m : ℕ → ℕ} {σ : ℝ} (hσ : 1 / 100 ≤ σ)
    (hm0 : 4 ≤ m 0) (hdouble : ∀ j, 2 * m j ≤ m (j + 1))
    (hsmall : (m 0 : ℝ) ^ (-σ) ≤ 1 / 2) :
    Summable (fun n : ℕ => hTail m n / (n : ℝ) ^ σ) ∧
    ∑' n : ℕ, hTail m n / (n : ℝ) ^ σ ≤ Real.exp (512 * (m 0 : ℝ) ^ (-σ)) := by
  have hm_ge : ∀ j, 4 ≤ m j := fun j => by
    induction j with
    | zero => exact hm0
    | succ j ih => have := hdouble j; omega
  have hm_mono : ∀ j, m j < m (j + 1) := fun j => by
    have := hm_ge j; have := hdouble j; omega
  have hm_pow : ∀ j : ℕ, (m 0 : ℝ) * (2 : ℝ) ^ j ≤ (m j : ℝ) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have hd : 2 * (m j : ℝ) ≤ (m (j + 1) : ℝ) := by exact_mod_cast hdouble j
      calc (m 0 : ℝ) * (2 : ℝ) ^ (j + 1) = 2 * ((m 0 : ℝ) * (2 : ℝ) ^ j) := by ring
        _ ≤ 2 * (m j : ℝ) := by linarith
        _ ≤ (m (j + 1) : ℝ) := hd
  have hsum_mj : Summable (fun j : ℕ => (m j : ℝ) ^ (-σ)) ∧
      ∑' j : ℕ, (m j : ℝ) ^ (-σ) ≤ 256 * (m 0 : ℝ) ^ (-σ) := by
    have hm0p : (0 : ℝ) < m 0 := by exact_mod_cast (by omega : 0 < m 0)
    let r : ℝ := (2 : ℝ) ^ (-(1:ℝ)/100)
    have hr0 : 0 ≤ r := by unfold r; positivity
    have hr1 : r ≤ 255 / 256 := by
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have he : (2 : ℝ) ^ (-(1:ℝ)/100) = (Real.exp (Real.log 2 / 100))⁻¹ := by
        rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.exp_neg]; congr 1; ring
      have hlb : 1 + 1 / 200 ≤ Real.exp (Real.log 2 / 100) :=
        (by linarith : 1 + 1 / 200 ≤ Real.log 2 / 100 + 1).trans (Real.add_one_le_exp _)
      change (2 : ℝ) ^ (-(1:ℝ)/100) ≤ 255 / 256
      rw [he]
      exact (inv_anti₀ (by norm_num) hlb).trans (by norm_num)
    have hterm : ∀ j : ℕ, (m j : ℝ) ^ (-σ) ≤ (m 0 : ℝ) ^ (-σ) * r ^ j := fun j => by
      have h1 : (m j : ℝ) ^ (-σ) ≤ ((m 0 : ℝ) * (2 : ℝ) ^ j) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (hm_pow j) (by linarith)
      refine h1.trans ?_
      rw [Real.mul_rpow hm0p.le (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) from (Real.rpow_natCast 2 j).symm,
        ← Real.rpow_mul (by norm_num)]
      have heq : r ^ j = (2 : ℝ) ^ ((j : ℝ) * (-(1:ℝ)/100)) := by
        unfold r; rw [← Real.rpow_natCast _ j, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    have hgeom : Summable (fun j : ℕ => (m 0 : ℝ) ^ (-σ) * r ^ j) :=
      (summable_geometric_of_lt_one hr0 (by linarith)).mul_left _
    have hs : Summable (fun j : ℕ => (m j : ℝ) ^ (-σ)) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hterm hgeom
    refine ⟨hs, ?_⟩
    calc ∑' j : ℕ, (m j : ℝ) ^ (-σ)
        ≤ ∑' j : ℕ, (m 0 : ℝ) ^ (-σ) * r ^ j := hs.tsum_le_tsum hterm hgeom
      _ = (m 0 : ℝ) ^ (-σ) * (1 - r)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith)]
      _ ≤ (m 0 : ℝ) ^ (-σ) * 256 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      _ = 256 * (m 0 : ℝ) ^ (-σ) := mul_comm _ _
  have hprod_le : ∀ K : ℕ, ∏ j ∈ Finset.range K, (1 - (m j : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp (512 * (m 0 : ℝ) ^ (-σ)) := fun K => by
    have hfac : ∀ j : ℕ, (1 - (m j : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (2 * (m j : ℝ) ^ (-σ)) := fun j => by
      have hm_le : (m 0 : ℝ) ≤ (m j : ℝ) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith [hm_pow j, show (0 : ℝ) ≤ m 0 by positivity]
      have hsm : (m j : ℝ) ^ (-σ) ≤ 1 / 2 :=
        (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < m 0)) hm_le (by linarith)).trans hsmall
      have hr0 : 0 ≤ (m j : ℝ) ^ (-σ) := by positivity
      have h1 : (1 - (m j : ℝ) ^ (-σ))⁻¹ ≤ 1 + 2 * (m j : ℝ) ^ (-σ) := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      exact h1.trans (by linarith [Real.add_one_le_exp (2 * (m j : ℝ) ^ (-σ))])
    calc ∏ j ∈ Finset.range K, (1 - (m j : ℝ) ^ (-σ))⁻¹
        ≤ ∏ j ∈ Finset.range K, Real.exp (2 * (m j : ℝ) ^ (-σ)) :=
          Finset.prod_le_prod₀ (fun j _ => by
            have hm1 : (1 : ℝ) < m j := by exact_mod_cast (by have := hm_ge j; omega : 1 < m j)
            have := Real.rpow_lt_one_of_one_lt_of_neg hm1 (by linarith : -σ < 0)
            exact inv_nonneg.mpr (by linarith)) (fun j _ => hfac j)
      _ = Real.exp (2 * ∑ j ∈ Finset.range K, (m j : ℝ) ^ (-σ)) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (2 * (256 * (m 0 : ℝ) ^ (-σ))) := by
          apply Real.exp_le_exp.mpr; apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact (hsum_mj.1.sum_le_tsum (Finset.range K) fun _ _ => by positivity).trans hsum_mj.2
      _ = Real.exp (512 * (m 0 : ℝ) ^ (-σ)) := by ring_nf
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range M, hTail m n / (n : ℝ) ^ σ ≤
      Real.exp (512 * (m 0 : ℝ) ^ (-σ)) := fun M => by
    have heq : ∑ n ∈ Finset.range M, hTail m n / (n : ℝ) ^ σ =
        ∑ n ∈ Finset.Icc 1 M, tailProd m M n / (n : ℝ) ^ σ -
        (if M = 0 then 0 else hTail m M / (M : ℝ) ^ σ) := by
      have h0 : hTail m 0 / ((0 : ℕ) : ℝ) ^ σ = 0 := by simp [hTail]
      cases M with
      | zero => simp
      | succ M =>
        have hs1 : ∑ n ∈ Finset.range (M + 1), hTail m n / (n : ℝ) ^ σ =
            ∑ n ∈ Finset.Icc 1 M, hTail m n / (n : ℝ) ^ σ := by
          have : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [this, Finset.sum_insert (by simp), h0, zero_add]
        have hs2 : ∑ n ∈ Finset.Icc 1 (M + 1), tailProd m (M + 1) n / (n : ℝ) ^ σ =
            (∑ n ∈ Finset.Icc 1 M, hTail m n / (n : ℝ) ^ σ) +
            hTail m (M + 1) / ((M + 1 : ℕ) : ℝ) ^ σ := by
          have : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hge : ∀ j : ℕ, j < m j := fun j => by
            induction j with
            | zero => omega
            | succ j ih => have := hm_mono j; omega
          rw [this, Finset.sum_insert (by simp), add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun n hn => ?_
            have hnle := (Finset.mem_Icc.mp hn).2
            have hm_m : Monotone m := monotone_nat_of_le_succ fun j => (hm_mono j).le
            rw [← hTail_eq_tailProd hm_mono (by omega) (lt_of_lt_of_le (hge n) (hm_m (by omega)))]
        simp only [Nat.succ_ne_zero, ↓reduceIte]; linarith
    have hnn_M : 0 ≤ (if M = 0 then (0 : ℝ) else hTail m M / (M : ℝ) ^ σ) := by
      split_ifs <;> [exact le_rfl; exact div_nonneg (hTail_nonneg m M) (by positivity)]
    have htp := tailProd_weighted_sum_le (m := m) (by linarith : 0 < σ) (fun j => by have := hm_ge j; omega) M M
    linarith [hprod_le M]
  have hsum : Summable (fun n : ℕ => hTail m n / (n : ℝ) ^ σ) :=
    summable_of_sum_range_le (fun n => div_nonneg (hTail_nonneg m n) (by positivity)) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

lemma LSeries_geoAF {m : ℕ} (hm : 2 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (fun n => (geoAF m n : ℂ)) s ∧
    LSeries (fun n => (geoAF m n : ℂ)) s = (1 - (m : ℂ) ^ (-s))⁻¹ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmnorm : ‖(m : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < m)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < m)) (by simp; linarith)
  have hinj : Function.Injective (fun k : ℕ => m ^ k) :=
    fun _ _ h => Nat.pow_right_injective (by omega : 1 < m) h
  have hhas : HasSum (fun k : ℕ => ((m : ℂ) ^ (-s)) ^ k) (1 - (m : ℂ) ^ (-s))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hmnorm
  have hpow_eq : ∀ k : ℕ, ((m ^ k : ℕ) : ℂ) ^ (-s) = ((m : ℂ) ^ (-s)) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_mul, pow_succ, ← ih]
      have h1 : (0 : ℝ) ≤ ((m ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      simpa [Complex.ofReal_natCast] using Complex.mul_cpow_ofReal_nonneg h1 h2 (-s)
  have hterm_eq : ∀ k : ℕ, LSeries.term (fun n => (geoAF m n : ℂ)) s (m ^ k) = ((m : ℂ) ^ (-s)) ^ k := fun k => by
    have hne : m ^ k ≠ 0 := pow_ne_zero k (by omega)
    rw [LSeries.term_of_ne_zero hne, geoAF_apply, if_pos ⟨hne, k, rfl⟩, Complex.ofReal_one, one_div,
      ← Complex.cpow_neg, hpow_eq]
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => m ^ k) → LSeries.term (fun n => (geoAF m n : ℂ)) s n = 0 := fun n hn => by
    by_cases hn0 : n = 0
    · subst hn0; simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn0, geoAF_apply, if_neg (by rintro ⟨_, k, hk⟩; exact hn ⟨k, hk⟩)]
      simp
  have hhas_all : HasSum (LSeries.term (fun n => (geoAF m n : ℂ)) s) (1 - (m : ℂ) ^ (-s))⁻¹ := by
    rw [← hinj.hasSum_iff hzero]
    exact hhas.congr_fun fun k => hterm_eq k
  exact ⟨hhas_all.summable, hhas_all.tsum_eq⟩

lemma LSeries_muAF {m : ℕ} (hm : 2 ≤ m) (s : ℂ) :
    LSeriesSummable (fun n => (muAF m n : ℂ)) s ∧
    LSeries (fun n => (muAF m n : ℂ)) s = 1 - (m : ℂ) ^ (-s) := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have hsupp : ∀ n : ℕ, n ∉ ({1, m} : Finset ℕ) → LSeries.term (fun n => (muAF m n : ℂ)) s n = 0 := fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    by_cases hn0 : n = 0
    · subst hn0; simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn0, muAF_apply m n hn0, if_neg hn.1, if_neg hn.2]; simp
  have hval : ∑ n ∈ ({1, m} : Finset ℕ), LSeries.term (fun n => (muAF m n : ℂ)) s n = 1 - (m : ℂ) ^ (-s) := by
    rw [Finset.sum_pair hm1.symm, LSeries.term_of_ne_zero one_ne_zero, LSeries.term_of_ne_zero hm0,
      muAF_apply m 1 one_ne_zero, muAF_apply m m hm0, ite_eq_left rfl, ite_eq_right hm1, ite_eq_left rfl]
    simp [Complex.cpow_neg]; ring
  exact ⟨summable_of_ne_finset_zero hsupp, (tsum_eq_sum hsupp).trans hval⟩

lemma LSeries_tailProd {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (K : ℕ) {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (fun n => (tailProd m K n : ℂ)) s ∧
    LSeries (fun n => (tailProd m K n : ℂ)) s = ∏ j ∈ Finset.range K, (1 - (m j : ℂ) ^ (-s))⁻¹ := by
  induction K with
  | zero =>
    have hsupp : ∀ n : ℕ, n ∉ ({1} : Finset ℕ) → LSeries.term (fun n => (tailProd m 0 n : ℂ)) s n = 0 := fun n hn => by
      simp only [Finset.mem_singleton] at hn
      by_cases hn0 : n = 0
      · subst hn0; simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn0]; change ((1 : ArithmeticFunction ℝ) n : ℂ) / _ = 0
        rw [ArithmeticFunction.one_apply_ne hn]; simp
    refine ⟨summable_of_ne_finset_zero hsupp, (tsum_eq_sum hsupp).trans ?_⟩
    have h1 : (tailProd m 0 1 : ℂ) = 1 := by change ((1 : ArithmeticFunction ℝ) 1 : ℂ) = 1; simp
    simp [LSeries.term_of_ne_zero one_ne_zero, h1]
  | succ K ih =>
    have hg := LSeries_geoAF (hm K) hs
    have hconv : LSeries.convolution (fun n => (tailProd m K n : ℂ)) (fun n => (geoAF (m K) n : ℂ)) =
        (fun n => (tailProd m (K + 1) n : ℂ)) := by
      ext n
      have hsucc : tailProd m (K + 1) = tailProd m K * geoAF (m K) := by
        unfold tailProd; exact Finset.prod_range_succ _ K
      rw [hsucc, ArithmeticFunction.mul_apply, LSeries.convolution_def]
      push_cast; rfl
    have hmul := LSeries_convolution' ih.1 hg.1
    have hsum_c : LSeriesSummable (fun n => (tailProd m (K + 1) n : ℂ)) s := by
      rw [← hconv]; exact ih.1.convolution hg.1
    exact ⟨hsum_c, by rw [← hconv, hmul, ih.2, hg.2, Finset.prod_range_succ]⟩

def H_tail (m : ℕ → ℕ) (s : ℂ) : ℂ :=
  Complex.exp (-∑' j : ℕ, Complex.log (1 - (m j : ℂ) ^ (-s)))

lemma H_tail_props {m : ℕ → ℕ} (hm0 : 4 ≤ m 0) (hdouble : ∀ j, 2 * m j ≤ m (j + 1))
    (hsmall : (m 0 : ℝ) ^ (-(1:ℝ)/100) ≤ 1 / 2) :
    (∀ s : ℂ, 1 / 100 < s.re →
      LSeriesSummable (fun n => (hTail m n : ℂ)) s ∧
      H_tail m s = LSeries (fun n => (hTail m n : ℂ)) s ∧
      AnalyticAt ℂ (H_tail m) s ∧
      H_tail m s ≠ 0 ∧
      ‖∑' j : ℕ, -Complex.log (1 - (m j : ℂ) ^ (-s))‖ ≤ 512 * (m 0 : ℝ) ^ (-(1:ℝ)/100)) ∧
    H_tail m 1 = (Real.exp (∑' j : ℕ, -Real.log (1 - 1 / (m j : ℝ))) : ℂ) := by
  have hm_ge : ∀ j, 4 ≤ m j := fun j => by
    induction j with
    | zero => exact hm0
    | succ j ih => have := hdouble j; omega
  have hm_mono : ∀ j, m j < m (j + 1) := fun j => by have := hm_ge j; have := hdouble j; omega
  have hm_pow : ∀ j : ℕ, (m 0 : ℝ) * (2 : ℝ) ^ j ≤ (m j : ℝ) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have hd : 2 * (m j : ℝ) ≤ (m (j + 1) : ℝ) := by exact_mod_cast hdouble j
      calc (m 0 : ℝ) * (2 : ℝ) ^ (j + 1) = 2 * ((m 0 : ℝ) * (2 : ℝ) ^ j) := by ring
        _ ≤ 2 * (m j : ℝ) := by linarith
        _ ≤ (m (j + 1) : ℝ) := hd
  have hsum_mj5 : Summable (fun j : ℕ => (m j : ℝ) ^ (-(1:ℝ)/100)) ∧
      ∑' j : ℕ, (m j : ℝ) ^ (-(1:ℝ)/100) ≤ 256 * (m 0 : ℝ) ^ (-(1:ℝ)/100) := by
    have hm0p : (0 : ℝ) < m 0 := by exact_mod_cast (by omega : 0 < m 0)
    let r : ℝ := (2 : ℝ) ^ (-(1:ℝ)/100)
    have hr0 : 0 ≤ r := by unfold r; positivity
    have hr1 : r ≤ 255 / 256 := by
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have he : (2 : ℝ) ^ (-(1:ℝ)/100) = (Real.exp (Real.log 2 / 100))⁻¹ := by
        rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.exp_neg]; congr 1; ring
      have hlb : 1 + 1 / 200 ≤ Real.exp (Real.log 2 / 100) :=
        (by linarith : 1 + 1 / 200 ≤ Real.log 2 / 100 + 1).trans (Real.add_one_le_exp _)
      change (2 : ℝ) ^ (-(1:ℝ)/100) ≤ 255 / 256
      rw [he]
      exact (inv_anti₀ (by norm_num) hlb).trans (by norm_num)
    have hterm : ∀ j : ℕ, (m j : ℝ) ^ (-(1:ℝ)/100) ≤ (m 0 : ℝ) ^ (-(1:ℝ)/100) * r ^ j := fun j => by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) (hm_pow j) (by norm_num)).trans ?_
      rw [Real.mul_rpow hm0p.le (by positivity)]
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
      rw [show (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) from (Real.rpow_natCast 2 j).symm,
        ← Real.rpow_mul (by norm_num)]
      unfold r; rw [← Real.rpow_natCast _ j, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hgeom : Summable (fun j : ℕ => (m 0 : ℝ) ^ (-(1:ℝ)/100) * r ^ j) :=
      (summable_geometric_of_lt_one hr0 (by linarith)).mul_left _
    have hs : Summable (fun j : ℕ => (m j : ℝ) ^ (-(1:ℝ)/100)) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hterm hgeom
    refine ⟨hs, (hs.tsum_le_tsum hterm hgeom).trans ?_⟩
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  have hlog_bd : ∀ s : ℂ, 1 / 100 ≤ s.re → ∀ j : ℕ,
      ‖-Complex.log (1 - (m j : ℂ) ^ (-s))‖ ≤ 2 * (m j : ℝ) ^ (-(1:ℝ)/100) := fun s hs j => by
    have hm1 : (1 : ℝ) < m j := by exact_mod_cast (by have := hm_ge j; omega : 1 < m j)
    have hle : (m 0 : ℝ) ≤ (m j : ℝ) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      nlinarith [hm_pow j, show (0 : ℝ) ≤ m 0 by positivity]
    have hnorm : ‖(m j : ℂ) ^ (-s)‖ ≤ (m j : ℝ) ^ (-(1:ℝ)/100) := by
      rw [Complex.norm_natCast_cpow_of_pos (by have := hm_ge j; omega : 0 < m j)]
      exact Real.rpow_le_rpow_of_exponent_le hm1.le (by simp; linarith)
    have hhalf : (m j : ℝ) ^ (-(1:ℝ)/100) ≤ 1 / 2 :=
      (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < m 0)) hle (by norm_num)).trans hsmall
    rw [norm_neg]
    exact (norm_log_one_sub_le_two_mul (hnorm.trans hhalf)).trans (by linarith)
  have hht_sum := hTail_summable_and_bound le_rfl hm0 hdouble (by simpa [neg_div] using hsmall)
  constructor
  · intro s hs
    have hs_ls : LSeriesSummable (fun n => (hTail m n : ℂ)) s := by
      refine Summable.of_norm_bounded (g := fun n => hTail m n / (n : ℝ) ^ ((1:ℝ)/100)) hht_sum.1 ?_
      intro n
      by_cases hn0 : n = 0
      · subst hn0; simp [LSeries.term, hTail]
      · rw [LSeries.norm_term_eq, ite_eq_right hn0, Complex.norm_real, Real.norm_of_nonneg (hTail_nonneg m n)]
        exact div_le_div_of_nonneg_left (hTail_nonneg m n) (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hs.le)
    have hlog_sum : Summable (fun j : ℕ => -Complex.log (1 - (m j : ℂ) ^ (-s))) :=
      Summable.of_norm_bounded (g := fun j => 2 * (m j : ℝ) ^ (-(1:ℝ)/100))
        (hsum_mj5.1.mul_left 2) (hlog_bd s hs.le)
    have hlog_norm : ‖∑' j : ℕ, -Complex.log (1 - (m j : ℂ) ^ (-s))‖ ≤ 512 * (m 0 : ℝ) ^ (-(1:ℝ)/100) := by
      calc ‖∑' j : ℕ, -Complex.log (1 - (m j : ℂ) ^ (-s))‖
          ≤ ∑' j : ℕ, ‖-Complex.log (1 - (m j : ℂ) ^ (-s))‖ := norm_tsum_le_tsum_norm hlog_sum.norm
        _ ≤ ∑' j : ℕ, 2 * (m j : ℝ) ^ (-(1:ℝ)/100) :=
            hlog_sum.norm.tsum_le_tsum (hlog_bd s hs.le) (hsum_mj5.1.mul_left 2)
        _ = 2 * ∑' j : ℕ, (m j : ℝ) ^ (-(1:ℝ)/100) := tsum_mul_left
        _ ≤ 512 * (m 0 : ℝ) ^ (-(1:ℝ)/100) := by linarith [hsum_mj5.2]
    have hlim_prod : Tendsto (fun K : ℕ => ∏ j ∈ Finset.range K, (1 - (m j : ℂ) ^ (-s))⁻¹) atTop (𝓝 (H_tail m s)) := by
      have heq_p : ∀ K : ℕ, ∏ j ∈ Finset.range K, (1 - (m j : ℂ) ^ (-s))⁻¹ =
          Complex.exp (∑ j ∈ Finset.range K, -Complex.log (1 - (m j : ℂ) ^ (-s))) := fun K => by
        rw [Complex.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hnz : 1 - (m j : ℂ) ^ (-s) ≠ 0 := by
          have hnorm : ‖(m j : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
            rw [Complex.norm_natCast_cpow_of_pos (by have := hm_ge j; omega : 0 < m j)]
            have hm_le : (m 0 : ℝ) ≤ (m j : ℝ) := by
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
              nlinarith [hm_pow j, show (0 : ℝ) ≤ m 0 by positivity]
            exact (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (by have := hm_ge j; omega : 1 ≤ m j)) (by simp; linarith)).trans
              ((Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < m 0)) hm_le (by norm_num)).trans hsmall)
          intro h0; rw [sub_eq_zero] at h0; rw [← h0, norm_one] at hnorm; linarith
        rw [Complex.exp_neg, Complex.exp_log hnz]
      simp_rw [heq_p]
      have hts := hlog_sum.hasSum.tendsto_sum_nat
      have heq_neg : -(∑' j : ℕ, Complex.log (1 - (m j : ℂ) ^ (-s))) =
          ∑' j : ℕ, -Complex.log (1 - (m j : ℂ) ^ (-s)) := tsum_neg.symm
      rw [H_tail, heq_neg]
      exact (Complex.continuous_exp.tendsto _).comp hts
    have hlim_ls : Tendsto (fun K : ℕ => LSeries (fun n => (tailProd m K n : ℂ)) s) atTop
        (𝓝 (LSeries (fun n => (hTail m n : ℂ)) s)) := by
      refine tendsto_tsum_of_dominated_convergence hht_sum.1 (fun n => ?_) ?_
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop n] with K hK
        have hge : ∀ j : ℕ, j < m j := fun j => by
          induction j with
          | zero => omega
          | succ j ih => have := hm_mono j; omega
        have hm_m : Monotone m := monotone_nat_of_le_succ fun j => (hm_mono j).le
        have hval := hTail_eq_tailProd hm_mono (by omega) (lt_of_lt_of_le (hge n) (hm_m hK))
        by_cases hn0 : n = 0
        · subst hn0; simp [LSeries.term]
        · simp [LSeries.term_of_ne_zero hn0, hval]
      · refine Filter.Eventually.of_forall fun K n => ?_
        by_cases hn0 : n = 0
        · subst hn0; simp [LSeries.term, hTail]
        · rw [LSeries.norm_term_eq, if_neg hn0, Complex.norm_real, Real.norm_of_nonneg (tailProd_nonneg m K n)]
          calc tailProd m K n / (n : ℝ) ^ s.re
              ≤ hTail m n / (n : ℝ) ^ s.re :=
                div_le_div_of_nonneg_right (tailProd_le_hTail hm_mono (by omega) K n) (by positivity)
            _ ≤ hTail m n / (n : ℝ) ^ ((1:ℝ)/100) :=
                div_le_div_of_nonneg_left (hTail_nonneg m n) (by positivity)
                  (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hs.le)
    have hlim_eq := hlim_prod.congr fun K => (LSeries_tailProd (fun j => by have := hm_ge j; omega) K (by linarith)).2.symm
    have hHeq : H_tail m s = LSeries (fun n => (hTail m n : ℂ)) s := tendsto_nhds_unique hlim_eq hlim_ls
    have hHan : AnalyticAt ℂ (H_tail m) s := by
      have hdiff_on : DifferentiableOn ℂ (H_tail m) {z : ℂ | 1 / 100 < z.re} := fun z hz => by
        have hU : IsOpen {w : ℂ | 1 / 100 < w.re} := isOpen_lt continuous_const Complex.continuous_re
        have hlog_diff : DifferentiableOn ℂ (fun w : ℂ => ∑' j : ℕ, -Complex.log (1 - (m j : ℂ) ^ (-w)))
            {w : ℂ | 1 / 100 < w.re} := by
          refine differentiableOn_tsum_of_summable_norm (hsum_mj5.1.mul_left 2) (fun j w hw => ?_) hU ?_
          · have hmj_pos : 0 < m j := by have := hm_ge j; omega
            have hnorm : ‖(m j : ℂ) ^ (-w)‖ ≤ 1 / 2 := by
              rw [Complex.norm_natCast_cpow_of_pos hmj_pos]
              have hm_le : (m 0 : ℝ) ≤ (m j : ℝ) := by
                have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
                nlinarith [hm_pow j, show (0 : ℝ) ≤ m 0 by positivity]
              exact (Real.rpow_le_rpow_of_exponent_le
                (by exact_mod_cast (by omega : 1 ≤ m j)) (by simp; linarith [show 1/100 < w.re from hw])).trans
                ((Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < m 0)) hm_le (by norm_num)).trans hsmall)
            have hslit : 1 - (m j : ℂ) ^ (-w) ∈ Complex.slitPlane := by
              left; simp only [Complex.sub_re, Complex.one_re]
              linarith [Complex.re_le_norm ((m j : ℂ) ^ (-w))]
            have hcpow : DifferentiableAt ℂ (fun u : ℂ => (m j : ℂ) ^ (-u)) w :=
              (differentiableAt_const _).cpow differentiableAt_id.neg
                (Or.inl (by simp; exact_mod_cast hmj_pos))
            exact ((differentiableAt_const 1).sub hcpow).clog hslit |>.neg.differentiableWithinAt
          · intro j w hw; exact hlog_bd w (le_of_lt hw) j
        have heq_on : ∀ w : ℂ, H_tail m w = Complex.exp (∑' j : ℕ, -Complex.log (1 - (m j : ℂ) ^ (-w))) :=
          fun w => by simp [H_tail, tsum_neg]
        have hd := Complex.differentiableAt_exp.comp_differentiableWithinAt z (hlog_diff z hz)
        exact hd.congr (fun w _ => heq_on w) (heq_on z)
      exact hdiff_on.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) s hs
    exact ⟨hs_ls, hHeq, hHan, Complex.exp_ne_zero _, hlog_norm⟩
  · have hsum_re : Summable (fun j : ℕ => -Real.log (1 - 1 / (m j : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (hsum_mj5.1.mul_left 2)
      · have hm4 : (4 : ℝ) ≤ m j := by exact_mod_cast hm_ge j
        have hpos : 0 < 1 - 1 / (m j : ℝ) := by
          have : 1 / (m j : ℝ) ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm4
          linarith
        linarith [Real.log_le_sub_one_of_pos hpos, show (0 : ℝ) < 1 / (m j : ℝ) by positivity]
      · have hm4 : (4 : ℝ) ≤ m j := by exact_mod_cast hm_ge j
        have hx : 1 / (m j : ℝ) ≤ 1 / 2 :=
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm4).trans (by norm_num)
        have hlb : -(1 / (m j : ℝ)) - 2 * (1 / (m j : ℝ)) ^ 2 ≤ Real.log (1 - 1 / (m j : ℝ)) := by
          have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - 1 / (m j : ℝ) by linarith)
          have hpos : 0 < 1 - 1 / (m j : ℝ) := by linarith
          have hr : -(1 / (m j : ℝ)) - 2 * (1 / (m j : ℝ)) ^ 2 ≤ 1 - (1 - 1 / (m j : ℝ))⁻¹ := by
            rw [show 1 - (1 - 1 / (m j : ℝ))⁻¹ = -(1 / (m j : ℝ)) / (1 - 1 / (m j : ℝ)) by
              have hm0' : (m j : ℝ) ≠ 0 := by linarith
              have hd' : (m j : ℝ) - 1 ≠ 0 := by linarith
              field_simp; ring]
            rw [le_div_iff₀ hpos]; nlinarith [show (0 : ℝ) ≤ 1 / (m j : ℝ) by positivity]
          linarith
        have h1 : -Real.log (1 - 1 / (m j : ℝ)) ≤ 2 / (m j : ℝ) := by
          have : (1 / (m j : ℝ)) ^ 2 ≤ (1 / 2) * (1 / (m j : ℝ)) := by nlinarith [show (0 : ℝ) ≤ 1 / (m j : ℝ) by positivity]
          rw [show (2 : ℝ) / (m j : ℝ) = 2 * (1 / (m j : ℝ)) by ring]; linarith
        have h2 : 1 / (m j : ℝ) ≤ (m j : ℝ) ^ (-(1:ℝ)/100) := by
          rw [one_div, ← Real.rpow_neg_one (m j : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        rw [show (2 : ℝ) / (m j : ℝ) = 2 * (1 / (m j : ℝ)) by ring] at h1; linarith
    have hcongr : ∀ j : ℕ, Complex.log (1 - (m j : ℂ) ^ (-(1 : ℂ))) =
        (Real.log (1 - 1 / (m j : ℝ)) : ℂ) := fun j => by
      have hm4 : (4 : ℝ) ≤ m j := by exact_mod_cast hm_ge j
      have hpos : 0 < 1 - 1 / (m j : ℝ) := by
        have : 1 / (m j : ℝ) ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm4
        linarith
      rw [Complex.cpow_neg_one, ← Complex.ofReal_natCast, ← one_div,
        show (1 : ℂ) - 1 / ((m j : ℝ) : ℂ) = ((1 - 1 / (m j : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_log hpos.le]
    rw [H_tail, tsum_congr hcongr, ← Complex.ofReal_tsum, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, tsum_neg]

def hPow2 (R : Finset ℕ) : ArithmeticFunction ℝ :=
  R.prod (fun m => geoAF (m ^ 2))

lemma hPow2_props {R : Finset ℕ} {N : ℕ} (hN : 10 ^ 16 ≤ N) (hR : ∀ m ∈ R, N ≤ m)
    (hsmall : (R.card : ℝ) * (N : ℝ) ^ (-(1:ℝ)/50) ≤ 1 / 2) :
    hPow2 R 1 = 1 ∧
    (∀ n, 0 ≤ hPow2 R n) ∧
    (∀ n, 2 ≤ n → n < N ^ 2 → hPow2 R n = 0) ∧
    Summable (fun n : ℕ => hPow2 R n / (n : ℝ) ^ ((1:ℝ)/100)) ∧
    ∑' n : ℕ, hPow2 R n / (n : ℝ) ^ ((1:ℝ)/100) ≤ Real.exp (2 * (R.card : ℝ) * (N : ℝ) ^ (-(1:ℝ)/50)) ∧
    (∀ s : ℂ, 1 / 100 < s.re →
      LSeriesSummable (fun n => (hPow2 R n : ℂ)) s ∧
      LSeries (fun n => (hPow2 R n : ℂ)) s = ∏ m ∈ R, (1 - ((m ^ 2 : ℕ) : ℂ) ^ (-s))⁻¹) := by
  have hbase : ∀ (S : Finset ℕ), (∀ m ∈ S, N ≤ m) →
      hPow2 S 1 = 1 ∧
      (∀ n, 0 ≤ hPow2 S n) ∧
      (∀ n, 2 ≤ n → n < N ^ 2 → hPow2 S n = 0) ∧
      (∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, hPow2 S n / (n : ℝ) ^ ((1:ℝ)/100) ≤
        ∏ m ∈ S, (1 - ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100))⁻¹) ∧
      (∀ s : ℂ, 1 / 100 < s.re →
        LSeriesSummable (fun n => (hPow2 S n : ℂ)) s ∧
        LSeries (fun n => (hPow2 S n : ℂ)) s = ∏ m ∈ S, (1 - ((m ^ 2 : ℕ) : ℂ) ^ (-s))⁻¹) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simp [hPow2], fun n => by
          change 0 ≤ (1 : ArithmeticFunction ℝ) n
          rw [ArithmeticFunction.one_apply]; split_ifs <;> norm_num,
        fun n hn _ => by
          change (1 : ArithmeticFunction ℝ) n = 0
          exact ArithmeticFunction.one_apply_ne (by omega),
        fun M => by
          simp only [hPow2, Finset.prod_empty]
          by_cases hM : 1 ≤ M
          · rw [Finset.sum_eq_single 1]
            · simp
            · intro n _ hne; exact by rw [ArithmeticFunction.one_apply_ne hne]; simp
            · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩) h
          · simp [Finset.Icc_eq_empty (by omega)],
        fun s _ => by
          have hsupp : ∀ n : ℕ, n ∉ ({1} : Finset ℕ) →
              LSeries.term (fun n => (hPow2 ∅ n : ℂ)) s n = 0 := fun n hn => by
            simp only [Finset.mem_singleton] at hn
            by_cases hn0 : n = 0
            · subst hn0; simp [LSeries.term]
            · rw [LSeries.term_of_ne_zero hn0]; change ((1 : ArithmeticFunction ℝ) n : ℂ) / _ = 0
              rw [ArithmeticFunction.one_apply_ne hn]; simp
          refine ⟨summable_of_ne_finset_zero hsupp, (tsum_eq_sum hsupp).trans ?_⟩
          simp [hPow2, LSeries.term_of_ne_zero one_ne_zero]⟩
    | @insert a S ha ih =>
      have ⟨h1, hnn, hzero, hbd, hls⟩ := ih (fun m hm => hS m (Finset.mem_insert_of_mem hm))
      have haN : N ≤ a := hS a (Finset.mem_insert_self a S)
      have ha2 : 2 ≤ a ^ 2 := by nlinarith
      have heq_f : hPow2 (insert a S) = geoAF (a ^ 2) * hPow2 S := by
        simp [hPow2, Finset.prod_insert ha]
      refine ⟨by rw [heq_f, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one,
          Finset.sum_singleton, geoAF_apply, ite_eq_left ⟨one_ne_zero, 0, pow_zero _⟩, one_mul, h1],
        fun n => by
          rw [heq_f, ArithmeticFunction.mul_apply]
          exact Finset.sum_nonneg fun p _ => mul_nonneg
            (by rw [geoAF_apply]; split_ifs <;> norm_num) (hnn p.2),
        fun n hn2 hnN => by
          rw [heq_f, ArithmeticFunction.mul_apply]
          refine Finset.sum_eq_zero fun p hp => ?_
          have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
          have hp1 : p.1 ≠ 0 := fun h0 => hne (by rw [← hmul, h0, zero_mul])
          have hp2 : p.2 ≠ 0 := fun h0 => hne (by rw [← hmul, h0, mul_zero])
          by_cases h1eq : p.1 = 1
          · have h2eq : p.2 = n := by rw [h1eq, one_mul] at hmul; exact hmul
            rw [h2eq, hzero n hn2 hnN, mul_zero]
          · rw [geoAF_apply, ite_eq_right (by
              rintro ⟨_, k, hk⟩
              cases k with
              | zero => simp at hk; exact h1eq hk.symm
              | succ k =>
                have hd : a ^ 2 ∣ p.1 := ⟨(a ^ 2) ^ k, by rw [← hk, pow_succ, mul_comm]⟩
                have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hp1) hd
                have : p.1 ≤ n := Nat.le_of_dvd (by omega) ⟨p.2, hmul.symm⟩
                nlinarith), zero_mul],
        fun M => by
          rw [heq_f, Finset.prod_insert ha]
          have hg_nn : ∀ n, 0 ≤ geoAF (a ^ 2) n := fun n => by
            rw [geoAF_apply]; split_ifs <;> norm_num
          have hsub_mul : ∑ n ∈ Finset.Icc 1 M, (geoAF (a ^ 2) * hPow2 S) n / (n : ℝ) ^ ((1:ℝ)/100) ≤
              (∑ x ∈ Finset.Icc 1 M, geoAF (a ^ 2) x / (x : ℝ) ^ ((1:ℝ)/100)) *
              (∑ y ∈ Finset.Icc 1 M, hPow2 S y / (y : ℝ) ^ ((1:ℝ)/100)) := by
            have hL : ∑ n ∈ Finset.Icc 1 M, (geoAF (a ^ 2) * hPow2 S) n / (n : ℝ) ^ ((1:ℝ)/100) =
                ∑ x ∈ (Finset.Icc 1 M).sigma Nat.divisorsAntidiagonal,
                  (geoAF (a ^ 2) x.2.1 / (x.2.1 : ℝ) ^ ((1:ℝ)/100)) *
                  (hPow2 S x.2.2 / (x.2.2 : ℝ) ^ ((1:ℝ)/100)) := by
              rw [Finset.sum_sigma]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [ArithmeticFunction.mul_apply, Finset.sum_div]
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul,
                Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
            rw [hL]
            calc _ = ∑ y ∈ ((Finset.Icc 1 M).sigma Nat.divisorsAntidiagonal).image (fun x => x.2),
                    (geoAF (a ^ 2) y.1 / (y.1 : ℝ) ^ ((1:ℝ)/100)) *
                    (hPow2 S y.2 / (y.2 : ℝ) ^ ((1:ℝ)/100)) := by
                  rw [Finset.sum_image]
                  intro ⟨n1, p1, q1⟩ h1 ⟨n2, p2, q2⟩ h2 heq
                  dsimp only at heq
                  have hp : p1 = p2 := congrArg Prod.fst heq
                  have hq : q1 = q2 := congrArg Prod.snd heq
                  subst hp; subst hq
                  have h1d := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h1).2).1
                  have h2d := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h2).2).1
                  dsimp only at h1d h2d
                  have hn : n1 = n2 := h1d.symm.trans h2d
                  cases hn; rfl
              _ ≤ ∑ y ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M),
                    (geoAF (a ^ 2) y.1 / (y.1 : ℝ) ^ ((1:ℝ)/100)) *
                    (hPow2 S y.2 / (y.2 : ℝ) ^ ((1:ℝ)/100)) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun y _ _ =>
                    mul_nonneg (div_nonneg (hg_nn _) (by positivity)) (div_nonneg (hnn _) (by positivity)))
                  rcases Finset.mem_image.mp hy with ⟨⟨n, p1, p2⟩, hx, rfl⟩
                  have ⟨hn, hd⟩ := Finset.mem_sigma.mp hx
                  have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hd
                  have hp1 : 0 < p1 := Nat.pos_of_ne_zero fun h0 => hne (by rw [← hmul, h0, zero_mul])
                  have hp2 : 0 < p2 := Nat.pos_of_ne_zero fun h0 => hne (by rw [← hmul, h0, mul_zero])
                  exact Finset.mem_product.mpr
                    ⟨Finset.mem_Icc.mpr ⟨hp1, le_trans (Nat.le_mul_of_pos_right p1 hp2) (hmul.symm ▸ (Finset.mem_Icc.mp hn).2)⟩,
                     Finset.mem_Icc.mpr ⟨hp2, le_trans (Nat.le_mul_of_pos_left p2 hp1) (hmul.symm ▸ (Finset.mem_Icc.mp hn).2)⟩⟩
              _ = _ := by
                  rw [Finset.sum_product, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  exact (Finset.mul_sum (Finset.Icc 1 M) (fun y => hPow2 S y / (y : ℝ) ^ ((1:ℝ)/100))
                    (geoAF (a ^ 2) x / (x : ℝ) ^ ((1:ℝ)/100))).symm
          have hgeo_bd : ∑ x ∈ Finset.Icc 1 M, geoAF (a ^ 2) x / (x : ℝ) ^ ((1:ℝ)/100) ≤
              (1 - ((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100))⁻¹ := by
            have hr0 : 0 ≤ ((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100) := by positivity
            have hr1 : ((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < a ^ 2)) (by norm_num)
            have hle_sum : ∑ x ∈ Finset.Icc 1 M, geoAF (a ^ 2) x / (x : ℝ) ^ ((1:ℝ)/100) ≤
                ∑ k ∈ Finset.range (M + 1), (((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100)) ^ k := by
              rw [show ∑ x ∈ Finset.Icc 1 M, geoAF (a ^ 2) x / (x : ℝ) ^ ((1:ℝ)/100) =
                ∑ x ∈ (Finset.Icc 1 M).filter (fun x => ∃ k, (a ^ 2) ^ k = x), (x : ℝ) ^ (-(1:ℝ)/100) by
                  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x hx => ?_
                  have hx0 : x ≠ 0 := by have := (Finset.mem_Icc.mp hx).1; omega
                  by_cases hk : ∃ k, (a ^ 2) ^ k = x
                  · rw [geoAF_apply, ite_eq_left ⟨hx0, hk⟩, ite_eq_left hk, one_div,
                      ← Real.rpow_neg (Nat.cast_nonneg _)]; congr 1; ring
                  · rw [geoAF_apply, ite_eq_right (fun h => hk h.2), ite_eq_right hk, zero_div]]
              refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
                (s := ((Finset.Icc 1 M).filter (fun x => ∃ k, (a ^ 2) ^ k = x)).image
                  (fun x => if h : ∃ k, (a ^ 2) ^ k = x then Classical.choose h else 0))
                (t := Finset.range (M + 1)) ?_ (fun _ _ _ => by positivity))
              · rw [Finset.sum_image]
                · refine Finset.sum_le_sum fun x hx => ?_
                  have hex := (Finset.mem_filter.mp hx).2
                  rw [dite_eq_left hex]
                  have hspec : (a ^ 2) ^ Classical.choose hex = x := Classical.choose_spec hex
                  have hx_c : (x : ℝ) = (((a ^ 2 : ℕ) : ℝ) ^ (Classical.choose hex : ℕ)) := by
                    exact_mod_cast hspec.symm
                  rw [hx_c, ← Real.rpow_natCast ((a ^ 2 : ℕ) : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
                    ← Real.rpow_natCast (((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100)), ← Real.rpow_mul (Nat.cast_nonneg _)]
                  ring_nf; exact le_rfl
                · intro x1 hx1 x2 hx2 heq
                  have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
                  dsimp only at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
                  rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, heq]
              · intro k hk
                rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
                have hex := (Finset.mem_filter.mp hx).2
                rw [dite_eq_left hex, Finset.mem_range]
                have hle : (a ^ 2) ^ Classical.choose hex ≤ M :=
                  (Classical.choose_spec hex).symm ▸ (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
                have h2 : 2 ^ Classical.choose hex ≤ (a ^ 2) ^ Classical.choose hex := Nat.pow_le_pow_left ha2 _
                have hlt := Nat.lt_two_pow_self (n := Classical.choose hex)
                omega
            refine hle_sum.trans ?_
            rw [geom_sum_eq hr1.ne, inv_eq_one_div]
            have hneg : ((((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100)) ^ (M + 1) - 1) / (((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100) - 1) =
                (1 - (((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100)) ^ (M + 1)) / (1 - ((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100)) := by
              have h1' : ((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100) - 1 ≠ 0 := by linarith
              have h2' : 1 - ((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100) ≠ 0 := by linarith
              rw [div_eq_div_iff h1' h2']; ring
            rw [hneg]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (M + 1)]) (by linarith)
          exact hsub_mul.trans (mul_le_mul hgeo_bd (hbd M)
            (Finset.sum_nonneg fun _ _ => div_nonneg (hnn _) (by positivity))
            (inv_nonneg.mpr (by
              have hlt : ((a ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100) < 1 :=
                Real.rpow_lt_one_of_one_lt_of_neg
                  (show (1 : ℝ) < ((a ^ 2 : ℕ) : ℝ) by exact_mod_cast (by nlinarith : 1 < a ^ 2))
                  (by norm_num : -(1:ℝ)/100 < 0)
              linarith))),
        fun s hs => by
          have hg := LSeries_geoAF ha2 (by linarith)
          have hS' := hls s hs
          have hconv : LSeries.convolution (fun n => (geoAF (a ^ 2) n : ℂ)) (fun n => (hPow2 S n : ℂ)) =
              (fun n => (hPow2 (insert a S) n : ℂ)) := by
            ext n; rw [heq_f, ArithmeticFunction.mul_apply, LSeries.convolution_def]
            push_cast; rfl
          exact ⟨by rw [← hconv]; exact hg.1.convolution hS'.1,
            by rw [← hconv, LSeries_convolution' hg.1 hS'.1, hg.2, hS'.2, Finset.prod_insert ha]⟩⟩
  have ⟨h1, hnn, hzero, hbd, hls⟩ := hbase R hR
  have hprod_le : ∏ m ∈ R, (1 - ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100))⁻¹ ≤
      Real.exp (2 * (R.card : ℝ) * (N : ℝ) ^ (-(1:ℝ)/50)) := by
    have hfac : ∀ m ∈ R, (1 - ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100))⁻¹ ≤ Real.exp (2 * (N : ℝ) ^ (-(1:ℝ)/50)) := fun m hm => by
      have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hR m hm
      have hr : ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100) ≤ (N : ℝ) ^ (-(1:ℝ)/50) := by
        push_cast
        have hNsq : (N : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ (2 : ℕ) := by gcongr
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) hNsq (by norm_num)).trans_eq ?_
        rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      have hhalf : (N : ℝ) ^ (-(1:ℝ)/50) ≤ 1 / 2 := by
        have hN16 : (10 ^ 16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hN50 : (2 : ℝ) ≤ (N : ℝ) ^ ((1:ℝ)/50) := by
          have h5 : (2 : ℝ) ^ (50 : ℕ) ≤ (N : ℝ) := by
            have : (2 : ℝ) ^ (50 : ℕ) ≤ (10 ^ 16 : ℝ) := by norm_num
            linarith
          have hr := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 50)
          rw [← Real.rpow_natCast (2 : ℝ) 50, ← Real.rpow_mul (by norm_num)] at hr
          norm_num at hr; exact hr
        rw [show (-(1:ℝ)/50 : ℝ) = -((1:ℝ)/50) by ring, Real.rpow_neg (by linarith),
          inv_le_iff_one_le_mul₀ (by positivity)]
        linarith
      have hr0 : 0 ≤ ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100) := by positivity
      have h1' : (1 - ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100))⁻¹ ≤ 1 + 2 * ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100) := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      exact h1'.trans (by linarith [Real.add_one_le_exp (2 * (N : ℝ) ^ (-(1:ℝ)/50))])
    calc ∏ m ∈ R, (1 - ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100))⁻¹
        ≤ ∏ _m ∈ R, Real.exp (2 * (N : ℝ) ^ (-(1:ℝ)/50)) :=
          Finset.prod_le_prod₀ (fun m hm => by
            have hm2 : (1 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by have := hR m hm; nlinarith : 1 < m ^ 2)
            have hlt : ((m ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/100) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg hm2 (by norm_num : -(1:ℝ)/100 < 0)
            exact inv_nonneg.mpr (by linarith)) hfac
      _ = Real.exp (2 * (R.card : ℝ) * (N : ℝ) ^ (-(1:ℝ)/50)) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]; ring_nf
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range M, hPow2 R n / (n : ℝ) ^ ((1:ℝ)/100) ≤
      Real.exp (2 * (R.card : ℝ) * (N : ℝ) ^ (-(1:ℝ)/50)) := fun M => by
    cases M with
    | zero => simp; exact (Real.exp_pos _).le
    | succ M =>
      have hs : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hs, Finset.sum_insert (by simp), show hPow2 R 0 = 0 from (hPow2 R).map_zero,
        zero_div, zero_add]
      exact (hbd M).trans hprod_le
  have hsum : Summable (fun n : ℕ => hPow2 R n / (n : ℝ) ^ ((1:ℝ)/100)) :=
    summable_of_sum_range_le (fun n => div_nonneg (hnn n) (by positivity)) hpart
  exact ⟨h1, hnn, hzero, hsum, hsum.tsum_le_of_sum_range_le hpart, hls⟩

end BH04
end

